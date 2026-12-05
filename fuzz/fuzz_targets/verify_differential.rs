//! Arbitrary `(signature, compact key, message)` → the optimized verifier
//! (`Signature::verify` and `verify_with_prepared` on a host-prepared key)
//! must not panic and must equal the spec-mirror reference, on accept and
//! on the whole evaluated vector `P*(s) + L(s)` and target `t`.
//!
//! Input: `sig (239) ‖ pk (2928) ‖ msg (≤ 512)`, zero-padded when short.
//! Expansion is cached by key (and re-done for `P3` only when just `P3`
//! changed), since libFuzzer mostly mutates one region at a time.

#![no_main]

use std::cell::RefCell;

use host_tests::reference::{self, MAYO2, Matrix};
use libfuzzer_sys::fuzz_target;
use solana_mayo2::{
    MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN, MAYO2_SIGNATURE_LEN, Mayo2PreparedPubkey,
    Mayo2Pubkey, Mayo2Signature,
};

#[repr(C, align(8))]
struct Buf([u8; MAYO2_PREPARED_PUBKEY_LEN]);

struct Cached {
    pk: Vec<u8>,
    buf: Box<Buf>,
    mat: Matrix,
}

thread_local! {
    static CACHE: RefCell<Option<Cached>> = const { RefCell::new(None) };
}

const MAX_MSG: usize = 512;

fuzz_target!(|data: &[u8]| {
    let mut sig = [0u8; MAYO2_SIGNATURE_LEN];
    let mut pk = vec![0u8; MAYO2_PUBKEY_LEN];
    let n = data.len().min(MAYO2_SIGNATURE_LEN);
    sig[..n].copy_from_slice(&data[..n]);
    let rest = &data[n..];
    let n = rest.len().min(MAYO2_PUBKEY_LEN);
    pk[..n].copy_from_slice(&rest[..n]);
    let msg = &rest[n..];
    let msg = &msg[..msg.len().min(MAX_MSG)];

    let pubkey = Mayo2Pubkey::try_from(&pk[..]).unwrap();
    let signature = Mayo2Signature::try_from(&sig[..]).unwrap();

    CACHE.with_borrow_mut(|cache| {
        let fresh = match cache {
            Some(c) if c.pk == pk => false,
            Some(c) if c.pk[..16] == pk[..16] => {
                // Same seed: only P3 changed.
                pubkey.prepare_p3_into(&mut c.buf.0).unwrap();
                reference::set_p3(&MAYO2, &pk, &mut c.mat);
                c.pk = pk.clone();
                false
            }
            _ => {
                let mut buf: Box<Buf> = unsafe { Box::new_zeroed().assume_init() };
                pubkey.prepare_into(&mut buf.0).unwrap();
                *cache = Some(Cached {
                    pk: pk.clone(),
                    buf,
                    mat: reference::expand(&MAYO2, &pk),
                });
                true
            }
        };
        let c = cache.as_ref().unwrap();
        let prepared = Mayo2PreparedPubkey::try_from_slice(&c.buf.0).unwrap();

        let (y_ref, t_ref) = reference::public_map_expanded(&MAYO2, &c.mat, msg, &sig);
        let want = y_ref == t_ref;
        let (y, t) = signature.__public_map(msg, prepared);
        assert_eq!(
            t,
            reference::pack::<4>(&t_ref),
            "t differs from the reference"
        );
        assert_eq!(
            y,
            reference::pack::<4>(&y_ref),
            "y differs from the reference"
        );
        assert_eq!(
            signature.verify_with_prepared(msg, prepared),
            want,
            "verify_with_prepared"
        );
        if fresh {
            // The one-shot path expands again; only worth it on a new key.
            assert_eq!(signature.verify(msg, &pubkey), want, "verify");
        }
    });
});
