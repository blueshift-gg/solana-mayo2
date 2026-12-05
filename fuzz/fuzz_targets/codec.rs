//! Wire parsing never panics and round-trips: `Signature` / `Pubkey`
//! `try_from` / `try_from_slice` accept exactly the right length and keep
//! the bytes; `PreparedPubkey::try_from_slice` accepts exactly the right
//! length at an 8-aligned address. Decoding the signature's salt and the
//! message into `t` (the SHAKE wrappers) matches the reference, and the
//! nibble decode of `s` is checked through `y` on a fixed key.
//!
//! Input: `align:u8 ‖ len_delta:u8 ‖ bytes…` (the bytes are the candidate
//! encoding; the tail past a signature is the message).

#![no_main]

use std::sync::OnceLock;

use host_tests::mayo2_kats;
use host_tests::reference::{self, MAYO2, Matrix};
use libfuzzer_sys::fuzz_target;
use solana_mayo2::{
    MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN, MAYO2_SIGNATURE_LEN, Mayo2PreparedPubkey,
    Mayo2Pubkey, Mayo2Signature,
};

#[repr(C, align(8))]
struct Buf([u8; MAYO2_PREPARED_PUBKEY_LEN + 32]);

fn key() -> &'static (Box<Buf>, Matrix) {
    static K: OnceLock<(Box<Buf>, Matrix)> = OnceLock::new();
    K.get_or_init(|| {
        let pk = &mayo2_kats()[0].pk;
        let mut buf: Box<Buf> = unsafe { Box::new_zeroed().assume_init() };
        Mayo2Pubkey::try_from(&pk[..])
            .unwrap()
            .prepare_into(
                (&mut buf.0[..MAYO2_PREPARED_PUBKEY_LEN])
                    .try_into()
                    .unwrap(),
            )
            .unwrap();
        (buf, reference::expand(&MAYO2, pk))
    })
}

fuzz_target!(|data: &[u8]| {
    let [align, delta, bytes @ ..] = data else {
        return;
    };

    // Signature: exactly 239 bytes, kept verbatim.
    let r = Mayo2Signature::try_from(bytes);
    assert_eq!(r.is_ok(), bytes.len() == MAYO2_SIGNATURE_LEN);
    if let Ok(s) = r {
        assert_eq!(&s.as_bytes()[..], bytes);
        assert_eq!(
            Mayo2Signature::try_from_slice(bytes).unwrap().as_bytes(),
            s.as_bytes()
        );
        assert!(Mayo2Signature::from_bytes(*s.as_bytes()) == s);
    } else {
        assert!(Mayo2Signature::try_from_slice(bytes).is_err());
    }
    // Pubkey: exactly 2928 bytes, seed is the prefix.
    let r = Mayo2Pubkey::try_from(bytes);
    assert_eq!(r.is_ok(), bytes.len() == MAYO2_PUBKEY_LEN);
    if let Ok(pk) = r {
        assert_eq!(&pk.as_bytes()[..], bytes);
        assert_eq!(&pk.pk_seed()[..], &bytes[..16]);
        assert!(Mayo2Pubkey::try_from_slice(bytes).unwrap() == &pk);
    } else {
        assert!(Mayo2Pubkey::try_from_slice(bytes).is_err());
    }
    // Every prefix of the input (signature and key lengths included).
    for n in [MAYO2_SIGNATURE_LEN, MAYO2_PUBKEY_LEN] {
        if bytes.len() >= n {
            assert!(Mayo2Signature::try_from(&bytes[..n]).is_ok() == (n == MAYO2_SIGNATURE_LEN));
            assert!(Mayo2Pubkey::try_from(&bytes[..n]).is_ok() == (n == MAYO2_PUBKEY_LEN));
        }
    }

    // Prepared: length and alignment checked, never panics.
    let (buf, mat) = key();
    let off = *align as usize % 17;
    let len = (MAYO2_PREPARED_PUBKEY_LEN + 8).saturating_sub(*delta as usize % 17);
    let slice = &buf.0[off..off + len];
    let r = Mayo2PreparedPubkey::try_from_slice(slice);
    assert_eq!(r.is_ok(), len == MAYO2_PREPARED_PUBKEY_LEN && off % 8 == 0);

    // t (SHAKE wrappers) and the s decode through y, on the fixed key.
    let mut sig = [0u8; MAYO2_SIGNATURE_LEN];
    let n = bytes.len().min(MAYO2_SIGNATURE_LEN);
    sig[..n].copy_from_slice(&bytes[..n]);
    let msg = &bytes[n..];
    let prepared =
        Mayo2PreparedPubkey::try_from_slice(&buf.0[..MAYO2_PREPARED_PUBKEY_LEN]).unwrap();
    let (y, t) = Mayo2Signature::from_bytes(sig).__public_map(msg, prepared);
    assert_eq!(
        t,
        reference::pack::<4>(&reference::target(&MAYO2, msg, &sig)),
        "t"
    );
    let (y_ref, _) = reference::public_map_expanded(&MAYO2, mat, msg, &sig);
    assert_eq!(y, reference::pack::<4>(&y_ref), "y");
});
