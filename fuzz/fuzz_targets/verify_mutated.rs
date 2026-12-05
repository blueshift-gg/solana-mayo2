//! Structured differential from genuine signatures: random inputs almost
//! never land near acceptance, so start from a valid KAT / MAYO-C soak
//! `(pk, msg, sig)` and apply a few targeted mutations — signature bytes,
//! single `s` nibbles, whole `s` vectors set to one value (the group sort's
//! extremes), salt, message, and `P3` bytes of the compact key. The
//! optimized verifier must equal the spec-mirror reference on accept and
//! on the whole evaluated vector, and anything it accepts must be the
//! untouched genuine triple (anything else would be a forgery).
//!
//! Input: `record:u8` then 4-byte ops `kind, pos_lo, pos_hi, val`.

#![no_main]

use std::sync::OnceLock;

use host_tests::reference::{self, MAYO2, Matrix};
use host_tests::{mayo2_kats, mayo2_soak};
use libfuzzer_sys::fuzz_target;
use solana_mayo2::{
    MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN, MAYO2_SIGNATURE_LEN, Mayo2PreparedPubkey,
    Mayo2Pubkey, Mayo2Signature,
};

const S_BYTES: usize = 215;
const KN: usize = 430;

#[repr(C, align(8))]
#[derive(Clone)]
struct Buf([u8; MAYO2_PREPARED_PUBKEY_LEN]);

struct Key {
    pk: Vec<u8>,
    buf: Box<Buf>,
    mat: Matrix,
}

struct Record {
    key: usize,
    msg: Vec<u8>,
    sig: Vec<u8>,
}

struct Corpus {
    keys: Vec<Key>,
    records: Vec<Record>,
}

fn corpus() -> &'static Corpus {
    static C: OnceLock<Corpus> = OnceLock::new();
    C.get_or_init(|| {
        let mut triples: Vec<(Vec<u8>, Vec<u8>, Vec<u8>)> = mayo2_kats()
            .into_iter()
            .map(|k| (k.pk, k.msg, k.sig))
            .collect();
        triples.extend(mayo2_soak().into_iter().map(|r| (r.pk, r.msg, r.sig)));
        let mut keys: Vec<Key> = Vec::new();
        let mut records = Vec::new();
        for (pk, msg, sig) in triples {
            let key = match keys.iter().position(|k| k.pk == pk) {
                Some(i) => i,
                None => {
                    let mut buf: Box<Buf> = unsafe { Box::new_zeroed().assume_init() };
                    Mayo2Pubkey::try_from(&pk[..])
                        .unwrap()
                        .prepare_into(&mut buf.0)
                        .unwrap();
                    let mat = reference::expand(&MAYO2, &pk);
                    keys.push(Key { pk, buf, mat });
                    keys.len() - 1
                }
            };
            records.push(Record { key, msg, sig });
        }
        Corpus { keys, records }
    })
}

fn set_nibble(sig: &mut [u8], i: usize, v: u8) {
    let b = &mut sig[i / 2];
    if i % 2 == 0 {
        *b = (*b & 0xf0) | (v & 0xf);
    } else {
        *b = (*b & 0x0f) | (v << 4);
    }
}

fuzz_target!(|data: &[u8]| {
    let Some((&which, ops)) = data.split_first() else {
        return;
    };
    let c = corpus();
    let rec = &c.records[which as usize % c.records.len()];
    let key = &c.keys[rec.key];
    let (mut sig, mut msg, mut pk) = (rec.sig.clone(), rec.msg.clone(), key.pk.clone());
    for op in ops.chunks_exact(4).take(8) {
        let (kind, pos, val) = (op[0], u16::from_le_bytes([op[1], op[2]]) as usize, op[3]);
        match kind % 8 {
            0 => sig[pos % MAYO2_SIGNATURE_LEN] ^= val,
            1 => set_nibble(&mut sig, pos % KN, val & 0xf),
            2 => {
                // Whole vector c := one value (or a two-value pattern).
                let c = pos % 5;
                for j in 0..86 {
                    let v = if (val >> 4) != 0 && j % 2 == 1 {
                        val >> 4
                    } else {
                        val & 0xf
                    };
                    set_nibble(&mut sig, c * 86 + j, v);
                }
            }
            3 => sig[S_BYTES + pos % (MAYO2_SIGNATURE_LEN - S_BYTES)] ^= val,
            4 => {
                if msg.is_empty() || val & 1 == 1 {
                    msg.insert(pos % (msg.len() + 1), val);
                } else {
                    msg.remove(pos % msg.len());
                }
            }
            5 => {
                if !msg.is_empty() {
                    let n = msg.len();
                    msg[pos % n] ^= val;
                }
            }
            6 => pk[16 + pos % (MAYO2_PUBKEY_LEN - 16)] ^= val,
            _ => set_nibble(&mut sig, KN - 1 - pos % 16, val & 0xf),
        }
    }

    let signature = Mayo2Signature::try_from(&sig[..]).unwrap();
    let (y_ref, t_ref, accept) = if pk == key.pk {
        let prepared = Mayo2PreparedPubkey::try_from_slice(&key.buf.0).unwrap();
        let (y_ref, t_ref) = reference::public_map_expanded(&MAYO2, &key.mat, &msg, &sig);
        let (y, t) = signature.__public_map(&msg, prepared);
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
        (y_ref, t_ref, signature.verify_with_prepared(&msg, prepared))
    } else {
        // P3 mutated: re-slice P3 over a copy of the cached expansion.
        let mut buf = key.buf.clone();
        let pubkey = Mayo2Pubkey::try_from(&pk[..]).unwrap();
        pubkey.prepare_p3_into(&mut buf.0).unwrap();
        let mut mat = key.mat.clone();
        reference::set_p3(&MAYO2, &pk, &mut mat);
        let prepared = Mayo2PreparedPubkey::try_from_slice(&buf.0).unwrap();
        let (y_ref, t_ref) = reference::public_map_expanded(&MAYO2, &mat, &msg, &sig);
        let (y, t) = signature.__public_map(&msg, prepared);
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
        (y_ref, t_ref, signature.verify_with_prepared(&msg, prepared))
    };
    assert_eq!(accept, y_ref == t_ref, "accept differs from the reference");
    if accept {
        assert!(
            sig == rec.sig && msg == rec.msg && pk == key.pk,
            "accepted a modified triple (reference agrees): forgery"
        );
    }
});
