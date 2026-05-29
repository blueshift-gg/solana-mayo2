//! KAT host tests: every MAYO-2 (Round 2) NIST KAT vector must verify
//! against the official compact public key. Cross-checks every layer of
//! the verifier — AES-128-CTR `ExpandPK`, SHAKE256 target derivation,
//! signature decode, and the `eval_public_map` quadratic evaluation.

use solana_mayo::{Mayo2Pubkey, Mayo2Signature};

mod fixtures;
use fixtures::VECTORS;

#[test]
fn kat_verifies() {
    for (i, v) in VECTORS.iter().enumerate() {
        let pk = Mayo2Pubkey::try_from(v.pk).expect("KAT pk wrong length");
        let sig = Mayo2Signature::try_from(v.sig).expect("KAT sig wrong length");
        assert!(
            sig.verify(v.msg, &pk),
            "KAT vector {i} must verify against the official MAYO-2 public key"
        );
    }
}

#[test]
fn kat_rejects_message_tamper() {
    let v = &VECTORS[0];
    let pk = Mayo2Pubkey::try_from(v.pk).unwrap();
    let sig = Mayo2Signature::try_from(v.sig).unwrap();
    let mut tampered = v.msg.to_vec();
    tampered[0] ^= 1;
    assert!(!sig.verify(&tampered, &pk));
}

#[test]
fn kat_rejects_signature_tamper() {
    let v = &VECTORS[0];
    let pk = Mayo2Pubkey::try_from(v.pk).unwrap();
    let mut sig_bytes = v.sig.to_vec();
    sig_bytes[0] ^= 1;
    let sig = Mayo2Signature::try_from(&sig_bytes[..]).unwrap();
    assert!(!sig.verify(v.msg, &pk));
}

#[test]
fn kat_rejects_salt_tamper() {
    let v = &VECTORS[0];
    let pk = Mayo2Pubkey::try_from(v.pk).unwrap();
    let mut sig_bytes = v.sig.to_vec();
    // salt is the trailing 24 bytes; flip a bit there.
    let n = sig_bytes.len();
    sig_bytes[n - 1] ^= 1;
    let sig = Mayo2Signature::try_from(&sig_bytes[..]).unwrap();
    assert!(!sig.verify(v.msg, &pk));
}

#[test]
fn kat_rejects_wrong_pubkey() {
    let v0 = &VECTORS[0];
    let v1 = &VECTORS[1];
    let pk = Mayo2Pubkey::try_from(v1.pk).unwrap(); // wrong key
    let sig = Mayo2Signature::try_from(v0.sig).unwrap();
    assert!(!sig.verify(v0.msg, &pk));
}
