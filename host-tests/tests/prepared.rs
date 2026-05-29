//! Prepared-pubkey path: `Mayo2Pubkey::prepare_into` writes the EPK
//! (106 KiB expanded form) into a caller buffer; `verify_with_prepared`
//! uses it directly and must produce the same accept/reject decisions
//! as the raw `verify` (which expands on the fly).

use solana_mayo::{MAYO2_PREPARED_PUBKEY_LEN, Mayo2PreparedPubkey, Mayo2Pubkey, Mayo2Signature};

mod fixtures;
use fixtures::VECTORS;

#[repr(C, align(8))]
struct AlignedEpk([u8; MAYO2_PREPARED_PUBKEY_LEN]);

fn prepare(pk: &Mayo2Pubkey) -> Box<AlignedEpk> {
    let mut e = Box::new(AlignedEpk([0u8; MAYO2_PREPARED_PUBKEY_LEN]));
    pk.prepare_into(&mut e.0).expect("prepare_into");
    e
}

#[test]
fn prepared_verify_kat() {
    for (i, v) in VECTORS.iter().enumerate() {
        let pk = Mayo2Pubkey::try_from(v.pk).unwrap();
        let sig = Mayo2Signature::try_from(v.sig).unwrap();
        let prepared_bytes = prepare(&pk);
        // SAFETY: AlignedEpk is `#[repr(C, align(8))]`.
        let prepared = unsafe { Mayo2PreparedPubkey::from_ref(&prepared_bytes.0) };
        assert!(
            sig.verify_with_prepared(v.msg, prepared),
            "prepared verify_with_prepared must accept KAT vector {i}"
        );
    }
}

#[test]
fn prepared_matches_raw_verify_decisions() {
    let v0 = &VECTORS[0];
    let pk = Mayo2Pubkey::try_from(v0.pk).unwrap();
    let sig = Mayo2Signature::try_from(v0.sig).unwrap();
    let prepared_bytes = prepare(&pk);
    let prepared = unsafe { Mayo2PreparedPubkey::from_ref(&prepared_bytes.0) };

    // Accept path.
    assert!(sig.verify(v0.msg, &pk));
    assert!(sig.verify_with_prepared(v0.msg, prepared));

    // Reject path (tamper message).
    let mut tampered = v0.msg.to_vec();
    tampered[0] ^= 1;
    assert!(!sig.verify(&tampered, &pk));
    assert!(!sig.verify_with_prepared(&tampered, prepared));
}

#[test]
fn prepared_round_trip_bytes() {
    let v0 = &VECTORS[0];
    let pk = Mayo2Pubkey::try_from(v0.pk).unwrap();
    let prepared_bytes = prepare(&pk);

    // Re-borrow the same bytes via `from_ref`, verify still passes.
    let prepared = unsafe { Mayo2PreparedPubkey::from_ref(&prepared_bytes.0) };
    let sig = Mayo2Signature::try_from(v0.sig).unwrap();
    assert!(sig.verify_with_prepared(v0.msg, prepared));

    // `as_bytes` is the inverse: it must give back the exact 106 272 B blob.
    assert_eq!(prepared.as_bytes(), &prepared_bytes.0);
}

#[test]
fn prepare_into_rejects_unaligned() {
    let v0 = &VECTORS[0];
    let pk = Mayo2Pubkey::try_from(v0.pk).unwrap();
    // An owned `Vec<u8>` rarely has 8-byte alignment past the start. We
    // build a buffer that's deliberately misaligned by 1 byte and check
    // the alignment guard rejects it.
    let mut backing = vec![0u8; MAYO2_PREPARED_PUBKEY_LEN + 1];
    let (_skip, body) = backing.split_at_mut(1);
    let arr: &mut [u8; MAYO2_PREPARED_PUBKEY_LEN] = body.try_into().unwrap();
    if !(arr.as_ptr() as usize).is_multiple_of(8) {
        assert!(pk.prepare_into(arr).is_err());
    }
}
