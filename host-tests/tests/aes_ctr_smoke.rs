//! Smoke test: AES-128-CTR with `pk_seed` from KAT vector 0 must
//! produce the same 32-byte prefix as openssl `aes-128-ecb` on the two
//! initial counter blocks.

use solana_mayo::MAYO2_PREPARED_PUBKEY_LEN;

mod fixtures;
use fixtures::VECTORS;

#[test]
fn ctr_prefix_matches_openssl() {
    let v0 = &VECTORS[0];
    // Drop into the internal `expand_pk` via the public `prepare_into`.
    use solana_mayo::Mayo2Pubkey;
    let pk = Mayo2Pubkey::try_from(v0.pk).unwrap();
    #[repr(C, align(8))]
    struct Aligned([u8; MAYO2_PREPARED_PUBKEY_LEN]);
    let mut epk = Box::new(Aligned([0u8; MAYO2_PREPARED_PUBKEY_LEN]));
    pk.prepare_into(&mut epk.0).unwrap();

    // Block 0 expected = c06f6d6261c5e53fc2b9de05e183ea8b
    // Block 1 expected = 8559ae52ee1455562de28920630b2ac9
    let expected: [u8; 32] = [
        0xc0, 0x6f, 0x6d, 0x62, 0x61, 0xc5, 0xe5, 0x3f, 0xc2, 0xb9, 0xde, 0x05, 0xe1, 0x83, 0xea,
        0x8b, 0x85, 0x59, 0xae, 0x52, 0xee, 0x14, 0x55, 0x56, 0x2d, 0xe2, 0x89, 0x20, 0x63, 0x0b,
        0x2a, 0xc9,
    ];
    assert_eq!(&epk.0[..32], &expected);
}
