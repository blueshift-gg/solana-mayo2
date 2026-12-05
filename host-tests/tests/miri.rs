//! A small end-to-end pass meant for Miri (it also runs as a plain test):
//! every `unsafe` block on the host path — the `MaybeUninit` `PS` frames
//! and group lists, the raw row / column pointers of the walk and the slot
//! stage, the nibble decode's unaligned loads, the prepared-key casts and
//! `cells_mut` — runs at least once on a genuine and a rejected signature.
//!
//! ```sh
//! MIRIFLAGS=-Zmiri-tree-borrows cargo +nightly miri test -p host-tests --test miri
//! cargo +nightly miri test -p host-tests --test miri   # Stacked Borrows
//! ```

use host_tests::mayo2_kats;
use solana_mayo2::{
    MAYO2_EXPAND_STEPS, MAYO2_PREPARED_PUBKEY_LEN, Mayo2PreparedPubkey, Mayo2Pubkey, Mayo2Signature,
};

#[repr(C, align(8))]
struct Buf([u8; MAYO2_PREPARED_PUBKEY_LEN + 8]);

#[test]
fn unsafe_paths_end_to_end() {
    let kat = &mayo2_kats()[0];
    let pk = Mayo2Pubkey::try_from_slice(&kat.pk).unwrap();
    let mut buf: Box<Buf> = unsafe { Box::new_zeroed().assume_init() };
    let out: &mut [u8; MAYO2_PREPARED_PUBKEY_LEN] = (&mut buf.0[..MAYO2_PREPARED_PUBKEY_LEN])
        .try_into()
        .unwrap();
    // Stepped, the registration shape: P3, then the steps in two calls.
    pk.prepare_p3_into(out).unwrap();
    let half = MAYO2_EXPAND_STEPS / 2;
    Mayo2Pubkey::expand_steps_into(pk.pk_seed(), out, 0, half).unwrap();
    let mut runs = 0;
    let done = Mayo2Pubkey::expand_steps_while(pk.pk_seed(), out, half, || {
        runs += 1;
        true
    })
    .unwrap();
    assert_eq!(half + done, MAYO2_EXPAND_STEPS);

    let prepared =
        Mayo2PreparedPubkey::try_from_slice(&buf.0[..MAYO2_PREPARED_PUBKEY_LEN]).unwrap();
    let sig = Mayo2Signature::try_from_slice(&kat.sig).unwrap();
    assert!(sig.verify_with_prepared(&kat.msg, prepared));
    let mut bad = kat.sig.clone();
    bad[100] ^= 0x21;
    assert!(
        !Mayo2Signature::try_from_slice(&bad)
            .unwrap()
            .verify_with_prepared(&kat.msg, prepared)
    );

    // Misaligned prepared views are refused.
    assert!(Mayo2PreparedPubkey::try_from_slice(&buf.0[1..1 + MAYO2_PREPARED_PUBKEY_LEN]).is_err());
}
