//! Prepared-key tests: resumable step-wise expansion (the on-chain
//! registration shape) must be byte-identical to one-shot `prepare_into`,
//! whatever the split, and the prepared path must accept every KAT.

use host_tests::mayo2_kats;

macro_rules! prepared_suite {
    ($m:ident, $kats:ident, $Pk:ident, $Sig:ident, $Prep:ident, $LEN:ident, $STEPS:ident $(,)?) => {
        mod $m {
            use super::*;
            use solana_mayo2::{$LEN, $Pk, $Prep, $STEPS, $Sig};

            #[repr(C, align(8))]
            struct Buf([u8; $LEN]);

            fn zeroed() -> Box<Buf> {
                unsafe { Box::<Buf>::new_zeroed().assume_init() }
            }

            #[test]
            fn stepwise_expansion_matches_one_shot() {
                let v = &$kats()[0];
                let pk = $Pk::try_from(&v.pk[..]).unwrap();
                let mut whole = zeroed();
                pk.prepare_into(&mut whole.0).unwrap();
                // Uneven chunkings, including single steps and the tail.
                for chunk in [1usize, 7, 333, 1000, $STEPS] {
                    let mut parts = zeroed();
                    pk.prepare_p3_into(&mut parts.0).unwrap();
                    let mut at = 0;
                    while at < $STEPS {
                        let n = chunk.min($STEPS - at);
                        $Pk::expand_steps_into(pk.pk_seed(), &mut parts.0, at, n).unwrap();
                        at += n;
                    }
                    assert!(
                        whole.0 == parts.0,
                        "chunk {chunk}: step-wise expansion differs"
                    );
                }
            }

            #[test]
            fn growing_prefix_matches_one_shot() {
                let v = &$kats()[0];
                let pk = $Pk::try_from(&v.pk[..]).unwrap();
                let mut whole = zeroed();
                pk.prepare_into(&mut whole.0).unwrap();
                // Growth steps that split cells and columns anywhere,
                // including a vector account's 10 KiB steps after its
                // header and compact key.
                for (start, step) in [(0, 1), (0, 31), (7232, 10240), (5, 4097), (0, $LEN)] {
                    let mut parts = zeroed();
                    let (mut at, mut len) = (0, if start > 0 { start } else { step });
                    loop {
                        len = len.min($LEN);
                        pk.prepare_prefix_into(&mut parts.0[..len], at).unwrap();
                        if len == $LEN {
                            break;
                        }
                        at = len;
                        len += step;
                    }
                    assert!(
                        whole.0 == parts.0,
                        "start {start} step {step}: growing prefix differs"
                    );
                }
                let mut big = zeroed();
                let bytes = unsafe { core::slice::from_raw_parts_mut(big.0.as_mut_ptr(), $LEN) };
                assert!(pk.prepare_prefix_into(&mut bytes[1..33], 0).is_err());

                // A piece at a time into a buffer of its own: 1,024 bytes,
                // what one program returns to another.
                #[repr(align(8))]
                struct Piece([u8; 1024]);
                let mut piece = Piece([0; 1024]);
                for (at, expected) in whole.0.chunks(1024).enumerate() {
                    let out = &mut piece.0[..expected.len()];
                    pk.prepare_range_into(at * 1024, out).unwrap();
                    assert!(out == expected, "piece {at} differs");
                }
                assert!(pk.prepare_range_into(16, &mut piece.0).is_err());
                assert!(
                    pk.prepare_range_into($LEN - 32, &mut piece.0[..64])
                        .is_err()
                );
            }

            #[test]
            fn expand_rejects_out_of_range() {
                let v = &$kats()[0];
                let pk = $Pk::try_from(&v.pk[..]).unwrap();
                let mut buf = zeroed();
                assert!($Pk::expand_steps_into(pk.pk_seed(), &mut buf.0, $STEPS, 1).is_err());
                assert!($Pk::expand_steps_into(pk.pk_seed(), &mut buf.0, 1, $STEPS).is_err());
                assert!($Pk::expand_steps_into(pk.pk_seed(), &mut buf.0, usize::MAX, 2).is_err());
                assert!($Pk::expand_steps_into(pk.pk_seed(), &mut buf.0, 0, 0).is_ok());
            }

            #[test]
            fn prepared_from_slice_verifies_all_kats() {
                for (i, v) in $kats().iter().enumerate() {
                    let pk = $Pk::try_from(&v.pk[..]).unwrap();
                    let mut buf = zeroed();
                    pk.prepare_into(&mut buf.0).unwrap();
                    let prep = $Prep::try_from_slice(&buf.0[..]).unwrap();
                    let sig = $Sig::try_from_slice(&v.sig).unwrap();
                    assert!(sig.verify_with_prepared(&v.msg, prep), "KAT {i}");
                }
            }

            #[test]
            fn prepared_rejects_misaligned_slice() {
                let mut big = vec![0u64; $LEN / 8 + 1];
                let bytes = unsafe {
                    core::slice::from_raw_parts(big.as_mut_ptr() as *const u8, big.len() * 8)
                };
                assert!($Prep::try_from_slice(&bytes[1..1 + $LEN]).is_err());
                assert!($Prep::try_from_slice(&bytes[..$LEN]).is_ok());
            }
        }
    };
}

prepared_suite!(
    mayo2,
    mayo2_kats,
    Mayo2Pubkey,
    Mayo2Signature,
    Mayo2PreparedPubkey,
    MAYO2_PREPARED_PUBKEY_LEN,
    MAYO2_EXPAND_STEPS
);
