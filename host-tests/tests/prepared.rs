//! Prepared-key tests: resumable step-wise expansion (the on-chain
//! registration shape) must be byte-identical to one-shot `prepare_into`,
//! whatever the split, and the prepared path must accept every KAT.

use host_tests::{mayo1_kats, mayo2_kats, mayo3_kats};

macro_rules! prepared_suite {
    ($m:ident, $kats:ident, $Pk:ident, $Sig:ident, $Prep:ident, $Ws:ident, $LEN:ident, $STEPS:ident) => {
        mod $m {
            use super::*;
            use solana_mayo::{Status, $LEN, $Pk, $Prep, $STEPS, $Sig, $Ws};

            #[repr(C, align(8))]
            struct Buf([u8; $LEN]);

            fn zeroed() -> Box<Buf> {
                unsafe { Box::<Buf>::new_zeroed().assume_init() }
            }

            /// A verify resumed one unit at a time (the multi-transaction
            /// shape) agrees with the one-shot verify, for valid and tampered
            /// signatures.
            #[test]
            fn resumable_verify_matches_one_shot() {
                let kats = $kats();
                let mut ws = Box::<$Ws>::new_zeroed();
                let ws = unsafe { ws.assume_init_mut() };
                for v in kats.iter().take(3) {
                    let pk = $Pk::try_from(&v.pk[..]).unwrap();
                    let prep = $Prep::new_boxed(&pk);
                    for tamper in [false, true] {
                        let mut sig_bytes = v.sig.clone();
                        if tamper {
                            sig_bytes[5] ^= 0x20;
                        }
                        let sig = $Sig::try_from(&sig_bytes[..]).unwrap();
                        let one_shot = sig.verify_with_prepared(&v.msg, &prep, ws);
                        sig.begin_verify(&v.msg, ws);
                        let mut calls = 0;
                        let status = loop {
                            // Allow exactly one unit per call.
                            let mut left = 1;
                            let st = prep.verify_step(ws, |_| {
                                left -= 1;
                                left >= 0
                            });
                            calls += 1;
                            if st != Status::Pending {
                                break st;
                            }
                        };
                        assert_eq!(status == Status::Accepted, one_shot);
                        assert_eq!(one_shot, !tamper);
                        // One call per unit: λ, n rows, finish (which also reports).
                        assert_eq!(calls, 1 + solana_mayo::params::$m::N + 1);
                        // A finished workspace keeps its answer.
                        assert_eq!(prep.verify_step(ws, |_| false), status);
                    }
                }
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
                let mut ws = Box::<$Ws>::new_zeroed();
                let ws = unsafe { ws.assume_init_mut() };
                for (i, v) in $kats().iter().enumerate() {
                    let pk = $Pk::try_from(&v.pk[..]).unwrap();
                    let mut buf = zeroed();
                    pk.prepare_into(&mut buf.0).unwrap();
                    let prep = $Prep::try_from_slice(&buf.0[..]).unwrap();
                    let sig = $Sig::try_from_slice(&v.sig).unwrap();
                    assert!(sig.verify_with_prepared(&v.msg, prep, ws), "KAT {i}");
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
    mayo1,
    mayo1_kats,
    Mayo1Pubkey,
    Mayo1Signature,
    Mayo1PreparedPubkey,
    Mayo1Workspace,
    MAYO1_PREPARED_PUBKEY_LEN,
    MAYO1_EXPAND_STEPS
);
prepared_suite!(
    mayo2,
    mayo2_kats,
    Mayo2Pubkey,
    Mayo2Signature,
    Mayo2PreparedPubkey,
    Mayo2Workspace,
    MAYO2_PREPARED_PUBKEY_LEN,
    MAYO2_EXPAND_STEPS
);
prepared_suite!(
    mayo3,
    mayo3_kats,
    Mayo3Pubkey,
    Mayo3Signature,
    Mayo3PreparedPubkey,
    Mayo3Workspace,
    MAYO3_PREPARED_PUBKEY_LEN,
    MAYO3_EXPAND_STEPS
);
