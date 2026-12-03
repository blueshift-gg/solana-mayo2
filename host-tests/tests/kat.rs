//! KAT host tests: every MAYO-1 / MAYO-2 / MAYO-3 (Round 3) NIST KAT vector must
//! verify against its official compact public key, and single-bit tampers
//! of message, `s`, salt or key must be rejected. Exercises every layer of
//! the verifier: AES-CTR `ExpandPK`, SHAKE256 target + λ seed, the λ AES
//! keystream, signature decode, the fused P-walk, and the whipped
//! `compute_rhs`.

use host_tests::{mayo1_kats, mayo2_kats, mayo3_kats};

macro_rules! kat_suite {
    ($m:ident, $kats:ident, $Pk:ident, $Sig:ident) => {
        mod $m {
            use super::*;
            use solana_mayo::{$Pk, $Sig};

            #[test]
            fn all_vectors_verify() {
                let kats = $kats();
                assert_eq!(kats.len(), 10);
                for (i, v) in kats.iter().enumerate() {
                    let pk = $Pk::try_from(&v.pk[..]).expect("pk length");
                    let sig = $Sig::try_from(&v.sig[..]).expect("sig length");
                    assert!(sig.verify(&v.msg, &pk), "KAT vector {i} must verify");
                }
            }

            fn rejects(mut f: impl FnMut(&mut Vec<u8>, &mut Vec<u8>, &mut Vec<u8>)) {
                let v = &$kats()[0];
                let (mut pk, mut sig, mut msg) = (v.pk.clone(), v.sig.clone(), v.msg.clone());
                f(&mut pk, &mut sig, &mut msg);
                let pk = $Pk::try_from(&pk[..]).unwrap();
                let sig = $Sig::try_from(&sig[..]).unwrap();
                assert!(!sig.verify(&msg, &pk));
            }

            #[test]
            fn rejects_message_tamper() {
                rejects(|_, _, m| m[0] ^= 1);
            }

            #[test]
            fn rejects_s_tamper() {
                rejects(|_, s, _| s[0] ^= 1);
                rejects(|_, s, _| s[100] ^= 0x10);
            }

            #[test]
            fn rejects_salt_tamper() {
                rejects(|_, s, _| *s.last_mut().unwrap() ^= 1);
            }

            #[test]
            fn rejects_seed_tamper() {
                rejects(|p, _, _| p[0] ^= 1);
            }

            #[test]
            fn rejects_p3_tamper() {
                rejects(|p, _, _| *p.last_mut().unwrap() ^= 0x80);
            }

            #[test]
            fn rejects_wrong_pubkey() {
                let kats = $kats();
                let pk = $Pk::try_from(&kats[1].pk[..]).unwrap();
                let sig = $Sig::try_from(&kats[0].sig[..]).unwrap();
                assert!(!sig.verify(&kats[0].msg, &pk));
            }
        }
    };
}

kat_suite!(mayo1, mayo1_kats, Mayo1Pubkey, Mayo1Signature);
kat_suite!(mayo2, mayo2_kats, Mayo2Pubkey, Mayo2Signature);
kat_suite!(mayo3, mayo3_kats, Mayo3Pubkey, Mayo3Signature);
