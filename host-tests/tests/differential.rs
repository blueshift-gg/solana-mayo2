//! Differential tests against the spec-mirror reference
//! (`host_tests::reference`, the Rust half of the Lean bridge).
//!
//! The optimized engine (bit-sliced, binned, symmetric-pair SPS, fused
//! walk) must produce the **same evaluated vector** `y = P*(s) + L(s)` and
//! the same target `t` as the textbook transcription — for genuine
//! signatures (where `y = t`) and for random ones (where `y` is an
//! arbitrary vector, so every cell of `P` and every λ term is exercised).

use host_tests::reference::{self, MAYO1, MAYO2, MAYO3, Params};
use host_tests::{mayo1_kats, mayo1_soak, mayo2_kats, mayo2_soak, mayo3_kats, mayo3_soak};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn fill(&mut self, buf: &mut [u8]) {
        for b in buf {
            *b = self.next() as u8;
        }
    }
}

macro_rules! diff_suite {
    ($m:ident, $p:expr, $kats:ident, $soak:ident, $L:expr, $Pk:ident, $Sig:ident, $Prep:ident, $Ws:ident) => {
        mod $m {
            use super::*;
            use solana_mayo::{$Pk, $Prep, $Sig, $Ws};

            const P: &Params = &$p;

            fn optimized(prep: &$Prep, msg: &[u8], sig: &[u8]) -> ([u64; $L], [u64; $L]) {
                let mut ws = Box::<$Ws>::new_zeroed();
                let ws = unsafe { ws.assume_init_mut() };
                $Sig::try_from(sig).unwrap().__public_map(msg, prep, ws)
            }

            fn check(pk: &[u8], prep: &$Prep, msg: &[u8], sig: &[u8]) -> bool {
                let (y_ref, t_ref) = reference::public_map(P, pk, msg, sig);
                let (y, t) = optimized(prep, msg, sig);
                assert_eq!(t, reference::pack::<$L>(&t_ref), "target t differs");
                assert_eq!(y, reference::pack::<$L>(&y_ref), "evaluated y differs");
                y_ref == t_ref
            }

            #[test]
            fn reference_accepts_kats_and_agrees() {
                for v in $kats().iter().take(3) {
                    let prep = $Prep::new_boxed(&$Pk::try_from(&v.pk[..]).unwrap());
                    assert!(
                        check(&v.pk, &prep, &v.msg, &v.sig),
                        "reference must accept the KAT"
                    );
                }
            }

            #[test]
            fn agrees_on_soak_signatures() {
                let soak = $soak();
                // One record per key (the reference is slow); the soak test
                // covers every record against the optimized engine alone.
                for r in soak.iter().step_by(32) {
                    let prep = $Prep::new_boxed(&$Pk::try_from(&r.pk[..]).unwrap());
                    assert!(check(&r.pk, &prep, &r.msg, &r.sig));
                }
            }

            #[test]
            fn agrees_on_random_signatures() {
                let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ $L as u64);
                let kats = $kats();
                for v in kats.iter().take(2) {
                    let prep = $Prep::new_boxed(&$Pk::try_from(&v.pk[..]).unwrap());
                    for _ in 0..6 {
                        let mut sig = vec![0u8; P.sig_len()];
                        rng.fill(&mut sig);
                        let mut msg = vec![0u8; (rng.next() % 97) as usize];
                        rng.fill(&mut msg);
                        assert!(!check(&v.pk, &prep, &msg, &sig));
                    }
                }
            }

            #[test]
            fn agrees_on_random_keys() {
                // Random compact keys: arbitrary P3 and seed.
                let mut rng = Rng(0x0123_4567_89ab_cdef ^ $L as u64);
                for _ in 0..3 {
                    let mut pk = vec![0u8; solana_mayo::params::$m::PUBKEY_LEN];
                    rng.fill(&mut pk);
                    let mut sig = vec![0u8; P.sig_len()];
                    rng.fill(&mut sig);
                    let prep = $Prep::new_boxed(&$Pk::try_from(&pk[..]).unwrap());
                    assert!(!check(&pk, &prep, b"random key", &sig));
                }
            }
        }
    };
}

diff_suite!(
    mayo1,
    MAYO1,
    mayo1_kats,
    mayo1_soak,
    5,
    Mayo1Pubkey,
    Mayo1Signature,
    Mayo1PreparedPubkey,
    Mayo1Workspace
);
diff_suite!(
    mayo2,
    MAYO2,
    mayo2_kats,
    mayo2_soak,
    4,
    Mayo2Pubkey,
    Mayo2Signature,
    Mayo2PreparedPubkey,
    Mayo2Workspace
);
diff_suite!(
    mayo3,
    MAYO3,
    mayo3_kats,
    mayo3_soak,
    7,
    Mayo3Pubkey,
    Mayo3Signature,
    Mayo3PreparedPubkey,
    Mayo3Workspace
);
