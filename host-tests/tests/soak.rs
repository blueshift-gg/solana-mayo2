//! Soak: 128 MAYO-C-generated signatures per parameter set (4 fresh keys ×
//! 32 random messages of random length, `gen/gen_soak.c`) must verify
//! through the prepared path, and a random single-bit flip anywhere in the
//! signature or message must be rejected.

use host_tests::{mayo1_soak, mayo2_soak, mayo3_soak};

macro_rules! soak_suite {
    ($m:ident, $soak:ident, $Pk:ident, $Sig:ident, $Prep:ident, $Ws:ident) => {
        #[test]
        fn $m() {
            use solana_mayo::{$Pk, $Prep, $Sig, $Ws};
            let soak = $soak();
            assert_eq!(soak.len(), 128);
            let mut ws = Box::<$Ws>::new_zeroed();
            let ws = unsafe { ws.assume_init_mut() };
            let mut seed = 0x2545_f491_4f6c_dd1du64;
            let mut prep = None;
            let mut last_pk = Vec::new();
            for (i, r) in soak.iter().enumerate() {
                if r.pk != last_pk {
                    prep = Some($Prep::new_boxed(&$Pk::try_from(&r.pk[..]).unwrap()));
                    last_pk = r.pk.clone();
                }
                let prep = prep.as_ref().unwrap();
                let sig = $Sig::try_from(&r.sig[..]).unwrap();
                assert!(
                    sig.verify_with_prepared(&r.msg, prep, ws),
                    "record {i} must verify"
                );

                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                let total_bits = 8 * (r.sig.len() + r.msg.len());
                let bit = (seed % total_bits as u64) as usize;
                let (mut sig, mut msg) = (r.sig.clone(), r.msg.clone());
                if bit < 8 * sig.len() {
                    sig[bit / 8] ^= 1 << (bit % 8);
                } else {
                    let b = bit - 8 * sig.len();
                    msg[b / 8] ^= 1 << (b % 8);
                }
                let sig = $Sig::try_from(&sig[..]).unwrap();
                assert!(
                    !sig.verify_with_prepared(&msg, prep, ws),
                    "record {i}: flipped bit {bit} accepted"
                );
            }
        }
    };
}

soak_suite!(
    mayo1,
    mayo1_soak,
    Mayo1Pubkey,
    Mayo1Signature,
    Mayo1PreparedPubkey,
    Mayo1Workspace
);
soak_suite!(
    mayo2,
    mayo2_soak,
    Mayo2Pubkey,
    Mayo2Signature,
    Mayo2PreparedPubkey,
    Mayo2Workspace
);
soak_suite!(
    mayo3,
    mayo3_soak,
    Mayo3Pubkey,
    Mayo3Signature,
    Mayo3PreparedPubkey,
    Mayo3Workspace
);
