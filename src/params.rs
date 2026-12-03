//! MAYO-2 (NIST Round 3, L1) parameters. Values match the official `MAYO-C`
//! reference (`include/mayo_constants.h`, commit `eb67d6a`):
//!
//! ```text
//!          n    m   o    v   k   q   cpk    sig  salt  digest  f(z) tail     whip
//! MAYO-2  86   64  13   73   5  16  2928   239   24    32    {8, 0, 2, 8}  WHIP_POS_5
//! ```
//!
//! `m = 64`, so an m-vec is exactly four u64 limbs: the wire (nibble-packed)
//! form and the C reference's limb form are bit-identical. MAYO-1 and MAYO-3
//! (which need multi-transaction verifies on Solana) live on the
//! `mayo-1-2-3` branch.

/// Bytes of AES-128 key ‖ IV appended to the SHAKE output that yields `t`;
/// they seed the per-signature linear term λ (`MAYO_LAMBDA_SEED_BYTES`).
pub const LAMBDA_SEED_BYTES: usize = 32;
/// AES-128 seed length (the `pk_seed` prefix of the compact public key).
pub const PK_SEED_BYTES: usize = 16;
/// Largest salt over the supported sets.
pub const MAX_SALT_BYTES: usize = 24;
/// Largest `SHAKE256(message)` digest over the supported sets.
pub const MAX_DIGEST_BYTES: usize = 32;

macro_rules! param_set {
    (
        $(#[$doc:meta])*
        $name:ident {
            n: $n:expr, m: $m:expr, o: $o:expr, k: $k:expr,
            salt: $salt:expr, digest: $digest:expr,
            f_tail: $f_tail:expr,
            whip_pos: $whip:expr $(,)?
        }
    ) => {
        $(#[$doc])*
        pub mod $name {
            use super::*;

            /// Total variable count.
            pub const N: usize = $n;
            /// Number of equations (field elements per m-vec).
            pub const M: usize = $m;
            /// Oil-variable count.
            pub const O: usize = $o;
            /// Vinegar-variable count (`n − o`).
            pub const V: usize = N - O;
            /// Whipping parameter: number of stacked length-`n` signature vectors.
            pub const K: usize = $k;
            /// Number of unordered `(i, j)` pairs, `k(k+1)/2` — the label count
            /// of the whipping schedule and the number of symmetric SPS slots.
            pub const KS: usize = K * (K + 1) / 2;
            /// u64 limbs per m-vec (`m / 16`).
            pub const L: usize = M / 16;
            /// Wire bytes per m-vec (`m / 2`).
            pub const M_BYTES: usize = M / 2;
            /// Salt length appended to the signature.
            pub const SALT_BYTES: usize = $salt;
            /// `SHAKE256(message)` digest length.
            pub const DIGEST_BYTES: usize = $digest;

            /// P1 m-vecs: upper-triangular `v × v`.
            pub const P1_VECS: usize = V * (V + 1) / 2;
            /// P2 m-vecs: dense `v × o`.
            pub const P2_VECS: usize = V * O;
            /// P3 m-vecs: upper-triangular `o × o`.
            pub const P3_VECS: usize = O * (O + 1) / 2;
            /// Every m-vec of the expanded public key.
            pub const EPK_VECS: usize = P1_VECS + P2_VECS + P3_VECS;

            /// Compact public key: `pk_seed ‖ P3`.
            pub const PUBKEY_LEN: usize = PK_SEED_BYTES + P3_VECS * M_BYTES;
            /// Nibble-packed `s ∈ F_16^{k·n}`.
            pub const S_BYTES: usize = (K * N).div_ceil(2);
            /// Signature: `encode(s) ‖ salt`.
            pub const SIGNATURE_LEN: usize = S_BYTES + SALT_BYTES;
            /// Prepared (expanded, bit-sliced) public key: `P1 ‖ P2 ‖ P3`,
            /// `L` limbs per m-vec.
            pub const PREPARED_LEN: usize = EPK_VECS * 8 * L;

            /// `f(z) = z^m + Σ F_TAIL[i]·z^i`.
            pub const F_TAIL: [u8; 4] = $f_tail;
            /// Whipping schedule: `(row, col)` of label `l` at `[2l], [2l+1]`.
            pub const WHIP_POS: [u8; 2 * KS] = $whip;

            /// AES-128-CTR blocks that make up `P1 ‖ P2`.
            pub const AES_BLOCKS: usize = (P1_VECS + P2_VECS) * M_BYTES / 16;
            /// AES-128 blocks of λ keystream per verify (`n·m/2` bytes).
            pub const LAMBDA_BLOCKS: usize = N * M_BYTES / 16;
            /// m-vecs per resumable expansion step (one 32-byte m-vec is two
            /// AES blocks).
            pub const EXPAND_STEP_VECS: usize = 1;
            /// Resumable expansion steps covering `P1 ‖ P2`.
            pub const EXPAND_STEPS: usize = P1_VECS + P2_VECS;

            const _: () = {
                assert!(M == 64 && L == 4, "the bit-sliced engine is four 64-bit planes");
                assert!(M_BYTES % 16 == 0 && (K * N) % 2 == 0);
                assert!(SALT_BYTES <= MAX_SALT_BYTES && DIGEST_BYTES <= MAX_DIGEST_BYTES);
                assert!(K <= 5, "sps_slots enumerates pairs for k ≤ 5");
            };
        }
    };
}

param_set! {
    /// MAYO-2 (NIST L1): `n=86, m=64, o=13, k=5`.
    mayo2 {
        n: 86, m: 64, o: 13, k: 5,
        salt: 24, digest: 32,
        // f(z) = z^64 + x^3·z^3 + x·z^2 + x^3
        f_tail: [8, 0, 2, 8],
        whip_pos: [
            1,1, 3,2, 4,1, 2,0, 3,0, 4,2, 4,0, 4,4,
            2,2, 4,3, 3,1, 0,0, 3,3, 1,0, 2,1,
        ],
    }
}

/// Map whipping label `l` to the triangular index `r(r+1)/2 + c` of its
/// unordered pair `{r, c}` (`r ≥ c`), i.e. the symmetric-SPS slot that
/// label `l` reads. Evaluated at compile time.
pub const fn whip_slots<const KS: usize>(whip: &[u8]) -> [u8; KS] {
    let mut out = [0u8; KS];
    let mut l = 0;
    while l < KS {
        let r = whip[2 * l] as usize;
        let c = whip[2 * l + 1] as usize;
        assert!(r >= c);
        out[l] = (r * (r + 1) / 2 + c) as u8;
        l += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The four sizes the MAYO-C README advertises.
    #[test]
    fn sizes_match_reference() {
        assert_eq!(mayo2::PUBKEY_LEN, 2928);
        assert_eq!(mayo2::SIGNATURE_LEN, 239);
        assert_eq!(mayo2::P1_VECS * mayo2::M_BYTES, 86_432);
        assert_eq!(mayo2::P2_VECS * mayo2::M_BYTES, 30_368);
    }

    /// Every unordered pair `{r, c}` appears exactly once, so the label →
    /// slot map is a permutation of `0..KS`.
    fn check_whip<const KS: usize>(k: usize, whip: &[u8]) {
        let slots = whip_slots::<KS>(whip);
        let mut seen = [false; 128];
        for &s in &slots {
            assert!(!seen[s as usize], "slot {s} repeated");
            seen[s as usize] = true;
        }
        assert_eq!(slots.len(), k * (k + 1) / 2);
        assert!(whip.iter().all(|&x| (x as usize) < k));
    }

    #[test]
    fn whip_schedules_are_permutations() {
        check_whip::<{ mayo2::KS }>(mayo2::K, &mayo2::WHIP_POS);
    }
}
