//! MAYO-2 parameter set (NIST L1, Round 2). Values match the official
//! `MAYO-C` reference (`include/mayo.h`):
//!
//! ```text
//! n=81, m=64, o=17, k=4, q=16
//! pk_seed=16, salt=24, digest=32, sig=186, cpk=4912
//! P1 = v*(v+1)/2 m-vecs = 2080,  P2 = v*o = 1088,  P3 = o*(o+1)/2 = 153
//! ```
//!
//! `f(z) = z^64 + x^3·z^3 + x·z^2 + x^3` (encoded `[8,0,2,8]` low→high).

/// Oil-variable count (small).
pub const O: usize = 17;
/// Vinegar-variable count (n − o).
pub const V: usize = 64;
/// Total variable count.
pub const N: usize = V + O; // 81
/// Whipping factor k (number of stacked vinegar blocks).
pub const K: usize = 4;
/// Coefficient-field GF(q) (q = 16, F_16 = F_2[x]/(x^4+x+1)).
pub const M: usize = 64;

/// `m / 16` — number of 64-bit limbs needed to hold one m-vec (16 nibbles
/// per limb). For MAYO-2 m=64 ⇒ 4 limbs ⇒ exactly 32 bytes per m-vec.
pub const M_VEC_LIMBS: usize = 4;

/// Per-m-vec byte size on the wire (`m / 2`, nibble-packed). Equals
/// `M_VEC_LIMBS · 8` for MAYO-2.
pub const M_BYTES: usize = M / 2; // 32

/// Number of P1 m-vecs (upper-triangular v×v: v(v+1)/2).
pub const P1_VECS: usize = V * (V + 1) / 2; // 2080
/// Number of P2 m-vecs (dense v×o).
pub const P2_VECS: usize = V * O; // 1088
/// Number of P3 m-vecs (upper-triangular o×o: o(o+1)/2).
pub const P3_VECS: usize = O * (O + 1) / 2; // 153

/// P1 wire/limb byte length (no packing overhead since m=64).
pub const P1_BYTES: usize = P1_VECS * M_BYTES; // 66 560
/// P2 wire/limb byte length.
pub const P2_BYTES: usize = P2_VECS * M_BYTES; // 34 816
/// P3 wire/limb byte length.
pub const P3_BYTES: usize = P3_VECS * M_BYTES; // 4 896

/// AES-128 seed length (the pk_seed prefix of cpk).
pub const PK_SEED_BYTES: usize = 16;
/// Salt length appended to the signature.
pub const SALT_BYTES: usize = 24;
/// `SHAKE256(m)` digest length (the message-pre-hash).
pub const DIGEST_BYTES: usize = 32;

/// Compact public-key wire length: `pk_seed ‖ P3` (P1/P2 are derived from
/// the seed at verify time).
pub const MAYO2_PUBKEY_LEN: usize = PK_SEED_BYTES + P3_BYTES; // 4 912

/// Signature wire length: nibble-packed `s ∈ F_q^{k·n}` followed by
/// `salt`. `s` is `k·n = 324` nibbles ⇒ 162 bytes; + 24-byte salt = 186.
pub const S_BYTES: usize = (K * N).div_ceil(2); // 162 (k*n = 324 is even)
pub const MAYO2_SIGNATURE_LEN: usize = S_BYTES + SALT_BYTES; // 186

/// EPK limb byte length: P1 ‖ P2 ‖ P3 in m-vec form (for MAYO-2, the
/// limb form is bit-identical to the wire form: `m=64 ⇒ M_BYTES = M_VEC_LIMBS·8`).
pub const EPK_BYTES: usize = P1_BYTES + P2_BYTES + P3_BYTES; // 106 272

/// Length of the SHAKE256-derived target `tEnc` before nibble-decode
/// (one byte per pair of m-nibbles).
pub const T_ENC_BYTES: usize = M_BYTES; // 32

/// `f(z)` tail coefficients for MAYO-2 (`F_TAIL_64` in mayo.h):
/// `f(z) = z^64 + x^3·z^3 + x·z^2 + x^3 + 0·z`.
/// The array stores the coefficients of degrees 0,1,2,3 — note that
/// the spec's polynomial is `z^m + Σ f_tail[i]·z^i`.
pub const F_TAIL: [u8; 4] = [8, 0, 2, 8];

/// Number of AES-128 blocks produced by the PK PRF (`(P1_BYTES + P2_BYTES + 15) / 16`).
pub const AES_BLOCKS: usize = (P1_BYTES + P2_BYTES).div_ceil(16); // 6336
