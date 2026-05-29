//! `ExpandPK`: derive the full `(P1, P2, P3)` matrices from a compact
//! public key. P1 and P2 are produced by AES-128-CTR(pk_seed); P3 is
//! the `P3` block already present in the compact pubkey. The result is
//! stored in **bit-sliced** layout (see [`crate::gf16`]) — a crate-
//! specific format, distinct from the spec's packed-nibble wire form,
//! that lets `verify_with_prepared`'s `m_vec_multiply_bins` use ~5-op
//! `mul_x` / `mul_x_inv` operators instead of the ~40-op packed form.
//!
//! For MAYO-2 every m-vec is exactly 32 bytes (4 × u64) in either
//! layout, so wire size is identical. The conversion is purely
//! per-cell — 3321 cells × ~200 ops ≈ 600 k ops added to
//! `prepare_into`, which is fine because that path is already >10M CU
//! (AES-CTR over 101 KiB dominates).

use crate::aes::{aes128_ctr_zero_iv, aes128_key_schedule};
use crate::gf16::packed_to_bitslice;
use crate::params::{
    EPK_BYTES, M_VEC_LIMBS, MAYO2_PUBKEY_LEN, P1_BYTES, P1_VECS, P2_BYTES, P2_VECS, P3_BYTES,
    P3_VECS, PK_SEED_BYTES,
};

/// Expand `cpk` → bit-sliced EPK byte image (P1 ‖ P2 ‖ P3, total
/// `EPK_BYTES = 106 272`). Each m-vec is 4 u64 bit-planes (32 B); the
/// EPK is a tightly-packed array of `P1_VECS + P2_VECS + P3_VECS` such
/// m-vecs.
///
/// Implementation: run AES-CTR into a scratch region (the EPK's own
/// space, then bit-slice in place — the conversion is per-32-byte
/// chunk and reads-then-writes the same 32 bytes, so in-place is safe
/// without a second buffer). P3 from `cpk` is bit-sliced and appended.
pub fn expand_pk(cpk: &[u8; MAYO2_PUBKEY_LEN], epk: &mut [u8; EPK_BYTES]) {
    // 1. P1 ‖ P2 ← AES-128-CTR(pk_seed, IV=0), straight into the EPK's
    //    P1+P2 region. The output is packed-nibble bytes.
    let mut pk_seed = [0u8; PK_SEED_BYTES];
    pk_seed.copy_from_slice(&cpk[..PK_SEED_BYTES]);
    let rk = aes128_key_schedule(&pk_seed);
    aes128_ctr_zero_iv(&rk, &mut epk[..P1_BYTES + P2_BYTES]);

    // 2. P3: copy from cpk (packed) into the EPK's P3 region.
    epk[P1_BYTES + P2_BYTES..].copy_from_slice(&cpk[PK_SEED_BYTES..]);
    debug_assert_eq!(EPK_BYTES, P1_BYTES + P2_BYTES + P3_BYTES);

    // 3. Bit-slice the whole EPK in place, m-vec by m-vec.
    let total_vecs = P1_VECS + P2_VECS + P3_VECS;
    debug_assert_eq!(total_vecs * M_VEC_LIMBS * 8, EPK_BYTES);
    // SAFETY: `epk` is 8-byte aligned (caller guarantees via
    // `Mayo2PreparedPubkey`'s `#[repr(C, align(8))]`) and exactly
    // `EPK_BYTES = total_vecs * 32` long. Reinterpret as a flat
    // `[[u64; 4]]` slice for the per-cell transpose.
    let cells = unsafe {
        core::slice::from_raw_parts_mut(epk.as_mut_ptr() as *mut [u64; M_VEC_LIMBS], total_vecs)
    };
    for cell in cells.iter_mut() {
        *cell = packed_to_bitslice(cell);
    }
}
