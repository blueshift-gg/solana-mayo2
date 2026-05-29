//! `ExpandPK`: derive the full `(P1, P2, P3)` matrices from a compact
//! public key. P1 and P2 are produced by AES-128-CTR(pk_seed); P3 is the
//! `P3` block already present in the compact pubkey.
//!
//! For MAYO-2 every m-vec is exactly 32 bytes (m = 64 nibbles =
//! 4 × u64), so the limb form and the wire form are bit-identical — the
//! reference's `unpack_m_vecs` collapses to a `memcpy`. We exploit that
//! and treat the EPK as a raw byte blob.

use crate::aes::{aes128_ctr_zero_iv, aes128_key_schedule};
use crate::params::{EPK_BYTES, MAYO2_PUBKEY_LEN, P1_BYTES, P2_BYTES, P3_BYTES, PK_SEED_BYTES};

/// Expand `cpk` → EPK byte image (P1 ‖ P2 ‖ P3 in m-vec form, total
/// `EPK_BYTES = 106 272`). The output buffer is written field-by-field;
/// no intermediate allocation is needed (P1/P2 land directly in their
/// final EPK slot, and P3 is a `memcpy` from `cpk`).
///
/// For MAYO-2 this is the *entire* prepared-pubkey transform: there is
/// no further pubkey-only structure to fold (the bin trick consumes the
/// signature too, the `m_vec_multiply_bins` constants are static).
pub fn expand_pk(cpk: &[u8; MAYO2_PUBKEY_LEN], epk: &mut [u8; EPK_BYTES]) {
    // P1 ‖ P2 ← AES-128-CTR(pk_seed, IV=0)
    let mut pk_seed = [0u8; PK_SEED_BYTES];
    pk_seed.copy_from_slice(&cpk[..PK_SEED_BYTES]);
    let rk = aes128_key_schedule(&pk_seed);
    aes128_ctr_zero_iv(&rk, &mut epk[..P1_BYTES + P2_BYTES]);

    // P3 is already in m-vec form in the compact pubkey; copy through.
    epk[P1_BYTES + P2_BYTES..].copy_from_slice(&cpk[PK_SEED_BYTES..]);
    debug_assert_eq!(EPK_BYTES, P1_BYTES + P2_BYTES + P3_BYTES);
}
