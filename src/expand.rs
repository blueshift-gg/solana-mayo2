//! `ExpandPK`: derive the bit-sliced expanded public key `P1 ‖ P2 ‖ P3`
//! from a compact key `pk_seed ‖ P3`.
//!
//! `P1 ‖ P2` is AES-128-CTR(`pk_seed`, IV = 0) keystream read as packed
//! m-vecs (`PK_PRF` in `mayo.c`); `P3` is copied out of the compact key.
//! Every m-vec is then transposed into the bit-sliced layout of
//! [`crate::gf16`].
//!
//! The work is split into **steps** of one 32-byte m-vec (two AES blocks).
//! Steps are independent (CTR mode seeks), so an on-chain registration can
//! expand a key across as many instructions as its compute budget requires
//! and resume from any step.

use crate::aes::{Aes128RoundKeys, aes128_ctr};
use crate::gf16::to_bitsliced;

/// Bit-slice the packed `P3` bytes of a compact key into `out`.
pub fn expand_p3<const L: usize>(p3_packed: &[u8], out: &mut [[u64; L]]) {
    debug_assert_eq!(p3_packed.len(), out.len() * 8 * L);
    for (i, v) in out.iter_mut().enumerate() {
        let mut packed = [0u64; L];
        for (l, limb) in packed.iter_mut().enumerate() {
            let at = 8 * (L * i + l);
            *limb = u64::from_le_bytes(p3_packed[at..at + 8].try_into().unwrap());
        }
        *v = to_bitsliced(&packed);
    }
}

/// Expand m-vecs `first_vec .. first_vec + out.len()` of `P1 ‖ P2` into
/// `out` (`P1 ‖ P2` is AES-128-CTR keystream, zero IV, from block
/// `first_vec · m/32`).
pub fn expand_p12<const L: usize>(rk: &Aes128RoundKeys, first_vec: usize, out: &mut [[u64; L]]) {
    let n = out.len();
    // SAFETY: `[[u64; L]]` is `8·L·n` contiguous bytes.
    let bytes = unsafe { core::slice::from_raw_parts_mut(out.as_mut_ptr() as *mut u8, n * 8 * L) };
    aes128_ctr(rk, &[0u8; 16], (first_vec * 8 * L / 16) as u32, bytes);
    for v in out.iter_mut() {
        *v = to_bitsliced(v);
    }
}
