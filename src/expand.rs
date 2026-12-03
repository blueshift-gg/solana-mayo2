//! `ExpandPK`: derive the bit-sliced expanded public key `P1 ‖ P2 ‖ P3`
//! from a compact key `pk_seed ‖ P3`.
//!
//! `P1 ‖ P2` is AES-128-CTR(`pk_seed`, IV = 0) keystream read as packed
//! m-vecs (`PK_PRF` in `mayo.c`); `P3` is copied out of the compact key.
//! Every m-vec is then transposed into the bit-sliced layout of
//! [`crate::gf16`].
//!
//! The work is split into **steps** of `EXPAND_STEP_VECS` m-vecs — the
//! smallest run of m-vecs that is a whole number of AES blocks (one
//! 32-byte m-vec for MAYO-2, two 40-byte m-vecs for MAYO-1, eight 54-byte
//! m-vecs for MAYO-3, whose last step is short). Steps are
//! independent (CTR mode seeks), so an on-chain registration can expand a
//! key across as many instructions as its compute budget requires and
//! resume from any step.

use crate::aes::{Aes128RoundKeys, aes128_ctr};
use crate::gf16::to_bitsliced;
use crate::verify::unpack_in_place;

/// Bit-slice the packed `P3` bytes of a compact key (`m_bytes` per m-vec)
/// into `out`.
pub fn expand_p3<const L: usize>(p3_packed: &[u8], m_bytes: usize, out: &mut [[u64; L]]) {
    debug_assert_eq!(p3_packed.len(), out.len() * m_bytes);
    for (i, v) in out.iter_mut().enumerate() {
        let mut bytes = [0u8; 64];
        bytes[..m_bytes].copy_from_slice(&p3_packed[i * m_bytes..(i + 1) * m_bytes]);
        let mut packed = [0u64; L];
        for (l, limb) in packed.iter_mut().enumerate() {
            *limb = u64::from_le_bytes(bytes[8 * l..8 * l + 8].try_into().unwrap());
        }
        *v = to_bitsliced(&packed);
    }
}

/// Expand m-vecs `first_vec .. first_vec + out.len()` of `P1 ‖ P2` into
/// `out`. `first_vec · m_bytes` must be a whole number of AES blocks (true
/// at every step boundary); `out` may end mid-block (MAYO-3's last step).
pub fn expand_p12<const L: usize>(
    rk: &Aes128RoundKeys,
    first_vec: usize,
    m_bytes: usize,
    out: &mut [[u64; L]],
) {
    let n = out.len();
    let byte_off = first_vec * m_bytes;
    debug_assert!(byte_off.is_multiple_of(16));
    // SAFETY: `[[u64; L]]` is `8·L·n` contiguous bytes.
    let bytes = unsafe { core::slice::from_raw_parts_mut(out.as_mut_ptr() as *mut u8, n * 8 * L) };
    // Keystream (packed m-vecs) into the front of the slots; a trailing
    // partial block goes through a one-block temp.
    let ks = n * m_bytes;
    let whole = ks / 16 * 16;
    let first_block = (byte_off / 16) as u32;
    aes128_ctr(rk, &[0u8; 16], first_block, &mut bytes[..whole]);
    if ks > whole {
        let mut tail = [0u8; 16];
        aes128_ctr(rk, &[0u8; 16], first_block + (whole / 16) as u32, &mut tail);
        bytes[whole..ks].copy_from_slice(&tail[..ks - whole]);
    }
    unpack_in_place::<L>(bytes, m_bytes, n);
    for v in out.iter_mut() {
        *v = to_bitsliced(v);
    }
}
