//! `ExpandPK`: derive the bit-sliced expanded public key from a compact key
//! `pk_seed ‖ P3`.
//!
//! `P1 ‖ P2` is AES-128-CTR(`pk_seed`, IV = 0) keystream read as packed
//! m-vecs (`PK_PRF` in `mayo.c`); `P3` is copied out of the compact key.
//! Every m-vec is transposed into the bit-sliced layout of [`crate::gf16`].
//!
//! # Layout
//!
//! The prepared key is the whole upper-triangular `n × n` matrix
//! `P = [P1 P2; 0 P3]`, **row-major**: row `r` holds columns `r..n`, so
//! row `r < v` is `P1[r, r..v] ‖ P2[r, 0..o]` and row `r ≥ v` is
//! `P3[r−v, ..]`. Cell `(r, j)` is at [`tri_index`]. The verify walk then
//! needs one base per row.
//!
//! The work is split into **steps** of one 32-byte m-vec (two AES blocks)
//! of keystream. Steps are independent (CTR mode seeks), so an on-chain
//! registration can expand a key across as many instructions as its compute
//! budget requires and resume from any step.

use crate::aes::{Aes128RoundKeys, aes128_ctr};
use crate::gf16::to_bitsliced;

/// Index of cell `(r, j)` (`j ≥ r`) in the row-major upper triangle of an
/// `n × n` matrix: `Σ_{i<r} (n − i) + (j − r)`.
#[inline(always)]
pub const fn tri_index(n: usize, r: usize, j: usize) -> usize {
    r * (2 * n - r + 1) / 2 + (j - r)
}

/// Bit-slice the packed `P3` bytes of a compact key into rows `v..n`.
pub fn expand_p3<const L: usize>(p3_packed: &[u8], n: usize, v: usize, cells: &mut [[u64; L]]) {
    let o = n - v;
    let mut k = 0;
    for a in 0..o {
        for b in a..o {
            let mut packed = [0u64; L];
            for (l, limb) in packed.iter_mut().enumerate() {
                let at = 8 * (L * k + l);
                *limb = u64::from_le_bytes(p3_packed[at..at + 8].try_into().unwrap());
            }
            cells[tri_index(n, v + a, v + b)] = to_bitsliced(&packed);
            k += 1;
        }
    }
}

/// Expand keystream m-vecs `first .. first + count` of `P1 ‖ P2` into
/// their cells. Keystream m-vec `i` is `P1` cell `i` (row-major upper
/// triangle `v × v`) for `i < v(v+1)/2`, else `P2` cell `i − v(v+1)/2`
/// (row-major `v × o`). Consecutive keystream m-vecs within one row land in
/// consecutive cells, so each row segment is one AES-CTR call.
pub fn expand_p12<const L: usize>(
    rk: &Aes128RoundKeys,
    first: usize,
    count: usize,
    n: usize,
    v: usize,
    cells: &mut [[u64; L]],
) {
    let o = n - v;
    let p1 = v * (v + 1) / 2;
    let mut i = first;
    let end = first + count;
    while i < end {
        // (row, column) of keystream m-vec i and how far its row segment runs.
        let (r, j, seg_end) = if i < p1 {
            let (mut r, mut start) = (0, 0);
            while i >= start + (v - r) {
                start += v - r;
                r += 1;
            }
            (r, r + (i - start), start + (v - r))
        } else {
            let q = i - p1;
            (q / o, v + q % o, p1 + (q / o + 1) * o)
        };
        let run = (seg_end.min(end)) - i;
        let at = tri_index(n, r, j);
        let dst = &mut cells[at..at + run];
        // SAFETY: `[[u64; L]]` is `8·L·run` contiguous bytes.
        let bytes =
            unsafe { core::slice::from_raw_parts_mut(dst.as_mut_ptr() as *mut u8, run * 8 * L) };
        aes128_ctr(rk, &[0u8; 16], (i * 8 * L / 16) as u32, bytes);
        for c in dst.iter_mut() {
            *c = to_bitsliced(c);
        }
        i += run;
    }
}
