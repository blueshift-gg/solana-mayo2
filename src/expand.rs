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
//! `P = [P1 P2; 0 P3]`, **column-major**: column `j` holds rows `0..=j`, so
//! cell `(r, j)` is at [`cell_index`] `= j(j+1)/2 + r`. For a fixed column
//! the cells of successive rows are 32 bytes apart, so the verify walk can
//! keep one pointer per column and reach row `r` with a constant offset
//! `32·r` — which the per-row sBPF kernels bake into their load
//! immediates.
//!
//! The work is split into **steps** of one 32-byte m-vec (two AES blocks)
//! of keystream. Steps are independent (CTR mode seeks), so an on-chain
//! registration can expand a key across as many instructions as its compute
//! budget requires and resume from any step.

use crate::aes::{Aes128RoundKeys, aes128_ctr};
use crate::gf16::to_bitsliced;

/// Index of cell `(r, j)` (`r ≤ j`) in the column-major upper triangle:
/// `Σ_{i<j} (i + 1) + r`.
#[inline(always)]
pub const fn cell_index(r: usize, j: usize) -> usize {
    j * (j + 1) / 2 + r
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
            cells[cell_index(v + a, v + b)] = to_bitsliced(&packed);
            k += 1;
        }
    }
}

/// Expand keystream m-vecs `first .. first + count` of `P1 ‖ P2` into
/// their cells. Keystream m-vec `i` is `P1` cell `i` (row-major upper
/// triangle `v × v`) for `i < v(v+1)/2`, else `P2` cell `i − v(v+1)/2`
/// (row-major `v × o`). A row segment of keystream is generated in chunks
/// into a small buffer (one AES-CTR call each) and scattered into its
/// column-major cells.
pub fn expand_p12<const L: usize>(
    rk: &Aes128RoundKeys,
    first: usize,
    count: usize,
    n: usize,
    v: usize,
    cells: &mut [[u64; L]],
) {
    const CHUNK: usize = 16;
    let o = n - v;
    let p1 = v * (v + 1) / 2;
    let mut i = first;
    let end = first + count;
    let mut buf = [[0u64; L]; CHUNK];
    while i < end {
        // (row, column) of keystream m-vec i and where its row segment ends.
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
        let run = seg_end.min(end).min(i + CHUNK) - i;
        // SAFETY: `[[u64; L]; CHUNK]` is contiguous; `run ≤ CHUNK` m-vecs.
        let bytes =
            unsafe { core::slice::from_raw_parts_mut(buf.as_mut_ptr() as *mut u8, run * 8 * L) };
        aes128_ctr(rk, &[0u8; 16], (i * 8 * L / 16) as u32, bytes);
        for (t, packed) in buf[..run].iter().enumerate() {
            cells[cell_index(r, j + t)] = to_bitsliced(packed);
        }
        i += run;
    }
}
