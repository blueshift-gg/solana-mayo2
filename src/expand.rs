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

use crate::aes::{Aes128CtrByte, Aes128RoundKeys};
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

/// Fill cells `first .. first + cells.len()` of the prepared key into
/// `cells`, a window of it: the whole matrix `P`, column-major, so a window
/// is the end of a column, whole columns and the start of the next. `P1` and `P2` cells come from
/// their keystream (one AES-CTR seek per row segment), `P3` cells from
/// `p3_packed`.
pub fn expand_cells<const L: usize>(
    rk: &Aes128RoundKeys,
    p3_packed: &[u8],
    first: usize,
    n: usize,
    v: usize,
    cells: &mut [[u64; L]],
) {
    let end = first + cells.len();
    if first >= end {
        return;
    }
    let (o, p1) = (n - v, v * (v + 1) / 2);
    // Column of a cell: the `j` with `cell_index(0, j) ≤ c < cell_index(0, j + 1)`.
    let column = |c: usize| {
        let mut j = 0;
        while cell_index(0, j + 1) <= c {
            j += 1;
        }
        j
    };
    let (jf, je) = (column(first), column(end - 1));
    let mut keystream = Keystream { rk, page: None };
    for r in 0..=je {
        // Columns `lo..hi` of row r: cell (r, j) exists for j ≥ r, and its
        // index grows with j, so the cells in `first..end` are a run.
        let mut lo = r.max(jf);
        if lo == jf && cell_index(r, jf) < first {
            lo += 1;
        }
        let hi = if cell_index(r, je) < end { je + 1 } else { je };
        if lo >= hi {
            continue;
        }
        if r < v {
            // P1 (row-major upper triangle) then P2 (row-major v × o): each a
            // contiguous run of keystream.
            let row_p1 = r * v - r * r.saturating_sub(1) / 2;
            if lo < v {
                let top = hi.min(v);
                keystream.row_run(row_p1 + lo - r, r, lo, top - lo, first, cells);
            }
            if hi > v {
                let from = lo.max(v);
                keystream.row_run(p1 + r * o + from - v, r, from, hi - from, first, cells);
            }
        } else {
            let a = r - v;
            for j in lo..hi {
                let k = a * o - a * a.saturating_sub(1) / 2 + (j - r);
                let mut packed = [0u64; L];
                for (l, limb) in packed.iter_mut().enumerate() {
                    let at = 8 * (L * k + l);
                    *limb = u64::from_le_bytes(p3_packed[at..at + 8].try_into().unwrap());
                }
                cells[cell_index(r, j) - first] = to_bitsliced(&packed);
            }
        }
    }
}

/// The keystream of `P1 ‖ P2`, read at any block. Blocks of 256 (a page)
/// share every counter byte but the last, and so one AES cache: seeks
/// within a page pay for it once.
struct Keystream<'a> {
    rk: &'a Aes128RoundKeys,
    page: Option<(usize, Aes128CtrByte<'a>)>,
}

impl<'a> Keystream<'a> {
    /// Keystream m-vecs `i .. i + count`, which are the cells `(r, j ..
    /// j + count)` of one row, into `cells`, which starts at cell `base` of
    /// the prepared key. Generated in chunks into a small buffer and
    /// scattered into their column-major cells.
    fn row_run<const L: usize>(
        &mut self,
        mut i: usize,
        r: usize,
        mut j: usize,
        count: usize,
        base: usize,
        cells: &mut [[u64; L]],
    ) {
        const CHUNK: usize = 16;
        let end = i + count;
        let mut buf = [[0u64; L]; CHUNK];
        while i < end {
            // A run stays within one page.
            let block = i * 8 * L / 16;
            let page = block / 256;
            let page_end = (page + 1) * 256 * 16 / (8 * L);
            let run = end.min(i + CHUNK).min(page_end) - i;
            // SAFETY: `[[u64; L]; CHUNK]` is contiguous; `run ≤ CHUNK` m-vecs.
            let bytes = unsafe {
                core::slice::from_raw_parts_mut(buf.as_mut_ptr() as *mut u8, run * 8 * L)
            };
            let ctr = match &mut self.page {
                Some((at, ctr)) if *at == page => ctr,
                stale => {
                    let mut iv = [0u8; 16];
                    iv[12..15].copy_from_slice(&(page as u32).to_be_bytes()[1..]);
                    &mut stale.insert((page, Aes128CtrByte::new(self.rk, &iv))).1
                }
            };
            ctr.keystream(block as u8, bytes);
            for (t, packed) in buf[..run].iter().enumerate() {
                cells[cell_index(r, j + t) - base] = to_bitsliced(packed);
            }
            i += run;
            j += run;
        }
    }
}

/// Expand keystream m-vecs `first .. first + count` of `P1 ‖ P2` into
/// their cells, where `cells` starts at cell `base` of the prepared key.
/// Keystream m-vec `i` is `P1` cell `i` (row-major upper triangle `v × v`)
/// for `i < v(v+1)/2`, else `P2` cell `i − v(v+1)/2` (row-major `v × o`).
pub fn expand_p12<const L: usize>(
    rk: &Aes128RoundKeys,
    first: usize,
    count: usize,
    n: usize,
    v: usize,
    base: usize,
    cells: &mut [[u64; L]],
) {
    let o = n - v;
    let p1 = v * (v + 1) / 2;
    let mut keystream = Keystream { rk, page: None };
    let mut i = first;
    let end = first + count;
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
        let run = seg_end.min(end) - i;
        keystream.row_run(i, r, j, run, base, cells);
        i += run;
    }
}
