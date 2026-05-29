// Indexed loops here mirror the C reference's structure cell-by-cell;
// rewriting as `.iter().enumerate()` reads worse against the spec.
#![allow(clippy::needless_range_loop)]

//! MAYO Verify: evaluate the public quadratic map `P*(s)` and check
//! that it equals the SHAKE256-derived target `t`. Ports
//! `eval_public_map` + `compute_rhs` from `mayo.c` (Round 2).
//!
//! The expanded public key is three matrix blocks, each holding `m`
//! field elements per cell (packed 16 nibbles / 64-bit limb,
//! `m_vec_limbs = 4` for MAYO-2):
//!
//! - `P1` — upper-triangular `v × v` (`v(v+1)/2` cells, 2080 m-vecs)
//! - `P2` — dense `v × o` (`v · o` cells, 1088 m-vecs)
//! - `P3` — upper-triangular `o × o` (`o(o+1)/2` cells, 153 m-vecs)
//!
//! Together they encode the symmetric `n × n` matrix `P` with
//! `P = [ P1 | P2 ; 0 | P3 ]` (upper-triangular block view) acting as a
//! quadratic form over `F_q^m`.
//!
//! Verify computes `SPS[i,j] = s_i^T · P · s_j` for `i,j ∈ [0,k)`
//! (k = 4 stacked length-n signatures) — but only the *upper-triangular
//! row sum* per the reference algorithm; `compute_rhs` then
//! symmetrises across `(i,j) ↔ (j,i)` while doing the Horner
//! polynomial evaluation in `z` modulo `f(z) = z^m + …`.

use crate::gf16::{m_vec_add, m_vec_multiply_bins};
use crate::params::{F_TAIL, K, M, M_VEC_LIMBS, N, O, P1_BYTES, P1_VECS, P2_BYTES, V};

/// Solana SBF runtime syscall: `memset(dst, c, n)`. ~85 CU per call
/// regardless of `n`, plus ~6 CU/100 B copied — much cheaper than
/// the `~256 × u64-store` loop LLVM emits for a Rust `[[[0; …]; …]; K]`
/// array literal on the 2 KB per-row bin reset.
#[cfg(any(target_arch = "bpf", target_os = "solana"))]
unsafe extern "C" {
    fn sol_memset_(dst: *mut u8, c: u8, n: u64);
}

/// Number of u64 limbs in P1 (`P1_VECS · M_VEC_LIMBS`).
pub const P1_LIMBS: usize = P1_VECS * M_VEC_LIMBS;

/// Borrow an EPK byte slice as an aligned `&[u64]` of P1 limbs followed
/// by P2 and P3 (the three blocks are tightly packed). The caller passes
/// the EPK already in the right layout (see `expand::expand_pk`).
///
/// # Safety
///
/// `epk` must be 8-byte aligned (account data and `static` blobs are; a
/// `Vec<u8>` may not be) and exactly `EPK_BYTES` long. The cast simply
/// reinterprets the byte image as `u64` limbs.
#[inline]
pub unsafe fn epk_limbs(epk: &[u8]) -> &[u64] {
    debug_assert_eq!(epk.len() % 8, 0);
    debug_assert!((epk.as_ptr() as usize).is_multiple_of(8));
    unsafe { core::slice::from_raw_parts(epk.as_ptr() as *const u64, epk.len() / 8) }
}

/// `eval_public_map(s, P1, P2, P3) → SPS` (k×k matrix of m-vecs).
///
/// **K-column fused walk, nested-frame SPS bins**: read every P cell
/// exactly once and bin into all `K` per-col accumulators in one inner
/// pass. The per-row K-fold multiply_bins yields `ps_row[K]`, which
/// then bin-accumulates into K independent `sps_bins_aX[K][16]` arrays
/// — one per "a" — for a final K-fold multiply_bins after all rows.
///
/// The wrinkle is memory: `K · K · 16 · L` = 8 KB of persistent SPS
/// bins blows the 4 KB SBF frame cap. The fix is to spread the K SPS
/// bin arrays across K nested `#[inline(never)]` frames (2 KB each),
/// passed as `&mut` parameters down to the deepest frame
/// (`fused_walk_inner`) which sees all K simultaneously. On unwind,
/// each frame distributes its own `a`-slot via `multiply_bins`. Total
/// stack ≈ 12 KB across 5 frames (well under SBF's 64-frame × 4 KB =
/// 256 KB total).
///
/// Bit-identical to the per-col `ps_column` + `accumulate_sps_column`
/// approach it replaces — same operation count, same semantics, just
/// the cell-load amortised K-fold.
#[inline(never)]
fn calculate_sps(
    p1: &[u64],
    p2: &[u64],
    p3: &[u64],
    s: &[u8; K * N],
    sps: &mut [[u64; M_VEC_LIMBS]; K * K],
) {
    for r in sps.iter_mut() {
        *r = [0; M_VEC_LIMBS];
    }
    // Nested-frame K-fused walk: walk P once, but distribute the K-fold
    // SPS bin storage (8 KB total) across K nested frames so each holds
    // only its own `a`-slot worth of SPS bins (2 KB). The deepest frame
    // does the actual fused walk with all K `sps_bins[a]` arrays in
    // scope via `&mut`. On unwind, each frame `multiply_bins`-
    // distributes its own slot into `sps[a, *]`.
    calc_sps_a0(p1, p2, p3, s, sps);
}

#[inline(never)]
fn calc_sps_a0(
    p1: &[u64],
    p2: &[u64],
    p3: &[u64],
    s: &[u8; K * N],
    sps: &mut [[u64; M_VEC_LIMBS]; K * K],
) {
    let mut sps_bins_a0 = [[[0u64; M_VEC_LIMBS]; 16]; K];
    calc_sps_a1(p1, p2, p3, s, sps, &mut sps_bins_a0);
    // Distribute a=0's bins into sps[0..K].
    for c in 0..K {
        let mut out = [0u64; M_VEC_LIMBS];
        m_vec_multiply_bins::<M_VEC_LIMBS>(&mut sps_bins_a0[c], &mut out);
        m_vec_add::<M_VEC_LIMBS>(&out, &mut sps[c]);
    }
}

#[inline(never)]
fn calc_sps_a1(
    p1: &[u64],
    p2: &[u64],
    p3: &[u64],
    s: &[u8; K * N],
    sps: &mut [[u64; M_VEC_LIMBS]; K * K],
    sps_bins_a0: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
) {
    let mut sps_bins_a1 = [[[0u64; M_VEC_LIMBS]; 16]; K];
    calc_sps_a2(p1, p2, p3, s, sps, sps_bins_a0, &mut sps_bins_a1);
    for c in 0..K {
        let mut out = [0u64; M_VEC_LIMBS];
        m_vec_multiply_bins::<M_VEC_LIMBS>(&mut sps_bins_a1[c], &mut out);
        m_vec_add::<M_VEC_LIMBS>(&out, &mut sps[K + c]);
    }
}

#[inline(never)]
fn calc_sps_a2(
    p1: &[u64],
    p2: &[u64],
    p3: &[u64],
    s: &[u8; K * N],
    sps: &mut [[u64; M_VEC_LIMBS]; K * K],
    sps_bins_a0: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
    sps_bins_a1: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
) {
    let mut sps_bins_a2 = [[[0u64; M_VEC_LIMBS]; 16]; K];
    calc_sps_a3(
        p1,
        p2,
        p3,
        s,
        sps,
        sps_bins_a0,
        sps_bins_a1,
        &mut sps_bins_a2,
    );
    for c in 0..K {
        let mut out = [0u64; M_VEC_LIMBS];
        m_vec_multiply_bins::<M_VEC_LIMBS>(&mut sps_bins_a2[c], &mut out);
        m_vec_add::<M_VEC_LIMBS>(&out, &mut sps[2 * K + c]);
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn calc_sps_a3(
    p1: &[u64],
    p2: &[u64],
    p3: &[u64],
    s: &[u8; K * N],
    sps: &mut [[u64; M_VEC_LIMBS]; K * K],
    sps_bins_a0: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
    sps_bins_a1: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
    sps_bins_a2: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
) {
    let mut sps_bins_a3 = [[[0u64; M_VEC_LIMBS]; 16]; K];
    fused_walk_inner(
        p1,
        p2,
        p3,
        s,
        sps_bins_a0,
        sps_bins_a1,
        sps_bins_a2,
        &mut sps_bins_a3,
    );
    for c in 0..K {
        let mut out = [0u64; M_VEC_LIMBS];
        m_vec_multiply_bins::<M_VEC_LIMBS>(&mut sps_bins_a3[c], &mut out);
        m_vec_add::<M_VEC_LIMBS>(&out, &mut sps[3 * K + c]);
    }
}

/// The actual P-walk: one pass through `P1 ‖ P2 ‖ P3`, accumulating
/// into K per-col bin sets per row, then `multiply_bins` to K ps_row
/// values, then bin-add ps_row[c] into `sps_bins_aX[c][s[aX·N + r]]`
/// for each of the K `a` values.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn fused_walk_inner(
    p1: &[u64],
    p2: &[u64],
    p3: &[u64],
    s: &[u8; K * N],
    sps_bins_a0: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
    sps_bins_a1: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
    sps_bins_a2: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
    sps_bins_a3: &mut [[[u64; M_VEC_LIMBS]; 16]; K],
) {
    // `bins` is re-zeroed at the top of every row — multiply_bins is
    // destructive, so they must be reset each iteration. (A
    // "consume-and-zero" multiply_bins variant was tried — it added
    // 14 src-zero stores per call instead of saving the per-row
    // memset, measured +23k CU worse. The bulk per-row memset codegen
    // beats per-call stores.)
    // **s interleave**: re-layout the K=4 wire columns of `s` so each
    // position `p` has its 4 nibbles in 4 contiguous bytes
    // (`s_inter[K·p + c]`). The per-cell `fan!` macro then loads 4 s
    // values as one base+constant-offset sequence instead of K=4
    // address computes at stride N. Re-layout cost: K·N = 324 byte
    // copies once (~700 CU); savings: ~3 ops per cell × 13 284 cells.
    let mut s_inter = [0u8; K * N];
    for p in 0..N {
        for c in 0..K {
            s_inter[K * p + c] = s[c * N + p];
        }
    }
    let s_inter_ptr = s_inter.as_ptr();

    let mut bins = [[[0u64; M_VEC_LIMBS]; 16]; K];
    let mut p1_ptr = p1.as_ptr();
    let mut p3_ptr = p3.as_ptr();
    const BINS_BYTES: usize = K * 16 * M_VEC_LIMBS * 8;
    for r in 0..N {
        // Per-row bin reset via Solana's `sol_memset_` syscall.
        // Consume-zero in `multiply_bins` was tried (zero each src
        // after schedule consumption to skip this reset) — measured
        // +32k CU worse even in bit-sliced form. The per-call zero
        // stores compose into a load-store dep chain LLVM can't
        // schedule cleanly.
        #[cfg(any(target_arch = "bpf", target_os = "solana"))]
        unsafe {
            sol_memset_(bins.as_mut_ptr() as *mut u8, 0, BINS_BYTES as u64);
        }
        #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
        unsafe {
            core::ptr::write_bytes(bins.as_mut_ptr() as *mut u8, 0, BINS_BYTES);
        }
        // Inline-XOR macro: read 4 cell limbs into u64 locals (forces
        // register residence, no per-bin reload via `&[u64; 4]`), then
        // fan out 4 K-fold bin XORs directly. `s` accessed via the
        // interleaved layout — K bytes at consecutive offsets.
        macro_rules! fan {
            ($ptr:ident, $s_base:expr) => {{
                let c0 = unsafe { *$ptr };
                let c1 = unsafe { *$ptr.add(1) };
                let c2 = unsafe { *$ptr.add(2) };
                let c3 = unsafe { *$ptr.add(3) };
                let sp = unsafe { s_inter_ptr.add(K * $s_base) };
                let s0 = unsafe { *sp } as usize;
                let s1 = unsafe { *sp.add(1) } as usize;
                let s2 = unsafe { *sp.add(2) } as usize;
                let s3 = unsafe { *sp.add(3) } as usize;
                unsafe { core::hint::assert_unchecked(s0 < 16) };
                unsafe { core::hint::assert_unchecked(s1 < 16) };
                unsafe { core::hint::assert_unchecked(s2 < 16) };
                unsafe { core::hint::assert_unchecked(s3 < 16) };
                // Interleave the K-fold per-limb XORs across the 4 bin
                // slots — LLVM gets 16 independent (load, XOR, store)
                // chains per limb to schedule instead of 4 sequential
                // per-bin runs.
                let b0 = &mut bins[0][s0] as *mut [u64; M_VEC_LIMBS];
                let b1 = &mut bins[1][s1] as *mut [u64; M_VEC_LIMBS];
                let b2 = &mut bins[2][s2] as *mut [u64; M_VEC_LIMBS];
                let b3 = &mut bins[3][s3] as *mut [u64; M_VEC_LIMBS];
                unsafe {
                    (*b0)[0] ^= c0;
                    (*b1)[0] ^= c0;
                    (*b2)[0] ^= c0;
                    (*b3)[0] ^= c0;
                    (*b0)[1] ^= c1;
                    (*b1)[1] ^= c1;
                    (*b2)[1] ^= c1;
                    (*b3)[1] ^= c1;
                    (*b0)[2] ^= c2;
                    (*b1)[2] ^= c2;
                    (*b2)[2] ^= c2;
                    (*b3)[2] ^= c2;
                    (*b0)[3] ^= c3;
                    (*b1)[3] ^= c3;
                    (*b2)[3] ^= c3;
                    (*b3)[3] ^= c3;
                }
                $ptr = unsafe { $ptr.add(M_VEC_LIMBS) };
            }};
        }
        if r < V {
            for j in r..V {
                fan!(p1_ptr, j);
            }
            let mut p2_ptr = unsafe { p2.as_ptr().add(r * O * M_VEC_LIMBS) };
            for j in 0..O {
                fan!(p2_ptr, V + j);
            }
        } else {
            for j in r..N {
                fan!(p3_ptr, j);
            }
        }
        // K multiply_bins per row → ps_row[K].
        let mut ps_row = [[0u64; M_VEC_LIMBS]; K];
        for c in 0..K {
            m_vec_multiply_bins::<M_VEC_LIMBS>(&mut bins[c], &mut ps_row[c]);
        }
        // SPS bin updates: each ps_row[c] goes into sps_bins_aX[c][s[aX·N + r]]
        // for each X in 0..K. K·K = 16 cheap m_vec_add per row.
        let sp = unsafe { s_inter_ptr.add(K * r) };
        let s0 = unsafe { *sp } as usize;
        let s1 = unsafe { *sp.add(1) } as usize;
        let s2 = unsafe { *sp.add(2) } as usize;
        let s3 = unsafe { *sp.add(3) } as usize;
        unsafe { core::hint::assert_unchecked(s0 < 16) };
        unsafe { core::hint::assert_unchecked(s1 < 16) };
        unsafe { core::hint::assert_unchecked(s2 < 16) };
        unsafe { core::hint::assert_unchecked(s3 < 16) };
        // Per-limb interleaved fan-out across all 4 SPS bin sets —
        // same shape as the cell walk above. Hoists ps_row[c] limbs
        // into u64 locals so the 16 cross-bin XORs all reuse them.
        for c in 0..K {
            let p0 = ps_row[c][0];
            let p1 = ps_row[c][1];
            let p2v = ps_row[c][2];
            let p3v = ps_row[c][3];
            let b0 = &mut sps_bins_a0[c][s0] as *mut [u64; M_VEC_LIMBS];
            let b1 = &mut sps_bins_a1[c][s1] as *mut [u64; M_VEC_LIMBS];
            let b2 = &mut sps_bins_a2[c][s2] as *mut [u64; M_VEC_LIMBS];
            let b3 = &mut sps_bins_a3[c][s3] as *mut [u64; M_VEC_LIMBS];
            unsafe {
                (*b0)[0] ^= p0;
                (*b1)[0] ^= p0;
                (*b2)[0] ^= p0;
                (*b3)[0] ^= p0;
                (*b0)[1] ^= p1;
                (*b1)[1] ^= p1;
                (*b2)[1] ^= p1;
                (*b3)[1] ^= p1;
                (*b0)[2] ^= p2v;
                (*b1)[2] ^= p2v;
                (*b2)[2] ^= p2v;
                (*b3)[2] ^= p2v;
                (*b0)[3] ^= p3v;
                (*b1)[3] ^= p3v;
                (*b2)[3] ^= p3v;
                (*b3)[3] ^= p3v;
            }
        }
    }
}

/// Reduce-mod-`f(z)` Horner evaluation of the bilinear-form-in-`z`
/// polynomial produced by [`calculate_sps`]. Symmetrises across
/// `(i,j) ↔ (j,i)` (the reference's `m_calculate_PS_SPS` only fills the
/// upper-triangular `SPS` block, so `compute_rhs` adds both halves).
///
/// Returns `y ∈ F_q^m` (one nibble per byte), the value that should
/// equal the SHAKE-derived target `t` for a valid signature.
///
/// `sps` arrives in **bit-sliced** layout (matching the verify hot
/// path's bin format). The Horner loop needs byte-level nibble access
/// for the `top·f_tail` reduction, so we transpose the 16 m-vecs back
/// to packed once at entry — 16 × ~200 ops ≈ 3 k ops, negligible.
///
/// `temp` holds the rolling polynomial state as `m_vec_limbs` u64s
/// viewed as `M_BYTES` little-endian bytes (this lets the `top·f_tail`
/// reduction nibble-XOR into the low bytes without endianness games).
fn compute_rhs(sps_bs: &[[u64; M_VEC_LIMBS]; K * K]) -> [u8; M] {
    // Transpose the K·K = 16 SPS m-vecs from bit-sliced back to packed
    // — the Horner loop below indexes the polynomial state byte-by-
    // byte, which is the packed view's natural shape.
    let mut sps = [[0u64; M_VEC_LIMBS]; K * K];
    for i in 0..(K * K) {
        sps[i] = crate::gf16::bitslice_to_packed(&sps_bs[i]);
    }
    // For MAYO-2, m = 64, so M_BYTES = M / 2 = 32, M_VEC_LIMBS * 8 = 32 ⇒
    // `temp_bytes` and `temp` overlay the same 32-byte scratch.
    let mut temp = [0u64; M_VEC_LIMBS];

    // top_pos = ((m-1) % 16) * 4 = 15 * 4 = 60 for MAYO-2.
    const TOP_POS: usize = ((M - 1) % 16) * 4;

    for i in (0..K).rev() {
        for j in i..K {
            // multiply by X — shift `temp` up 4 bits across limbs
            let top = ((temp[M_VEC_LIMBS - 1] >> TOP_POS) & 0xF) as u8;
            temp[M_VEC_LIMBS - 1] <<= 4;
            for k in (0..M_VEC_LIMBS - 1).rev() {
                temp[k + 1] |= temp[k] >> 60;
                temp[k] <<= 4;
            }
            // reduce mod f(z): XOR `top · f_tail[jj]` into low nibbles of temp
            // (nibble jj of temp_bytes, i.e. byte jj/2 with shift 4 for odd jj).
            for (jj, &ft) in F_TAIL.iter().enumerate() {
                if ft == 0 {
                    continue;
                }
                let prod = crate::gf16::mul_f(top, ft) as u64;
                // place into temp viewed as little-endian bytes
                let nibble_idx = jj; // jj ∈ [0..F_TAIL.len()) = [0..4), all in temp_bytes[0..2]
                let byte_idx = nibble_idx / 2;
                let shift_in_byte = (nibble_idx & 1) * 4;
                // temp is little-endian u64s: byte `b` of temp is in limb `b/8`,
                // shift `(b % 8) * 8`.
                let limb = byte_idx / 8;
                let limb_byte_shift = (byte_idx % 8) * 8;
                temp[limb] ^= prod << (limb_byte_shift + shift_in_byte);
            }
            // extract from sps and add (with symmetrisation for i != j)
            for k in 0..M_VEC_LIMBS {
                let mut v = sps[i * K + j][k];
                if i != j {
                    v ^= sps[j * K + i][k];
                }
                temp[k] ^= v;
            }
        }
    }

    // y = (zero target XOR temp) = temp's m nibbles, unpacked.
    let mut y = [0u8; M];
    for i in (0..M).step_by(2) {
        let byte = byte_of_temp(&temp, i / 2);
        y[i] = byte & 0x0F;
        y[i + 1] = byte >> 4;
    }
    y
}

#[inline(always)]
fn byte_of_temp(temp: &[u64; M_VEC_LIMBS], idx: usize) -> u8 {
    let limb = idx / 8;
    let shift = (idx % 8) * 8;
    (temp[limb] >> shift) as u8
}

/// Top-level: evaluate `P*(s)` and compare to `t`. `t` is `M` nibbles
/// (one nibble per byte) — the SHAKE-derived target produced by
/// [`crate::codec::compute_target`].
#[inline(never)]
pub fn eval_and_compare(epk: &[u8], s: &[u8; K * N], t: &[u8; M]) -> bool {
    // SAFETY: caller (lib.rs) only ever passes 8-aligned EPK buffers
    // (account data, `static` blobs, or stack-allocated `[u64; …]`
    // recast to bytes).
    let p = unsafe { epk_limbs(epk) };
    let p1 = &p[..P1_LIMBS];
    let p2 = &p[P1_LIMBS..P1_LIMBS + P2_BYTES / 8];
    let p3 = &p[P1_LIMBS + P2_BYTES / 8..];
    debug_assert_eq!(p1.len() * 8, P1_BYTES);

    let mut sps = [[0u64; M_VEC_LIMBS]; K * K];
    calculate_sps(p1, p2, p3, s, &mut sps);
    let y = compute_rhs(&sps);
    constant_subset_eq(&y, t)
}

#[inline]
fn constant_subset_eq(a: &[u8; M], b: &[u8; M]) -> bool {
    // M = 64. Batch as 8 × u64 reads — one `ldxdw` per 8 bytes beats
    // the 64-iter byte loop.
    let mut diff = 0u64;
    for i in 0..(M / 8) {
        let av = u64::from_ne_bytes(unsafe { *(a.as_ptr().add(i * 8) as *const [u8; 8]) });
        let bv = u64::from_ne_bytes(unsafe { *(b.as_ptr().add(i * 8) as *const [u8; 8]) });
        diff |= av ^ bv;
    }
    diff == 0
}
