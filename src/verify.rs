// Indexed loops here mirror the C reference's structure cell-by-cell.
#![allow(clippy::needless_range_loop)]

//! MAYO Round 3 `Verify`: evaluate `P*(s) + L(s)` and compare it with the
//! SHAKE256-derived target `t`. Ports `mayo_verify_epk` →
//! `eval_public_map` → `m_calculate_PS_SPS` + `compute_rhs` from `mayo.c`.
//!
//! The expanded public key is the upper-triangular `n × n` matrix
//! `P = [P1 P2; 0 P3]` of bit-sliced m-vecs (see [`crate::gf16`]), stored
//! column-major (see [`crate::expand`]); row `r` covers columns `r..n`.
//! With the `k` signature vectors `s_0..s_{k-1}`:
//!
//! ```text
//! PS[r][c]  = Σ_{j ≥ r} P[r][j] · s_c[j]          (+ λ[r] when c = 0)
//! SPS[a][c] = Σ_r s_a[r] · PS[r][c]
//! y         = Σ_l z^l · (SPS[i_l][j_l] + SPS[j_l][i_l]·[i_l ≠ j_l])  mod f(z)
//! ```
//!
//! where `(i_l, j_l)` is label `l` of the whipping schedule, and the
//! signature is valid iff `y = t`.
//!
//! # Shape of the computation
//!
//! **Walk.** One pass over `P`, row by row. Per column `c`, the key's
//! columns are counting-sorted by the `multiply_bins` chain position of
//! `s_c[j]`; each group's live cells (`j ≥ r`) stream straight into one
//! register accumulator, so `PS[r][c] = Σ_v v·(Σ cells with s_c[j] = v)`
//! never materialises bins (`ps_col`). λ[r] — two AES blocks — is derived
//! for the row and XORed into `PS[r][0]`, exactly as the reference folds it
//! in. `PS` (86 × 160 B) is stored.
//!
//! **Slots.** `compute_rhs` only reads `SPS[a][c] + SPS[c][a]`, and both
//! halves share **one** bin set: `PS[r][c]` goes into bin `s_a[r]` and
//! `PS[r][a]` into bin `s_c[r]`. Grouping `PS` rows by `s_a[r]` is the same
//! permutation the walk already sorted the key's columns by, so each of the
//! `k(k+1)/2` symmetric slots streams its row groups into one accumulator
//! the same way (`sps_slot`). `SPS` is never stored.
//! `formal_verification/Mayo/Sps.lean` (`symBins_offdiag`, `symBins_diag`,
//! `lam_fold_slot`, `psCol_correct`) proves the rewrite.
//!
//! # Memory: no heap, no scratch account
//!
//! The ~21 KiB of state lives on the SBF stack, spread over nested
//! `#[inline(never)]` frames so no frame exceeds SBF's 4 KiB cap: six
//! frames of 16 `PS` rows (2.5 KiB each), the row lists (3.4 KiB), the
//! column lists (3.4 KiB), then the walk.

use core::mem::MaybeUninit;

use crate::aes::{Aes128CtrByte, Aes128RoundKeys, aes128_key_schedule};
use crate::codec::{MAX_T_ENC, decode_nibbles, shake256_digest, target_and_lambda_seed};
use crate::gf16::{CHAIN_X, CHAIN_X_INV, mul_z_mod_f, to_bitsliced};
use crate::params::LAMBDA_SEED_BYTES;

#[cfg(target_endian = "big")]
compile_error!("the expanded key and λ are reinterpreted as little-endian u64 limbs");

/// Log remaining compute units (only with the `cu-trace` feature on SBF).
#[inline(always)]
fn trace() {
    #[cfg(all(feature = "cu-trace", any(target_arch = "bpf", target_os = "solana")))]
    unsafe {
        solana_define_syscall::definitions::sol_log_compute_units_()
    };
}

/// Everything about a parameter set that the generic engine needs beyond
/// its const-generic dimensions.
pub struct Shape {
    /// `f(z)` tail taps.
    pub f_tail: [u8; 4],
    /// Signature bytes holding `encode(s)`.
    pub s_bytes: usize,
    /// `m / 2`.
    pub m_bytes: usize,
    /// `SHAKE256(message)` digest bytes.
    pub digest_bytes: usize,
    /// Salt bytes at the end of the signature.
    pub salt_bytes: usize,
}

/// `PS` rows per stack frame (16 × 5 × 32 B = 2.5 KiB; a power of two so
/// a row's chunk and slot are a shift and a mask).
const PS_ROWS_PER_FRAME: usize = 16;
/// Frames of `PS` rows (6 × 16 = 96 ≥ n = 86).
const PS_FRAMES: usize = 6;

/// One frame's worth of `PS` rows.
type PsChunk<const L: usize, const K: usize> = [[[u64; L]; K]; PS_ROWS_PER_FRAME];

/// Where each frame's `PS` rows live; row `r` is chunk `r / 16`, row `r % 16`.
type PsBases<const L: usize, const K: usize> = [*mut [[u64; L]; K]; PS_FRAMES];

#[inline(always)]
fn ps_row<const L: usize, const K: usize>(b: &PsBases<L, K>, r: usize) -> *mut [[u64; L]; K] {
    // SAFETY: r < 96; each chunk holds 16 rows.
    unsafe { b[r / PS_ROWS_PER_FRAME].add(r % PS_ROWS_PER_FRAME) }
}

/// What the inner frames need from the outer ones.
struct Ctx<'a, const N: usize, const K: usize, const L: usize> {
    epk: &'a [[u64; L]],
    s: &'a [[u8; N]; K],
    rk: &'a Aes128RoundKeys,
    iv: &'a [u8; 16],
}

/// Verify `sig` over `message` against the bit-sliced expanded key `epk`
/// (`P1 ‖ P2 ‖ P3`). `whip_slots[l]` is the symmetric slot read by whipping
/// label `l`.
#[inline(never)]
pub fn verify_prepared<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    shape: &Shape,
    whip_slots: &[u8; KS],
    epk: &[[u64; L]],
    message: &[u8],
    sig: &[u8],
) -> bool {
    let (y, t) = public_map::<N, V, O, K, L, KS>(shape, whip_slots, epk, message, sig);
    let mut diff = 0u64;
    for i in 0..L {
        diff |= y[i] ^ t[i];
    }
    diff == 0
}

/// `(P*(s) + L(s), t)`, both bit-sliced: the whole evaluated vector, so the
/// differential tests can compare it with a reference implementation, not
/// just the accept bit.
#[inline(never)]
pub fn public_map<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    shape: &Shape,
    whip_slots: &[u8; KS],
    epk: &[[u64; L]],
    message: &[u8],
    sig: &[u8],
) -> ([u64; L], [u64; L]) {
    debug_assert_eq!(N, V + O);
    debug_assert_eq!(epk.len(), V * (V + 1) / 2 + V * O + O * (O + 1) / 2);
    debug_assert_eq!(sig.len(), shape.s_bytes + shape.salt_bytes);

    // t ‖ λ-seed = SHAKE256(SHAKE256(m) ‖ salt).
    trace();
    let digest = shake256_digest(message);
    let mut t_enc = [0u8; MAX_T_ENC];
    target_and_lambda_seed(
        &digest[..shape.digest_bytes],
        &sig[shape.s_bytes..],
        &mut t_enc,
    );
    trace();
    let mut t_packed = [0u64; L];
    for i in 0..L {
        t_packed[i] = u64::from_le_bytes(t_enc[8 * i..8 * i + 8].try_into().unwrap());
    }
    let seed = &t_enc[shape.m_bytes..shape.m_bytes + LAMBDA_SEED_BYTES];
    let rk = aes128_key_schedule(seed[..16].try_into().unwrap());
    let iv: [u8; 16] = seed[16..].try_into().unwrap();

    // s, one nibble per byte.
    let mut s = [[0u8; N]; K];
    // SAFETY: `[[u8; N]; K]` is `K·N` contiguous bytes.
    let s_flat = unsafe { core::slice::from_raw_parts_mut(s.as_mut_ptr() as *mut u8, K * N) };
    decode_nibbles(&sig[..shape.s_bytes], s_flat);

    let ctx = Ctx {
        epk,
        s: &s,
        rk: &rk,
        iv: &iv,
    };
    let mut sym = [[0u64; L]; KS];
    const { assert!(N <= PS_ROWS_PER_FRAME * PS_FRAMES) };
    ps_frame_0::<N, V, O, K, L, KS>(&ctx, &mut sym);
    trace();

    // compute_rhs: Horner in z over the whipping labels, highest first, so
    // label l ends up multiplied by z^l.
    let mut acc = [0u64; L];
    for l in (0..KS).rev() {
        mul_z_mod_f(&mut acc, &shape.f_tail);
        let v = &sym[whip_slots[l] as usize];
        for i in 0..L {
            acc[i] ^= v[i];
        }
    }
    trace();
    (acc, to_bitsliced(&t_packed))
}

/// `PS` (86 rows × 160 B) lives in six nested frames of 16 rows each, so
/// no frame exceeds SBF's 4 KiB cap; the innermost frame runs the walk
/// (which writes `PS`) and then the slot stage (which reads it).
#[inline(never)]
fn ps_frame_0<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
) {
    let mut bases: PsBases<L, K> = [core::ptr::null_mut(); PS_FRAMES];
    let bases = &mut bases;
    // Written by the walk before it is read; only ever used via pointers.
    let mut chunk = MaybeUninit::<PsChunk<L, K>>::uninit();
    bases[0] = chunk.as_mut_ptr() as *mut [[u64; L]; K];
    ps_frame_1::<N, V, O, K, L, KS>(ctx, sym, bases);
}

#[inline(never)]
fn ps_frame_1<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
    bases: &mut PsBases<L, K>,
) {
    // Written by the walk before it is read; only ever used via pointers.
    let mut chunk = MaybeUninit::<PsChunk<L, K>>::uninit();
    bases[1] = chunk.as_mut_ptr() as *mut [[u64; L]; K];
    ps_frame_2::<N, V, O, K, L, KS>(ctx, sym, bases);
}

#[inline(never)]
fn ps_frame_2<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
    bases: &mut PsBases<L, K>,
) {
    // Written by the walk before it is read; only ever used via pointers.
    let mut chunk = MaybeUninit::<PsChunk<L, K>>::uninit();
    bases[2] = chunk.as_mut_ptr() as *mut [[u64; L]; K];
    ps_frame_3::<N, V, O, K, L, KS>(ctx, sym, bases);
}

#[inline(never)]
fn ps_frame_3<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
    bases: &mut PsBases<L, K>,
) {
    // Written by the walk before it is read; only ever used via pointers.
    let mut chunk = MaybeUninit::<PsChunk<L, K>>::uninit();
    bases[3] = chunk.as_mut_ptr() as *mut [[u64; L]; K];
    ps_frame_4::<N, V, O, K, L, KS>(ctx, sym, bases);
}

#[inline(never)]
fn ps_frame_4<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
    bases: &mut PsBases<L, K>,
) {
    // Written by the walk before it is read; only ever used via pointers.
    let mut chunk = MaybeUninit::<PsChunk<L, K>>::uninit();
    bases[4] = chunk.as_mut_ptr() as *mut [[u64; L]; K];
    ps_frame_5::<N, V, O, K, L, KS>(ctx, sym, bases);
}

#[inline(never)]
fn ps_frame_5<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
    bases: &mut PsBases<L, K>,
) {
    // Written by the walk before it is read; only ever used via pointers.
    let mut chunk = MaybeUninit::<PsChunk<L, K>>::uninit();
    bases[5] = chunk.as_mut_ptr() as *mut [[u64; L]; K];
    walk_then_slots::<N, V, O, K, L, KS>(ctx, sym, bases);
}

#[inline(never)]
fn walk_then_slots<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
    bases: &mut PsBases<L, K>,
) {
    // The slot stage groups PS rows r by s_a[r] exactly as the walk groups
    // key columns j by s_c[j] — the same permutation of 0..n — so the walk's
    // counting sort fills both lists.
    // Fully written by `groups_frame`'s sort.
    let mut mem = MaybeUninit::<RowGroups<N, K>>::uninit();
    let rows = unsafe { &mut *mem.as_mut_ptr() };
    groups_frame::<N, V, O, K, L, KS>(ctx, bases, rows);
    trace();
    slots_frame::<N, K, L, KS>(rows, sym);
}

/// Per signature vector `a`: the `PS` rows sorted by the chain position of
/// `s_a[r]` (row pointers), plus each chain position's start — the same
/// order as `Groups` (filled alongside it).
struct RowGroups<const N: usize, const K: usize> {
    rows: [[*const u8; N]; K],
    start: [[u16; 16]; K],
}

/// Every symmetric slot `{a, c}` (`a ≤ c`, slot `c(c+1)/2 + a`): the bins
/// that would collect `PS[r][c]` at `s_a[r]` and `PS[r][a]` at `s_c[r]`,
/// consumed group by group straight into one accumulator. On SBF each slot
/// is its own kernel from `asm/sps_slot.s` (column offsets as immediates).
#[inline(never)]
fn slots_frame<const N: usize, const K: usize, const L: usize, const KS: usize>(
    g: &RowGroups<N, K>,
    sym: &mut [[u64; L]; KS],
) {
    let mut range = [[[core::ptr::null::<*const u8>(); 2]; 15]; K];
    for a in 0..K {
        let base = g.rows[a].as_ptr();
        for p in 0..15 {
            range[a][p] = unsafe {
                [
                    base.add(g.start[a][p] as usize),
                    base.add(g.start[a][p + 1] as usize),
                ]
            };
        }
    }
    let mut slot = 0;
    for c in 0..K {
        for a in 0..=c {
            sps_slot::<K, L>(a, c, slot, &range[a], &range[c], &mut sym[slot]);
            slot += 1;
        }
    }
}

#[inline(always)]
fn sps_slot<const K: usize, const L: usize>(
    a: usize,
    c: usize,
    slot: usize,
    ra: &[Range; 15],
    rc: &[Range; 15],
    out: &mut [u64; L],
) {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe extern "C" {
            static mayo_sps_slot_kernels:
                [unsafe extern "C" fn(*const Range, *const Range, *mut u64); 15];
        }
        let _ = (a, c);
        // SAFETY: L = 4, k = 5; ranges point into live row lists.
        unsafe { (mayo_sps_slot_kernels[slot])(ra.as_ptr(), rc.as_ptr(), out.as_mut_ptr()) };
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    {
        use crate::gf16::{mul_x, mul_x_inv};
        let _ = slot;
        let add = |acc: &mut [u64; L], [mut cur, end]: Range, col: usize| {
            while cur < end {
                // SAFETY: row pointers into PS; column `col` is 32·col in.
                let v = unsafe { &*((*cur).add(col * 8 * L) as *const [u64; L]) };
                for l in 0..L {
                    acc[l] ^= v[l];
                }
                cur = unsafe { cur.add(1) };
            }
        };
        let group = |acc: &mut [u64; L], p: usize| {
            add(acc, ra[p], c);
            if a != c {
                add(acc, rc[p], a);
            }
        };
        let mut x_inv = [0u64; L];
        for p in 0..8 {
            mul_x_inv(&mut x_inv);
            group(&mut x_inv, p);
        }
        let mut x = [0u64; L];
        for p in 8..15 {
            mul_x(&mut x);
            group(&mut x, p);
        }
        mul_x(&mut x);
        for l in 0..L {
            out[l] = x_inv[l] ^ x[l];
        }
    }
}

/// Position of bin value `v` in the `multiply_bins` chains: the `x⁻¹`
/// chain's bins first (0..8), then the `x` chain's (8..15); bin 0 (never
/// read) last (15).
const CHAIN_POS: [u8; 16] = {
    let mut pos = [15u8; 16];
    let mut i = 0;
    while i < 8 {
        pos[CHAIN_X_INV[i]] = i as u8;
        i += 1;
    }
    let mut i = 0;
    while i < 7 {
        pos[CHAIN_X[i]] = 8 + i as u8;
        i += 1;
    }
    pos
};

/// Per column `c`: pointers to the key's columns (cell `(0, j)`), sorted
/// by the chain position of `s_c[j]` then ascending `j` (each position's
/// start is in [`RowGroups::start`], which sorts by the same keys). Cell
/// `(r, j)` is `32·r` bytes past its column pointer (column-major key).
/// `adv[j][c]` is `16 ·` the chain position of `s_c[j]`: the byte offset of
/// the cursor the walk steps when it passes row `j`.
struct Groups<const N: usize, const K: usize> {
    cols: [[*const u8; N]; K],
    adv: [[u8; K]; N],
}

/// Live range `[cursor, end)` of one group, as pointers into
/// `Groups::cols`. Rows only ever need columns `j ≥ r`, and a group's
/// smallest live column is dropped as the walk passes it, so the live range
/// is exactly the cells of the current row whose bin is that position's
/// value.
type Range = [*const *const u8; 2];

/// Group ranges of one column, by chain position; slot 15 (`s = 0`) is a
/// dummy the walk may step but never reads.
type ColRanges = [Range; 16];

/// Row offsets with their own `ps_col` kernel: rows `r` and `r + 43` share
/// one, so `asm/ps_col.s` holds half the code. [`row_frame`] moves the
/// column pointers once, so `n ≤ 2 · PS_KERNELS`.
#[cfg(any(target_arch = "bpf", target_os = "solana"))]
const PS_KERNELS: usize = 43;

/// Row `r` of `PS`: for every column `c`, `PS[r][c] = Σ_{j ≥ r}
/// s_c[j]·P[r][j]` by [`ps_col`], then column `r` leaves its group in every
/// column's ranges. On SBF this is the hand-scheduled kernel from
/// `asm/ps_col.s` for row offset `r mod PS_KERNELS` (a loop over the `k`
/// columns, with that row offset baked into its load immediates);
/// [`row_frame`] moves the column pointers forward past the first
/// `PS_KERNELS` rows.
#[inline(always)]
fn walk_row<const N: usize, const K: usize, const L: usize>(
    r: usize,
    range: &mut [ColRanges; K],
    adv: &[[u8; K]; N],
    out: &mut [[u64; L]; K],
) {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe extern "C" {
            static mayo_ps_rows:
                [unsafe extern "C" fn(*mut ColRanges, *const u8, *mut u64); PS_KERNELS];
        }
        // SAFETY: k = 5, L = 4, r < 86; the ranges point into live column
        // lists, moved forward by `PS_KERNELS` rows once `r` passes them,
        // and `adv[r]` holds offsets of slots in them.
        unsafe {
            (mayo_ps_rows[r % PS_KERNELS])(
                range.as_mut_ptr(),
                adv[r].as_ptr(),
                out.as_mut_ptr() as *mut u64,
            )
        };
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    for c in 0..K {
        ps_col::<L>(r, &range[c], &mut out[c]);
        // Column r leaves its group (it is the group's smallest live j).
        let p = adv[r][c] as usize / 16;
        range[c][p][0] = unsafe { range[c][p][0].add(1) };
    }
}

/// `PS[r][c] = Σ_{j ≥ r} s_c[j]·P[r][j]` without bins: the `multiply_bins`
/// chains consume each group's live cells straight into one accumulator
/// (`acc ← x⁻¹·acc + Σ group`, then the `x` chain).
#[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
fn ps_col<const L: usize>(r: usize, range: &ColRanges, out: &mut [u64; L]) {
    {
        use crate::gf16::{mul_x, mul_x_inv};
        let add_group = |acc: &mut [u64; L], [mut cur, end]: Range| {
            while cur < end {
                // SAFETY: live columns j ≥ r hold cell (r, j) at +32·r.
                let cell = unsafe { &*((*cur).add(r * 8 * L) as *const [u64; L]) };
                for l in 0..L {
                    acc[l] ^= cell[l];
                }
                cur = unsafe { cur.add(1) };
            }
        };
        let mut a = [0u64; L];
        for p in 0..8 {
            mul_x_inv(&mut a);
            add_group(&mut a, range[p]);
        }
        let mut b = [0u64; L];
        for p in 8..15 {
            mul_x(&mut b);
            add_group(&mut b, range[p]);
        }
        mul_x(&mut b);
        for l in 0..L {
            out[l] = a[l] ^ b[l];
        }
    }
}

/// Owns the column lists (`k·n` pointers, 3.4 KiB) so the row frame below
/// stays under the 4 KiB frame cap.
#[inline(never)]
fn groups_frame<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    bases: &PsBases<L, K>,
    rows: &mut RowGroups<N, K>,
) {
    // Every slot of `cols` / `rows` is written below (each list is a
    // permutation of 0..n), so neither needs zeroing.
    let mut mem = MaybeUninit::<Groups<N, K>>::uninit();
    let g = unsafe { &mut *mem.as_mut_ptr() };
    let epk = ctx.epk.as_ptr() as *const u8;
    for c in 0..K {
        let sc = &ctx.s[c];
        let mut start = [0u16; 17];
        for j in 0..N {
            let p = CHAIN_POS[sc[j] as usize & 15];
            g.adv[j][c] = 16 * p;
            start[p as usize + 1] += 1;
        }
        for p in 0..16 {
            start[p + 1] += start[p];
        }
        rows.start[c].copy_from_slice(&start[..16]);
        // Column j starts at `expand::cell_index(0, j)`·32 = 16·j(j+1): step by
        // 32(j+1). PS row j is chunk j / 16, row j % 16.
        let cols = g.cols[c].as_mut_ptr();
        let rws = rows.rows[c].as_mut_ptr();
        let mut col = epk;
        let mut j = 0;
        while j < N {
            let mut ps = bases[j / PS_ROWS_PER_FRAME] as *const u8;
            let chunk_end = (j + PS_ROWS_PER_FRAME).min(N);
            while j < chunk_end {
                let p = (g.adv[j][c] / 16) as usize;
                let at = start[p] as usize;
                start[p] += 1;
                // SAFETY: `at < n`: start[p] stays below start[p + 1].
                unsafe {
                    *cols.add(at) = col;
                    *rws.add(at) = ps;
                    col = col.add((j + 1) * 8 * L);
                    ps = ps.add(K * 8 * L);
                }
                j += 1;
            }
        }
    }
    trace();
    row_frame::<N, V, O, K, L, KS>(ctx, bases, g, rows);
}

/// The pass over `P`: for every row, `PS[r][·]` by streamed groups, λ[r]
/// folded into column 0, then the symmetric SPS fan into `slots`.
#[inline(never)]
fn row_frame<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    bases: &PsBases<L, K>,
    g: &mut Groups<N, K>,
    rows: &RowGroups<N, K>,
) {
    // Group ranges as pointers into `g.cols` (group starts as for `rows`).
    // The ranges and the pointer move below share this one raw pointer, so
    // the move does not invalidate the ranges.
    let cols = g.cols.as_mut_ptr() as *mut *const u8;
    let mut range = [[[core::ptr::null::<*const u8>(); 2]; 16]; K];
    for c in 0..K {
        // SAFETY: list c of `k` lists of `n` pointers.
        let base = unsafe { cols.add(c * N) } as *const *const u8;
        for p in 0..16 {
            let end = if p < 15 {
                rows.start[c][p + 1] as usize
            } else {
                N
            };
            range[c][p] = unsafe { [base.add(rows.start[c][p] as usize), base.add(end)] };
        }
    }
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    const {
        assert!(N <= 2 * PS_KERNELS)
    };
    // λ is keystream blocks 0..2n, each index a byte.
    const { assert!(N * 8 * L / 16 <= 256) };
    let lam_ctr = Aes128CtrByte::new(ctx.rk, ctx.iv);
    for r in 0..N {
        // The kernels reach at most `PS_KERNELS − 1` rows past a column
        // pointer: from here on, point every column at row `PS_KERNELS`.
        #[cfg(any(target_arch = "bpf", target_os = "solana"))]
        if r == PS_KERNELS {
            // SAFETY: the `k·n` list entries, through the pointer the
            // ranges derive from.
            let all = unsafe { core::slice::from_raw_parts_mut(cols, K * N) };
            for col in all {
                // SAFETY: the new pointer stays inside the key, whose last
                // column starts n cells before its end (n > `PS_KERNELS`).
                // From here on only columns j ≥ r are read, and they hold
                // row `PS_KERNELS`.
                *col = unsafe { col.add(PS_KERNELS * 8 * L) };
            }
        }
        // SAFETY: this frame's row r of PS; written here, read after the walk.
        let ps = unsafe { &mut *ps_row(bases, r) };
        walk_row::<N, K, L>(r, &mut range, &g.adv, ps);

        // λ[r]: keystream blocks 2r, 2r+1 (one m-vec), bit-sliced.
        let mut lam = [0u64; L];
        // SAFETY: `[u64; L]` is `8·L` bytes.
        let lam_bytes =
            unsafe { core::slice::from_raw_parts_mut(lam.as_mut_ptr() as *mut u8, 8 * L) };
        lam_ctr.keystream((r * 8 * L / 16) as u8, lam_bytes);
        let lam = to_bitsliced(&lam);
        for l in 0..L {
            ps[0][l] ^= lam[l];
        }
    }
}
