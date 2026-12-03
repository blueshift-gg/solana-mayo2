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
//! One pass over `P`, row by row. Every cell `P[r][j]` is XORed into bin
//! `s_c[j]` of each column's 16-bin accumulator (`k` bins per cell, through
//! a precomputed pointer table); a `multiply_bins` per column then yields
//! `PS[r][c] = Σ_v v·bin[v]`. λ[r] — two AES blocks — is derived for the
//! row and XORed into `PS[r][0]`, exactly as the reference folds it in.
//!
//! `PS` and `SPS` are never stored. `compute_rhs` only reads
//! `SPS[a][c] + SPS[c][a]`, and both halves share **one** bin set:
//! `PS[r][c]` goes into bin `s_a[r]` and `PS[r][a]` into bin `s_c[r]`, so
//! each row fans straight into `k(k+1)/2` symmetric slots and one final
//! `multiply_bins` per slot yields the sum.
//! `formal_verification/Mayo/Sps.lean` (`symBins_offdiag`, `symBins_diag`,
//! `lam_fold_slot`) proves the rewrite.
//!
//! # Memory: no heap, no scratch account
//!
//! The ~14 KiB of state lives on the SBF stack, spread over nested
//! `#[inline(never)]` frames so no frame exceeds SBF's 4 KiB cap: three
//! frames of five symmetric slots each (2.5 KiB), one for the bin-pointer
//! table (3.4 KiB), one for the per-row bins (2.5 KiB). Each frame hands
//! `&mut` to the next; on the way back out, every slot frame
//! `multiply_bins`-collapses its own slots.

use core::mem::{MaybeUninit, size_of};

use crate::aes::{Aes128RoundKeys, aes128_ctr, aes128_key_schedule};
use crate::codec::{MAX_T_ENC, decode_nibbles, shake256_digest, target_and_lambda_seed};
use crate::expand::cell_index;
use crate::gf16::{CHAIN_X, CHAIN_X_INV, mul_z_mod_f, multiply_bins, to_bitsliced};
use crate::params::LAMBDA_SEED_BYTES;

#[cfg(target_endian = "big")]
compile_error!("the expanded key and λ are reinterpreted as little-endian u64 limbs");

// `sol_memset_` is a flat ~100 CU per call (up to its per-byte rate), much
// cheaper than the u64-store loop LLVM emits for multi-KiB zeroing.
#[cfg(any(target_arch = "bpf", target_os = "solana"))]
use solana_define_syscall::definitions::sol_memset_;

/// Log remaining compute units (only with the `cu-trace` feature on SBF).
#[inline(always)]
fn trace() {
    #[cfg(all(feature = "cu-trace", any(target_arch = "bpf", target_os = "solana")))]
    unsafe {
        solana_define_syscall::definitions::sol_log_compute_units_()
    };
}

/// Zero `n` bytes at `dst`.
#[inline(always)]
unsafe fn zero(dst: *mut u8, n: usize) {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    unsafe {
        sol_memset_(dst, 0, n as u64)
    };
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    unsafe {
        core::ptr::write_bytes(dst, 0, n)
    };
}

/// Zero `slot` in place and return it initialised: one `sol_memset_` on
/// SBF, and no by-value move (which would put a second copy in the frame).
#[inline(always)]
fn zero_in_place<T>(slot: &mut MaybeUninit<T>) -> &mut T {
    // SAFETY: only used for arrays of integers and raw pointers, for which
    // all-zero bytes are valid values.
    unsafe {
        zero(slot.as_mut_ptr() as *mut u8, size_of::<T>());
        slot.assume_init_mut()
    }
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

/// Symmetric slots per stack frame (5 × 16 bins × 32 B = 2.5 KiB).
const SLOTS_PER_FRAME: usize = 5;
/// Frames of symmetric slots; `KS ≤ 15`.
const SLOT_FRAMES: usize = 3;

/// Five slots' worth of 16-bin sets.
type SlotBins<const L: usize> = [[[u64; L]; 16]; SLOTS_PER_FRAME];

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
    const { assert!(KS <= SLOTS_PER_FRAME * SLOT_FRAMES) };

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
    slot_frame_0::<N, V, O, K, L, KS>(&ctx, &mut sym);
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

/// `sym[base..]` ← `Σ_v v·bins[v]` for each of this frame's slots.
#[inline(always)]
fn collapse<const L: usize, const KS: usize>(
    bins: &SlotBins<L>,
    sym: &mut [[u64; L]; KS],
    base: usize,
) {
    for i in 0..SLOTS_PER_FRAME {
        if base + i < KS {
            multiply_bins(&bins[i], &mut sym[base + i]);
        }
    }
}

#[inline(never)]
fn slot_frame_0<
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
    let mut b0_mem = MaybeUninit::<SlotBins<L>>::uninit();
    let b0 = zero_in_place(&mut b0_mem);
    slot_frame_1::<N, V, O, K, L, KS>(ctx, sym, b0);
    collapse(b0, sym, 0);
}

#[inline(never)]
fn slot_frame_1<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
    b0: &mut SlotBins<L>,
) {
    let mut b1_mem = MaybeUninit::<SlotBins<L>>::uninit();
    let b1 = zero_in_place(&mut b1_mem);
    slot_frame_2::<N, V, O, K, L, KS>(ctx, sym, b0, b1);
    collapse(b1, sym, SLOTS_PER_FRAME);
}

#[inline(never)]
fn slot_frame_2<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    ctx: &Ctx<N, K, L>,
    sym: &mut [[u64; L]; KS],
    b0: &mut SlotBins<L>,
    b1: &mut SlotBins<L>,
) {
    let mut b2_mem = MaybeUninit::<SlotBins<L>>::uninit();
    let b2 = zero_in_place(&mut b2_mem);
    // Slot `i` lives in frame `i / 5`, position `i % 5`.
    let mut slots = [core::ptr::null_mut::<[u64; L]>(); KS];
    for i in 0..KS {
        let frame = match i / SLOTS_PER_FRAME {
            0 => b0.as_mut_ptr(),
            1 => b1.as_mut_ptr(),
            _ => b2.as_mut_ptr(),
        };
        slots[i] = unsafe { frame.add(i % SLOTS_PER_FRAME) } as *mut [u64; L];
    }
    groups_frame::<N, V, O, K, L, KS>(ctx, &slots);
    collapse(b2, sym, 2 * SLOTS_PER_FRAME);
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
/// by the chain position of `s_c[j]` then ascending `j`, plus each chain
/// position's start in that list. Cell `(r, j)` is `32·r` bytes past its
/// column pointer (column-major key).
struct Groups<const N: usize, const K: usize> {
    cols: [[*const u8; N]; K],
    start: [[u16; 16]; K],
}

/// Live range `[cursor, end)` of one group, as pointers into
/// `Groups::cols`. Rows only ever need columns `j ≥ r`, and a group's
/// smallest live column is dropped as the walk passes it, so the live range
/// is exactly the cells of the current row whose bin is that position's
/// value.
type Range = [*const *const u8; 2];

/// `PS[r][c] = Σ_{j ≥ r} s_c[j]·P[r][j]` without bins: the `multiply_bins`
/// chains consume each group's live cells straight into one accumulator
/// (`acc ← x⁻¹·acc + Σ group`, then the `x` chain). On SBF this is row
/// `r`'s hand-scheduled kernel from `asm/ps_col.s`, which has the row
/// offset `32·r` baked into its load immediates.
#[inline(always)]
fn ps_col<const L: usize>(r: usize, range: &[Range; 15], out: &mut [u64; L]) {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe extern "C" {
            static mayo_ps_col_rows: [unsafe extern "C" fn(*const Range, *mut u64); 86];
        }
        // SAFETY: L = 4, r < 86; the ranges point into live column lists.
        unsafe { (mayo_ps_col_rows[r])(range.as_ptr(), out.as_mut_ptr()) };
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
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
    slots: &[*mut [u64; L]; KS],
) {
    let mut mem = MaybeUninit::<Groups<N, K>>::uninit();
    let g = zero_in_place(&mut mem);
    let epk = ctx.epk.as_ptr() as *const u8;
    for c in 0..K {
        let mut start = [0u16; 17];
        for j in 0..N {
            start[CHAIN_POS[ctx.s[c][j] as usize & 15] as usize + 1] += 1;
        }
        for p in 0..16 {
            start[p + 1] += start[p];
        }
        g.start[c].copy_from_slice(&start[..16]);
        for j in 0..N {
            let p = CHAIN_POS[ctx.s[c][j] as usize & 15] as usize;
            g.cols[c][start[p] as usize] = unsafe { epk.add(cell_index(0, j) * 8 * L) };
            start[p] += 1;
        }
    }
    row_frame::<N, V, O, K, L, KS>(ctx, slots, g);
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
    slots: &[*mut [u64; L]; KS],
    g: &Groups<N, K>,
) {
    // Group ranges as pointers into `g.cols`.
    let mut range = [[[core::ptr::null::<*const u8>(); 2]; 15]; K];
    for c in 0..K {
        let base = g.cols[c].as_ptr();
        for p in 0..15 {
            range[c][p] = unsafe {
                [
                    base.add(g.start[c][p] as usize),
                    base.add(g.start[c][p + 1] as usize),
                ]
            };
        }
    }
    let mut ps = [[0u64; L]; K];
    for r in 0..N {
        for c in 0..K {
            ps_col::<L>(r, &range[c], &mut ps[c]);
            // Column r leaves its group (it is the group's smallest live j).
            let p = CHAIN_POS[ctx.s[c][r] as usize & 15] as usize;
            if p < 15 {
                range[c][p][0] = unsafe { range[c][p][0].add(1) };
            }
        }

        // λ[r]: keystream blocks 2r, 2r+1 (one m-vec), bit-sliced.
        let mut lam = [0u64; L];
        // SAFETY: `[u64; L]` is `8·L` bytes.
        let lam_bytes =
            unsafe { core::slice::from_raw_parts_mut(lam.as_mut_ptr() as *mut u8, 8 * L) };
        aes128_ctr(ctx.rk, ctx.iv, (r * 8 * L / 16) as u32, lam_bytes);
        let lam = to_bitsliced(&lam);
        for l in 0..L {
            ps[0][l] ^= lam[l];
        }

        sps_fan::<N, K, L, KS>(ctx.s, r, &ps, slots);
    }
}

/// Symmetric SPS fan for row `r`: slot `{a, c}` (`a ≤ c`, slot
/// `c(c+1)/2 + a`) gets `PS[r][c]` in bin `s_a[r]` and, off the diagonal,
/// `PS[r][a]` in bin `s_c[r]`. On SBF this is `asm/sps_fan.s` (k = 5).
#[inline(always)]
fn sps_fan<const N: usize, const K: usize, const L: usize, const KS: usize>(
    s: &[[u8; N]; K],
    r: usize,
    ps: &[[u64; L]; K],
    slots: &[*mut [u64; L]; KS],
) {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe extern "C" {
            fn mayo_sps_fan(ps: *const u64, slots: *const *mut [u64; 4], off: *const u64);
        }
        const {
            assert!(
                K == 5 && L == 4 && KS == 15,
                "asm/sps_fan.s is generated for k = 5"
            )
        };
        let mut off = [0u64; K];
        for a in 0..K {
            off[a] = (s[a][r] as u64 & 15) * (8 * L as u64);
        }
        // SAFETY: slots point at 16-bin sets; offsets select one bin each.
        unsafe {
            mayo_sps_fan(
                ps.as_ptr() as *const u64,
                slots.as_ptr() as *const *mut [u64; 4],
                off.as_ptr(),
            )
        };
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    {
        let mut off = [0usize; K];
        for a in 0..K {
            off[a] = s[a][r] as usize & 15;
        }
        let mut slot = 0;
        for c in 0..K {
            for a in 0..=c {
                let set = slots[slot];
                unsafe {
                    let b = &mut *set.add(off[a]);
                    for l in 0..L {
                        b[l] ^= ps[c][l];
                    }
                    if a != c {
                        let b = &mut *set.add(off[c]);
                        for l in 0..L {
                            b[l] ^= ps[a][l];
                        }
                    }
                }
                slot += 1;
            }
        }
    }
}
