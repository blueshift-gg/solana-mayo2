// Indexed loops here mirror the C reference's structure cell-by-cell.
#![allow(clippy::needless_range_loop)]

//! MAYO Round 3 `Verify`: evaluate `P*(s) + L(s)` and compare it with the
//! SHAKE256-derived target `t`. Ports `mayo_verify_epk` →
//! `eval_public_map` → `m_calculate_PS_SPS` + `compute_rhs` from `mayo.c`.
//!
//! The expanded public key is three blocks of m-vecs (bit-sliced, see
//! [`crate::gf16`]):
//!
//! - `P1` — upper-triangular `v × v`, row-major;
//! - `P2` — dense `v × o`, row-major;
//! - `P3` — upper-triangular `o × o`, row-major.
//!
//! Row `r` of the upper-triangular `n × n` matrix `P` therefore covers
//! columns `r..n`: `P1[r, r..v] ‖ P2[r, 0..o]` for `r < v`, `P3[r-v, ..]`
//! otherwise. With the `k` signature vectors `s_0..s_{k-1}`:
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
use crate::gf16::{mul_z_mod_f, multiply_bins, to_bitsliced};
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
    ptr_frame::<N, V, O, K, L, KS>(ctx, &slots);
    collapse(b2, sym, 2 * SLOTS_PER_FRAME);
}

/// Owns the bin-pointer table (`N·K` pointers, 3.4 KiB); the row frame
/// below fills it once it knows where its bins are.
#[inline(never)]
fn ptr_frame<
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
    // Zeroed (null) rather than left uninit: one `sol_memset_`, and sound.
    let mut mem = MaybeUninit::<[[*mut [u64; L]; K]; N]>::uninit();
    row_frame::<N, V, O, K, L, KS>(ctx, slots, zero_in_place(&mut mem));
}

/// `acc ^= cell` into each of the `K` bins listed at `bp`, for `count`
/// consecutive cells starting at `p`. Advances both cursors.
#[inline(always)]
unsafe fn walk<const K: usize, const L: usize>(
    p: &mut *const [u64; L],
    bp: &mut *const *mut [u64; L],
    count: usize,
) {
    for _ in 0..count {
        let cell = unsafe { **p };
        for c in 0..K {
            let b = unsafe { *(*bp).add(c) };
            for l in 0..L {
                unsafe { (*b)[l] ^= cell[l] };
            }
        }
        *p = unsafe { (*p).add(1) };
        *bp = unsafe { (*bp).add(K) };
    }
}

/// The pass over `P`: owns the per-row bins (`K` × 16, 2.5 KiB), walks every
/// row, and fans each row's `PS` into the symmetric slots.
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
    bin_ptrs: &mut [[*mut [u64; L]; K]; N],
) {
    let mut mem = MaybeUninit::<[[[u64; L]; 16]; K]>::uninit();
    let row_bins = zero_in_place(&mut mem);
    // All bin accesses go through raw pointers derived from `rb`, so the
    // pointer table never aliases a live `&mut`.
    let rb = row_bins.as_mut_ptr() as *mut [u64; L];
    for j in 0..N {
        for c in 0..K {
            let v = ctx.s[c][j] as usize & 15;
            bin_ptrs[j][c] = unsafe { rb.add(16 * c + v) };
        }
    }
    let bin_ptrs = bin_ptrs.as_ptr() as *const *mut [u64; L];
    let p1 = ctx.epk.as_ptr();
    // SAFETY: `epk` holds P1 (v(v+1)/2) ‖ P2 (v·o) ‖ P3 m-vecs.
    let p2 = unsafe { p1.add(V * (V + 1) / 2) };
    let mut p1_ptr = p1;
    let mut p3_ptr = unsafe { p2.add(V * O) };
    let mut ps = [[0u64; L]; K];
    for r in 0..N {
        unsafe { zero(rb as *mut u8, size_of::<[[[u64; L]; 16]; K]>()) };
        // Columns r..n of row r: bin pointers for column j start at K·j.
        let mut bp = unsafe { bin_ptrs.add(K * r) };
        if r < V {
            unsafe { walk::<K, L>(&mut p1_ptr, &mut bp, V - r) };
            let mut p2_ptr = unsafe { p2.add(r * O) };
            unsafe { walk::<K, L>(&mut p2_ptr, &mut bp, O) };
        } else {
            unsafe { walk::<K, L>(&mut p3_ptr, &mut bp, N - r) };
        }
        for c in 0..K {
            // SAFETY: column c's 16 bins are contiguous at rb + 16c.
            let bins = unsafe { &*(rb.add(16 * c) as *const [[u64; L]; 16]) };
            multiply_bins(bins, &mut ps[c]);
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

        // Symmetric SPS fan: slot {a, c} (a ≤ c, slot c(c+1)/2 + a) gets
        // PS[r][c] in bin s_a[r] and, off the diagonal, PS[r][a] in bin
        // s_c[r].
        let mut off = [0usize; K];
        for a in 0..K {
            off[a] = ctx.s[a][r] as usize & 15;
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
