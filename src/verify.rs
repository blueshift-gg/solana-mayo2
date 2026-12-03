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
//! **Rows** (`walk_row`). One pass over `P`. For row `r`, every cell
//! `P[r][j]` is XORed into bin `s_c[j]` of each column's 16-bin accumulator
//! (`K` bins per cell, through a precomputed pointer table); a
//! `multiply_bins` per column then yields `PS[r][c] = Σ_v v·bin[v]`, stored.
//! λ enters exactly as in the reference: XORed into `PS[r][0]`.
//!
//! **SPS slots** (`sps_slot`). `SPS` is never formed: `compute_rhs` only
//! reads `SPS[a][c] + SPS[c][a]`, and both halves share one set of bins —
//! `PS[r][c]` in bin `s_a[r]` plus `PS[r][a]` in bin `s_c[r]` — so there are
//! `k(k+1)/2` slots, not `k²`. The bins are never stored either: rows are
//! counting-sorted by `s_a[r]` into the order the `multiply_bins` chains
//! consume bins, so each slot streams its rows straight into one register
//! accumulator (`acc ← x⁻¹·acc + bin`, then the `x` chain).
//! `formal_verification/Mayo/Sps.lean` (`fill_perm`, `spsSlot_offdiag`)
//! and `Mayo/MultiplyBins.lean` (`chainAcc_eq_schedule`) prove the rewrite.
//!
//! **Resumable.** The work is split into units — λ, each row, and the
//! finish (slots, `compute_rhs`, compare) — that [`step`] runs while the
//! caller's budget allows, keeping all state in the [`Workspace`]. A
//! verify too big for one Solana transaction (MAYO-1, MAYO-3) resumes in
//! the next one; [`verify_prepared`] just runs every unit.

use core::mem::size_of;

use crate::aes::{aes128_ctr, aes128_key_schedule};
use crate::codec::{MAX_T_ENC, decode_nibbles, shake256_digest, target_and_lambda_seed};
use crate::gf16::{
    CHAIN_X, CHAIN_X_INV, mul_x, mul_x_inv, mul_z_mod_f, multiply_bins, to_bitsliced,
};
use crate::params::{LAMBDA_SEED_BYTES, MAX_DIGEST_BYTES};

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

/// All state of one verify: ~24 KiB (MAYO-2), ~57 KiB (MAYO-1), ~115 KiB
/// (MAYO-3).
///
/// Too large for the 4 KiB SBF stack frame, so the caller owns it: on SBF
/// a program points it at the heap (`0x3_0000_0000`) for a one-shot verify,
/// or at account data for a verify resumed across transactions; on the host
/// it can live in a `Box`. Contents before `begin` are irrelevant — every
/// field is overwritten or zeroed before it is read. Between steps it holds
/// no pointers that outlive an instruction (they are rebuilt per step), so
/// it can live in an account whose address differs between transactions.
///
/// Type parameters: `N` variables, `K` whip vectors, `L` limbs per m-vec,
/// `KS = K(K+1)/2` symmetric SPS slots.
#[repr(C, align(8))]
pub struct Workspace<const N: usize, const K: usize, const L: usize, const KS: usize> {
    /// Resumable-verify phase (`PHASE_*`).
    phase: u64,
    /// Next P row to walk in `PHASE_WALK`.
    row: u64,
    /// The target `t`, bit-sliced.
    t: [u64; L],
    /// λ seed (AES key ‖ IV) from `tEnc`.
    seed: [u8; LAMBDA_SEED_BYTES],
    /// `SHAKE256(message)` (MAYO-1/2 use the first 32 bytes).
    digest: [u8; MAX_DIGEST_BYTES],
    /// Per-row PS accumulators: `K` columns × 16 bins.
    row_bins: [[[u64; L]; 16]; K],
    /// `PS[r][c]` (λ already folded into column 0).
    ps: [[[u64; L]; K]; N],
    /// For each `a`: pointers to the PS rows, grouped by the chain position
    /// of `s_a[r]` (counting sort), so the SPS stage streams one bin at a
    /// time. Absolute pointers keep the column offset a load immediate.
    groups: [[*const u8; N]; K],
    /// `groups[a][starts[a][v]..starts[a][v+1]]` is the group of value `v`.
    starts: [[u8; 17]; K],
    /// `bin_ptrs[j][c] = &row_bins[c][s_c[j]]`, built once per verify so
    /// the cell walk does no index arithmetic.
    bin_ptrs: [[*mut [u64; L]; K]; N],
    /// λ, one bit-sliced m-vec per variable.
    lambda: [[u64; L]; N],
    /// `SPS[a][c] + SPS[c][a]` (or `SPS[a][a]`), slot `c(c+1)/2 + a`, `a ≤ c`.
    sym: [[u64; L]; KS],
    /// Decoded signature, one nibble per byte.
    s: [[u8; N]; K],
}

impl<const N: usize, const K: usize, const L: usize, const KS: usize> Workspace<N, K, L, KS> {
    /// Byte size of the workspace.
    pub const LEN: usize = size_of::<Self>();

    /// `SHAKE256(message)` of the verify started by `begin` (48 bytes; the
    /// parameter set's digest is its prefix — 32 bytes for MAYO-1/2). Lets a
    /// verify that spans transactions be bound to its message.
    pub fn message_digest(&self) -> &[u8; MAX_DIGEST_BYTES] {
        &self.digest
    }

    /// Reinterpret `LEN` bytes of caller-owned memory as a workspace.
    ///
    /// # Safety
    ///
    /// `ptr` must be 8-byte aligned, valid for reads and writes of
    /// [`Self::LEN`] bytes for `'a`, and not aliased for `'a`. Any bit
    /// pattern is a valid workspace (it is plain integers and pointers that
    /// are rewritten before use), so uninitialised or reused memory is fine.
    pub unsafe fn from_ptr<'a>(ptr: *mut u8) -> &'a mut Self {
        debug_assert!((ptr as usize).is_multiple_of(8));
        unsafe { &mut *(ptr as *mut Self) }
    }
}

/// Everything about a parameter set that the generic engine needs beyond
/// its const-generic dimensions.
pub struct Shape {
    /// `f(z)` tail taps.
    pub f_tail: [u8; 4],
    /// Number of equations `m`.
    pub m: usize,
    /// Signature bytes holding `encode(s)`.
    pub s_bytes: usize,
    /// `m / 2`.
    pub m_bytes: usize,
    /// `SHAKE256(message)` digest bytes.
    pub digest_bytes: usize,
    /// Salt bytes at the end of the signature.
    pub salt_bytes: usize,
}

/// Unpack `n = bytes.len() / m_bytes` nibble-packed m-vecs, laid out back to
/// back at the start of `bytes`, in place into `L`-limb slots (`8·L` bytes
/// each, padding nibbles zeroed). Back to front, as `unpack_m_vecs` in
/// `mayo.c`, since the limb layout is the wider one. A no-op when
/// `m_bytes = 8·L`.
#[inline]
pub fn unpack_in_place<const L: usize>(bytes: &mut [u8], m_bytes: usize, n: usize) {
    if m_bytes == 8 * L {
        return;
    }
    debug_assert!(bytes.len() >= n * 8 * L);
    for i in (0..n).rev() {
        bytes.copy_within(i * m_bytes..(i + 1) * m_bytes, i * 8 * L);
        bytes[i * 8 * L + m_bytes..(i + 1) * 8 * L].fill(0);
    }
}

/// `Workspace::phase`: λ not derived yet.
pub const PHASE_LAMBDA: u64 = 0;
/// `Workspace::phase`: walking P rows from `Workspace::row`.
pub const PHASE_WALK: u64 = 1;
/// `Workspace::phase`: SPS, `compute_rhs` and the comparison remain.
pub const PHASE_FINISH: u64 = 2;
/// `Workspace::phase`: done, the signature is valid.
pub const PHASE_ACCEPTED: u64 = 3;
/// `Workspace::phase`: done, the signature is invalid.
pub const PHASE_REJECTED: u64 = 4;

/// A unit of resumable-verify work, offered to the caller's budget check
/// before it runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unit {
    /// Derive λ: `⌈n·m/32⌉` AES blocks (the biggest unit).
    Lambda,
    /// Walk one row of `P` (at most `n` cells).
    Row,
    /// Group rows, all symmetric SPS slots, `compute_rhs`, compare.
    Finish,
}

/// Outcome of a resumable-verify step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
    /// More work remains; call `step` again (e.g. in the next transaction).
    Pending,
    /// The signature is valid.
    Accepted,
    /// The signature is invalid.
    Rejected,
}

/// Start a verify of `sig` over `message`: hash, derive `t` and the λ seed,
/// decode `s`. Cheap (two SHAKE256 calls); the expensive work is `step`.
#[inline(never)]
pub fn begin<const N: usize, const K: usize, const L: usize, const KS: usize>(
    shape: &Shape,
    message: &[u8],
    sig: &[u8],
    ws: &mut Workspace<N, K, L, KS>,
) {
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
    ws.digest = digest;
    ws.seed
        .copy_from_slice(&t_enc[shape.m_bytes..shape.m_bytes + LAMBDA_SEED_BYTES]);
    // t is the first m/2 bytes of tEnc; the rest of its last limb is zero.
    let mut t_bytes = [0u8; 64];
    t_bytes[..shape.m_bytes].copy_from_slice(&t_enc[..shape.m_bytes]);
    let mut t_packed = [0u64; L];
    for i in 0..L {
        t_packed[i] = u64::from_le_bytes(t_bytes[8 * i..8 * i + 8].try_into().unwrap());
    }
    ws.t = to_bitsliced(&t_packed);
    // s, one nibble per byte.
    // SAFETY: `[[u8; N]; K]` is `K·N` contiguous bytes.
    let s_flat = unsafe { core::slice::from_raw_parts_mut(ws.s.as_mut_ptr() as *mut u8, K * N) };
    decode_nibbles(&sig[..shape.s_bytes], s_flat);
    ws.phase = PHASE_LAMBDA;
    ws.row = 0;
}

/// Run verify units in order while `budget(unit)` allows, from wherever the
/// workspace left off. `budget` is asked before every unit; returning
/// `false` stops with [`Status::Pending`]. With `|_| true` this runs to
/// completion.
///
/// `whip_slots[l]` is the symmetric slot read by whipping label `l`; `epk`
/// is the bit-sliced expanded key (`P1 ‖ P2 ‖ P3`).
#[inline(never)]
pub fn step<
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
    ws: &mut Workspace<N, K, L, KS>,
    mut budget: impl FnMut(Unit) -> bool,
) -> Status {
    debug_assert_eq!(N, V + O);
    debug_assert_eq!(epk.len(), V * (V + 1) / 2 + V * O + O * (O + 1) / 2);
    loop {
        match ws.phase {
            PHASE_LAMBDA => {
                if !budget(Unit::Lambda) {
                    return Status::Pending;
                }
                // SAFETY: `[[u64; L]; N]` is `8·L·N` contiguous bytes.
                let bytes = unsafe {
                    core::slice::from_raw_parts_mut(ws.lambda.as_mut_ptr() as *mut u8, 8 * L * N)
                };
                let seed = ws.seed;
                derive_lambda::<L>(&seed, shape.m_bytes, bytes);
                trace();
                ws.phase = PHASE_WALK;
            }
            PHASE_WALK => {
                build_bin_ptrs(ws);
                while (ws.row as usize) < N {
                    if !budget(Unit::Row) {
                        return Status::Pending;
                    }
                    walk_row::<N, V, O, K, L, KS>(epk, ws, ws.row as usize);
                    ws.row += 1;
                }
                trace();
                ws.phase = PHASE_FINISH;
            }
            PHASE_FINISH => {
                if !budget(Unit::Finish) {
                    return Status::Pending;
                }
                let y = finish(shape, whip_slots, ws);
                let mut diff = 0u64;
                for i in 0..L {
                    diff |= y[i] ^ ws.t[i];
                }
                ws.phase = if diff == 0 {
                    PHASE_ACCEPTED
                } else {
                    PHASE_REJECTED
                };
            }
            PHASE_ACCEPTED => return Status::Accepted,
            _ => return Status::Rejected,
        }
    }
}

/// One-shot verify: [`begin`] then [`step`] to completion.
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
    ws: &mut Workspace<N, K, L, KS>,
) -> bool {
    begin(shape, message, sig, ws);
    step::<N, V, O, K, L, KS>(shape, whip_slots, epk, ws, |_| true) == Status::Accepted
}

/// `(P*(s) + L(s), t)`, both bit-sliced: the whole evaluated vector, so the
/// differential tests can compare it with a reference implementation, not
/// just the accept bit.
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
    ws: &mut Workspace<N, K, L, KS>,
) -> ([u64; L], [u64; L]) {
    begin(shape, message, sig, ws);
    // Run everything but the finish unit, then finish by hand to keep `y`.
    let pending = step::<N, V, O, K, L, KS>(shape, whip_slots, epk, ws, |u| u != Unit::Finish);
    debug_assert_eq!(pending, Status::Pending);
    (finish(shape, whip_slots, ws), ws.t)
}

/// Group rows, every symmetric SPS slot, and `compute_rhs`: returns
/// `P*(s) + L(s)` bit-sliced.
#[inline(never)]
fn finish<const N: usize, const K: usize, const L: usize, const KS: usize>(
    shape: &Shape,
    whip_slots: &[u8; KS],
    ws: &mut Workspace<N, K, L, KS>,
) -> [u64; L] {
    group_rows(ws);
    sps_slots(ws);
    trace();
    // compute_rhs: Horner in z over the whipping labels, highest first, so
    // label l ends up multiplied by z^l.
    let mut acc = [0u64; L];
    for l in (0..KS).rev() {
        mul_z_mod_f(&mut acc, shape.m, &shape.f_tail);
        let v = &ws.sym[whip_slots[l] as usize];
        for i in 0..L {
            acc[i] ^= v[i];
        }
    }
    trace();
    acc
}

/// λ ← `n` m-vecs of AES-128 keystream (key = seed[0..16], block `j` =
/// `AES(IV ⊕ be32(j))` with IV = seed[16..32]), unpacked into `8·L`-byte
/// slots and bit-sliced in place in `bytes` (`n·8L` bytes, any alignment,
/// at least `n·m/2` rounded up to an AES block).
#[inline(never)]
fn derive_lambda<const L: usize>(seed: &[u8], m_bytes: usize, bytes: &mut [u8]) {
    let mut key = [0u8; 16];
    key.copy_from_slice(&seed[..16]);
    let mut iv = [0u8; 16];
    iv.copy_from_slice(&seed[16..LAMBDA_SEED_BYTES]);
    let rk = aes128_key_schedule(&key);
    let n = bytes.len() / (8 * L);
    aes128_ctr(&rk, &iv, 0, &mut bytes[..(n * m_bytes).div_ceil(16) * 16]);
    unpack_in_place::<L>(bytes, m_bytes, n);
    for v in bytes.chunks_exact_mut(8 * L) {
        let p = v.as_mut_ptr() as *mut [u64; L];
        // SAFETY: the chunk is exactly `8·L` bytes; unaligned access.
        unsafe { p.write_unaligned(to_bitsliced(&p.read_unaligned())) };
    }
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

/// `bin_ptrs[j][c] = &row_bins[c][s_c[j]]` for this instruction's mapping
/// of the workspace (rebuilt by every `step` that walks rows).
#[inline(never)]
fn build_bin_ptrs<const N: usize, const K: usize, const L: usize, const KS: usize>(
    ws: &mut Workspace<N, K, L, KS>,
) {
    let rb = ws.row_bins.as_mut_ptr() as *mut [u64; L];
    for j in 0..N {
        for c in 0..K {
            let v = ws.s[c][j] as usize & 15;
            ws.bin_ptrs[j][c] = unsafe { rb.add(16 * c + v) };
        }
    }
}

/// Row `r` of the pass over `P`: bin the row's cells (columns `r..n`) by
/// `s_c[j]` for every column `c`, then `PS[r][c] = Σ_v v·bins[v]`, with λ[r]
/// folded into `PS[r][0]`.
#[inline(always)]
fn walk_row<
    const N: usize,
    const V: usize,
    const O: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
>(
    epk: &[[u64; L]],
    ws: &mut Workspace<N, K, L, KS>,
    r: usize,
) {
    let p1 = epk.as_ptr();
    // SAFETY: `epk` holds P1 (v(v+1)/2) ‖ P2 (v·o) ‖ P3 m-vecs; row r of P1
    // starts after Σ_{i<r} (v−i) cells, row r−v of P3 after Σ_{i<r−v} (o−i).
    let p2 = unsafe { p1.add(V * (V + 1) / 2) };
    let p3 = unsafe { p2.add(V * O) };
    // All bin accesses go through raw pointers derived from these, so the
    // pointer table never aliases a live `&mut`.
    let rb = ws.row_bins.as_mut_ptr() as *mut [u64; L];
    unsafe { zero(rb as *mut u8, size_of::<[[[u64; L]; 16]; K]>()) };
    // Columns r..n of row r: bin pointers for column j start at K·j.
    let mut bp = unsafe { (ws.bin_ptrs.as_ptr() as *const *mut [u64; L]).add(K * r) };
    if r < V {
        let mut p1_ptr = unsafe { p1.add(r * V - r * r.saturating_sub(1) / 2) };
        unsafe { walk::<K, L>(&mut p1_ptr, &mut bp, V - r) };
        let mut p2_ptr = unsafe { p2.add(r * O) };
        unsafe { walk::<K, L>(&mut p2_ptr, &mut bp, O) };
    } else {
        let q = r - V;
        let mut p3_ptr = unsafe { p3.add(q * O - q * q.saturating_sub(1) / 2) };
        unsafe { walk::<K, L>(&mut p3_ptr, &mut bp, N - r) };
    }
    let row = &mut ws.ps[r];
    for c in 0..K {
        // SAFETY: column c's 16 bins are contiguous at rb + 16c.
        let bins = unsafe { &*(rb.add(16 * c) as *const [[u64; L]; 16]) };
        multiply_bins(bins, &mut row[c]);
    }
    for l in 0..L {
        row[0][l] ^= ws.lambda[r][l];
    }
}

/// Position of bin value `v` in the `multiply_bins` chains: the `x⁻¹`
/// chain's bins first (positions 0..8), then the `x` chain's (8..15), then
/// bin 0, which is never read (15).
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

/// Counting-sort the rows by the chain position of `s_a[r]`, for every
/// `a`: `groups[a]` lists the byte offsets of `PS[r]` for the bin consumed
/// first by the chains, then the second, …; `starts[a][p]` is where the
/// bin at chain position `p` begins.
#[inline(never)]
fn group_rows<const N: usize, const K: usize, const L: usize, const KS: usize>(
    ws: &mut Workspace<N, K, L, KS>,
) {
    for a in 0..K {
        let mut count = [0u8; 17];
        for r in 0..N {
            count[CHAIN_POS[ws.s[a][r] as usize & 15] as usize + 1] += 1;
        }
        for p in 0..16 {
            count[p + 1] += count[p];
        }
        ws.starts[a] = count;
        let ps = ws.ps.as_ptr();
        for r in 0..N {
            let p = CHAIN_POS[ws.s[a][r] as usize & 15] as usize;
            ws.groups[a][count[p] as usize] = unsafe { ps.add(r) } as *const u8;
            count[p] += 1;
        }
    }
}

/// `acc ^= PS[r][COL]` for the rows `r` listed in `[*cur, end)`. Advances
/// `cur` to `end`. `COL` is const so its offset is a load immediate.
#[inline(always)]
unsafe fn add_rows<const L: usize, const COL: usize>(
    cur: &mut *const *const u8,
    end: *const *const u8,
    acc: &mut [u64; L],
) {
    while *cur < end {
        let row = unsafe { &*((**cur).add(COL * 8 * L) as *const [u64; L]) };
        for l in 0..L {
            acc[l] ^= row[l];
        }
        *cur = unsafe { cur.add(1) };
    }
}

/// One symmetric SPS slot `{A, C}` (`A ≤ C`).
///
/// The slot is `Σ_v v·bins[v]` for the bins that would collect `PS[r][C]`
/// at `s_A[r]` and `PS[r][A]` at `s_C[r]`; bin `v` is exactly the rows of
/// `A`'s group `v` (column `C`) plus `C`'s group `v` (column `A`). The
/// groups are stored in chain order, so the two `multiply_bins` chains
/// consume each bin straight into one register accumulator
/// (`acc ← x⁻¹·acc + bin`, then `acc ← x·acc + bin`) and no bin is stored.
#[inline(always)]
unsafe fn sps_slot<
    const N: usize,
    const K: usize,
    const L: usize,
    const KS: usize,
    const A: usize,
    const C: usize,
>(
    ws: &Workspace<N, K, L, KS>,
) -> [u64; L] {
    let (ga, gc) = (ws.groups[A].as_ptr(), ws.groups[C].as_ptr());
    let (sa, sc) = (&ws.starts[A], &ws.starts[C]);
    let (mut pa, mut pc) = (ga, gc);
    let mut bin = |p: usize, acc: &mut [u64; L]| unsafe {
        add_rows::<L, C>(&mut pa, ga.add(sa[p + 1] as usize), acc);
        if A != C {
            add_rows::<L, A>(&mut pc, gc.add(sc[p + 1] as usize), acc);
        }
    };
    let mut x_inv = [0u64; L];
    for p in 0..8 {
        mul_x_inv(&mut x_inv);
        bin(p, &mut x_inv);
    }
    let mut x = [0u64; L];
    for p in 8..15 {
        mul_x(&mut x);
        bin(p, &mut x);
    }
    mul_x(&mut x);
    for l in 0..L {
        x_inv[l] ^= x[l];
    }
    x_inv
}

/// All `k(k+1)/2` symmetric SPS slots (slot `c(c+1)/2 + a`, `a ≤ c`), each
/// monomorphised over its `(a, c)` so column offsets are immediates.
#[inline(never)]
fn sps_slots<const N: usize, const K: usize, const L: usize, const KS: usize>(
    ws: &mut Workspace<N, K, L, KS>,
) {
    macro_rules! slots {
        ($($a:literal $c:literal),* $(,)?) => {$(
            if $c < K {
                ws.sym[$c * ($c + 1) / 2 + $a] =
                    unsafe { sps_slot::<N, K, L, KS, $a, $c>(ws) };
            }
        )*};
    }
    slots!(
        0 0,
        0 1, 1 1,
        0 2, 1 2, 2 2,
        0 3, 1 3, 2 3, 3 3,
        0 4, 1 4, 2 4, 3 4, 4 4,
        0 5, 1 5, 2 5, 3 5, 4 5, 5 5,
        0 6, 1 6, 2 6, 3 6, 4 6, 5 6, 6 6,
        0 7, 1 7, 2 7, 3 7, 4 7, 5 7, 6 7, 7 7,
        0 8, 1 8, 2 8, 3 8, 4 8, 5 8, 6 8, 7 8, 8 8,
        0 9, 1 9, 2 9, 3 9, 4 9, 5 9, 6 9, 7 9, 8 9, 9 9,
        0 10, 1 10, 2 10, 3 10, 4 10, 5 10, 6 10, 7 10, 8 10, 9 10, 10 10,
    );
    const { assert!(K <= 11, "sps_slots enumerates pairs for k ≤ 11") };
}
