// Indexed loops mirror the per-plane bit layout description.
#![allow(clippy::needless_range_loop)]

//! GF(16) = F_2[x] / (x⁴ + x + 1) arithmetic for MAYO-2, **bit-sliced**.
//!
//! An m-vec holds `m = 64` field elements in four u64 limbs. The C
//! reference packs them as nibbles (16 per limb, low nibble first). This
//! crate stores the expanded public key and every verify intermediate as
//! four 64-bit **bit-planes** instead: bit `i` of limb `b` is bit `b` of
//! coefficient `i`.
//!
//! The layout is a fixed bit permutation of the packed form, so addition is
//! still a per-limb XOR. Its payoff is multiplication by `x` / `x⁻¹`, the
//! only two scalings [`multiply_bins`] needs: a register rename plus one
//! XOR. With `b = b₀ + b₁x + b₂x² + b₃x³` per coefficient:
//!
//! - `x·b    = b₃ + (b₀+b₃)x + b₁x² + b₂x³`
//! - `x⁻¹·b  = (b₀+b₁) + b₂x + b₃x² + b₀x³`   (`x⁻¹ = x³ + 1`)
//!
//! `formal_verification/Mayo/BitSlice.lean` proves both formulas;
//! `Mayo/MultiplyBins.lean` that [`multiply_bins`] (and the
//! chain-accumulator form) computes `Σ v·bins[v]`;
//! `Mayo/Reduction.lean` that [`mul_z_mod_f`] multiplies by `z` mod `f`.
//!
//! Functions keep a `const L: usize` limb count for the engine's generic
//! signatures; it is always 4 (asserted in `params`).

/// `a · b` in GF(16) on 4-bit values (carry-less multiply, reduce by
/// `x⁴ + x + 1`). Scalar helper for the non-hot paths (reduction taps).
#[inline(always)]
pub const fn mul(a: u8, b: u8) -> u8 {
    let mut p = (a & 1) * b;
    p ^= (a & 2) * b;
    p ^= (a & 4) * b;
    p ^= (a & 8) * b;
    // Reduce bits 4..6: x⁴ = x + 1.
    let top = p & 0xf0;
    (p ^ (top >> 4) ^ (top >> 3)) & 0x0f
}

/// `x · src` on the four planes.
#[inline(always)]
fn plane_mul_x(s: [u64; 4]) -> [u64; 4] {
    [s[3], s[0] ^ s[3], s[1], s[2]]
}

/// `x⁻¹ · src` on the four planes.
#[inline(always)]
fn plane_mul_x_inv(s: [u64; 4]) -> [u64; 4] {
    [s[0] ^ s[1], s[2], s[3], s[0]]
}

/// `x · v` on a bit-sliced m-vec (host `ps_col`; SBF uses `asm/ps_col.s`).
#[cfg_attr(any(target_arch = "bpf", target_os = "solana"), allow(dead_code))]
#[inline(always)]
pub fn mul_x<const L: usize>(v: &mut [u64; L]) {
    let [a, b, c, d] = plane_mul_x([v[0], v[1], v[2], v[3]]);
    (v[0], v[1], v[2], v[3]) = (a, b, c, d);
}

/// `x⁻¹ · v` on a bit-sliced m-vec (host `ps_col`; SBF uses `asm/ps_col.s`).
#[cfg_attr(any(target_arch = "bpf", target_os = "solana"), allow(dead_code))]
#[inline(always)]
pub fn mul_x_inv<const L: usize>(v: &mut [u64; L]) {
    let [a, b, c, d] = plane_mul_x_inv([v[0], v[1], v[2], v[3]]);
    (v[0], v[1], v[2], v[3]) = (a, b, c, d);
}

/// The `x⁻¹` chain of the 14-step schedule, as bin indices: running
/// value `a ← x⁻¹·a + bins[v]` over these `v` ends in bin 1.
pub const CHAIN_X_INV: [usize; 8] = [5, 10, 7, 14, 15, 13, 9, 1];
/// The `x` chain: `b ← x·b + bins[v]`; the result is `a + x·b`.
pub const CHAIN_X: [usize; 7] = [11, 12, 6, 3, 8, 4, 2];

/// `out = Σ_{v=0..16} v · bins[v]` over F_16^m.
///
/// The 14-step schedule from the C reference (`m_vec_multiply_bins`):
/// each step folds one bin into another scaled by `x` or `x⁻¹`, so the
/// whole distribution costs 14 cheap scalings instead of 15 general
/// multiplications. The C reference interleaves two independent chains —
/// [`CHAIN_X_INV`] and [`CHAIN_X`], which only meet in bin 1 — so two
/// running values are live at once and SBF spills; here each chain runs to
/// completion.
#[inline]
pub fn multiply_bins<const L: usize>(bins: &[[u64; L]; 16], out: &mut [u64; L]) {
    // On SBF, the hand-scheduled kernel in `asm/multiply_bins.s` (same
    // schedule; ~143 instructions vs ~186 from LLVM).
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe extern "C" {
            fn mayo_multiply_bins(bins: *const u64, out: *mut u64);
        }
        // SAFETY: L = 4: 16 bins × 4 limbs read, 4 limbs written.
        unsafe { mayo_multiply_bins(bins.as_ptr() as *const u64, out.as_mut_ptr()) };
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    multiply_bins_rust(bins, out);
}

/// The portable schedule (host builds, and the reference the sBPF kernel is
/// generated from).
#[inline]
#[cfg_attr(any(target_arch = "bpf", target_os = "solana"), allow(dead_code))]
fn multiply_bins_rust<const L: usize>(bins: &[[u64; L]; 16], out: &mut [u64; L]) {
    let ld = |v: usize| {
        let b = &bins[v];
        [b[0], b[1], b[2], b[3]]
    };
    #[inline(always)]
    fn x(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
        [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
    }
    // x⁻¹ chain.
    let mut a = ld(CHAIN_X_INV[0]);
    for v in [10, 7, 14, 15, 13, 9, 1] {
        a = x(ld(v), plane_mul_x_inv(a));
    }
    // x chain, folded into bin 1's running value at the end.
    let mut b = ld(CHAIN_X[0]);
    for v in [12, 6, 3, 8, 4, 2] {
        b = x(ld(v), plane_mul_x(b));
    }
    let [o0, o1, o2, o3] = x(a, plane_mul_x(b));
    (out[0], out[1], out[2], out[3]) = (o0, o1, o2, o3);
}

/// Spread a 16-bit value to bit 0 of each of 16 nibbles.
#[inline(always)]
const fn spread(x: u64) -> u64 {
    let mut x = x & 0xFFFF;
    x = (x | (x << 24)) & 0x0000_00FF_0000_00FF;
    x = (x | (x << 12)) & 0x000F_000F_000F_000F;
    x = (x | (x << 6)) & 0x0303_0303_0303_0303;
    (x | (x << 3)) & 0x1111_1111_1111_1111
}

/// `x` with bit blocks `mask` and `mask << d` exchanged (a delta swap).
#[inline(always)]
const fn delta_swap(x: u64, mask: u64, d: u32) -> u64 {
    let t = ((x >> d) ^ x) & mask;
    x ^ t ^ (t << d)
}

/// Packed-nibble m-vec → bit-sliced m-vec.
///
/// Within a limb, moving bit `4i + b` (bit `b` of nibble `i`) to `16b + i`
/// rotates the 6-bit bit index by two, which is four index-bit swaps — four
/// delta swaps — leaving four 16-bit lanes, one per plane. A 4×4 transpose
/// of those lanes across the limbs then assembles the planes. ~130 ops per
/// m-vec, against ~300 for gathering each plane's bits separately.
#[inline]
pub fn to_bitsliced<const L: usize>(packed: &[u64; L]) -> [u64; L] {
    let mut m = [0u64; 4];
    for u in 0..4 {
        let mut x = packed[u];
        x = delta_swap(x, 0x0a0a_0a0a_0a0a_0a0a, 3);
        x = delta_swap(x, 0x00cc_00cc_00cc_00cc, 6);
        x = delta_swap(x, 0x0000_f0f0_0000_f0f0, 12);
        x = delta_swap(x, 0x0000_0000_ff00_ff00, 24);
        m[u] = x;
    }
    // m[u] lane b = plane b of coefficients 16u..16u+16; transpose lanes.
    const LO32: u64 = 0x0000_0000_FFFF_FFFF;
    const LO16: u64 = 0x0000_FFFF_0000_FFFF;
    let (a0, a2) = ((m[0] & LO32) | (m[2] << 32), (m[0] >> 32) | (m[2] & !LO32));
    let (a1, a3) = ((m[1] & LO32) | (m[3] << 32), (m[1] >> 32) | (m[3] & !LO32));
    let mut bs = [0u64; L];
    bs[0] = (a0 & LO16) | ((a1 & LO16) << 16);
    bs[1] = ((a0 >> 16) & LO16) | (a1 & !LO16);
    bs[2] = (a2 & LO16) | ((a3 & LO16) << 16);
    bs[3] = ((a2 >> 16) & LO16) | (a3 & !LO16);
    bs
}

/// Bit-sliced m-vec → packed-nibble m-vec. Inverse of [`to_bitsliced`].
/// Only the test hook (`Mayo2Signature::__public_map`) uses it.
pub fn to_packed<const L: usize>(bs: &[u64; L]) -> [u64; L] {
    let mut packed = [0u64; L];
    for u in 0..4 {
        let sh = 16 * u;
        packed[u] = spread(bs[0] >> sh)
            | (spread(bs[1] >> sh) << 1)
            | (spread(bs[2] >> sh) << 2)
            | (spread(bs[3] >> sh) << 3);
    }
    packed
}

/// Multiply a bit-sliced m-vec by `z` modulo `f(z) = z^64 + Σ f_tail[i]·z^i`:
/// shift every coefficient up one slot (each plane left by one) and fold
/// the coefficient that falls off the top back in through the four taps.
#[inline(always)]
pub fn mul_z_mod_f<const L: usize>(v: &mut [u64; L], f_tail: &[u8; 4]) {
    let top = ((v[0] >> 63) | ((v[1] >> 62) & 2) | ((v[2] >> 61) & 4) | ((v[3] >> 60) & 8)) as u8;
    v[0] <<= 1;
    v[1] <<= 1;
    v[2] <<= 1;
    v[3] <<= 1;
    let mut jj = 0;
    while jj < 4 {
        let q = mul(top, f_tail[jj]) as u64;
        v[0] ^= (q & 1) << jj;
        v[1] ^= ((q >> 1) & 1) << jj;
        v[2] ^= ((q >> 2) & 1) << jj;
        v[3] ^= ((q >> 3) & 1) << jj;
        jj += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Packed (C reference) `acc ^= a · in` for one m-vec.
    fn packed_mul_add(acc: &mut [u64; 4], a: u8, input: &[u64; 4]) {
        for u in 0..4 {
            for i in 0..16 {
                let c = ((input[u] >> (4 * i)) & 0xf) as u8;
                acc[u] ^= (mul(a, c) as u64) << (4 * i);
            }
        }
    }

    fn rand_vec(seed: &mut u64) -> [u64; 4] {
        let mut out = [0u64; 4];
        for x in out.iter_mut() {
            *seed ^= *seed << 13;
            *seed ^= *seed >> 7;
            *seed ^= *seed << 17;
            *x = *seed;
        }
        out
    }

    #[test]
    fn mul_table_spot_checks() {
        // x · x³ = x⁴ = x + 1
        assert_eq!(mul(2, 8), 3);
        // x⁻¹ = x³ + 1 = 9
        assert_eq!(mul(2, 9), 1);
        for a in 0..16 {
            assert_eq!(mul(a, 1), a);
            assert_eq!(mul(a, 0), 0);
            for b in 0..16 {
                assert_eq!(mul(a, b), mul(b, a));
            }
        }
    }

    #[test]
    fn bitslice_round_trips() {
        let mut seed = 0x1234_5678_9abc_def1u64;
        for _ in 0..200 {
            let v = rand_vec(&mut seed);
            assert_eq!(to_packed(&to_bitsliced(&v)), v);
        }
    }

    #[test]
    fn scalings_match_packed_reference() {
        let mut seed = 0xdead_beef_0bad_f00du64;
        for _ in 0..200 {
            let v = rand_vec(&mut seed);
            let mut want = [0u64; 4];
            packed_mul_add(&mut want, 2, &v);
            let mut got = to_bitsliced(&v);
            mul_x(&mut got);
            assert_eq!(to_packed(&got), want, "mul_x");
            let mut want = [0u64; 4];
            packed_mul_add(&mut want, 9, &v);
            let mut got = to_bitsliced(&v);
            mul_x_inv(&mut got);
            assert_eq!(to_packed(&got), want, "mul_x_inv");
        }
    }

    #[test]
    fn multiply_bins_matches_reference() {
        let mut seed = 0x0123_4567_89ab_cdefu64;
        for _ in 0..50 {
            let mut packed = [[0u64; 4]; 16];
            let mut bins = [[0u64; 4]; 16];
            for v in 0..16 {
                packed[v] = rand_vec(&mut seed);
                bins[v] = to_bitsliced(&packed[v]);
            }
            let mut want = [0u64; 4];
            for v in 0..16 {
                packed_mul_add(&mut want, v as u8, &packed[v]);
            }
            let mut got = [0u64; 4];
            multiply_bins(&bins, &mut got);
            assert_eq!(to_packed(&got), want);
        }
    }

    /// Packed `v ← v·z mod f` exactly as `compute_rhs` in `mayo.c`.
    fn packed_mul_z(v: &mut [u64; 4], f_tail: &[u8; 4]) {
        let top = ((v[3] >> 60) & 0xf) as u8;
        v[3] <<= 4;
        for k in (0..3).rev() {
            v[k + 1] ^= v[k] >> 60;
            v[k] <<= 4;
        }
        for jj in 0..4 {
            v[0] ^= (mul(top, f_tail[jj]) as u64) << (4 * jj);
        }
    }

    #[test]
    fn mul_z_matches_packed_reference() {
        let f_tail = crate::params::mayo2::F_TAIL;
        let mut seed = 0x5555_aaaa_3333_ccccu64;
        for _ in 0..200 {
            let mut p = rand_vec(&mut seed);
            let mut bs = to_bitsliced(&p);
            packed_mul_z(&mut p, &f_tail);
            mul_z_mod_f(&mut bs, &f_tail);
            assert_eq!(to_packed(&bs), p);
        }
    }
}
