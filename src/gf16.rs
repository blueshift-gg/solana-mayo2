// Indexed loops mirror the per-limb / per-plane bit layout description.
#![allow(clippy::needless_range_loop)]

//! GF(16) = F_2[x] / (x⁴ + x + 1) arithmetic for MAYO, **bit-sliced**.
//!
//! An m-vec holds `m` field elements in `L = ⌈m/16⌉` u64 limbs. The C
//! reference packs them as nibbles (16 per limb, low nibble first). This
//! crate stores the expanded public key and every verify intermediate in a
//! **bit-sliced** layout instead:
//!
//! - limbs `0..4` are four full 64-bit **planes** for coefficients `0..64`:
//!   bit `i` of limb `b` is bit `b` of coefficient `i`;
//! - limbs `4..L` are **lane limbs**, 16 coefficients each: lane limb `q`
//!   holds coefficients `64 + 16q ..` as four 16-bit **lanes**, bit
//!   `16·b + i` being bit `b` of coefficient `64 + 16q + i`. MAYO-1 (m = 80)
//!   has one full lane limb; MAYO-3 (m = 108) has three, the last using lane
//!   bits `0..12` (the rest stay zero).
//!
//! The layout is a fixed bit permutation of the packed form, so addition is
//! still a per-limb XOR. Its payoff is multiplication by `x` / `x⁻¹`, the
//! only two scalings [`multiply_bins`] needs: on the planes they are pure
//! renames plus one XOR, and on the lane limb a lane rotation plus one XOR.
//!
//! With `b = b₀ + b₁x + b₂x² + b₃x³` per coefficient:
//! - `x·b    = b₃ + (b₀+b₃)x + b₁x² + b₂x³`
//! - `x⁻¹·b  = (b₀+b₁) + b₂x + b₃x² + b₀x³`   (`x⁻¹ = x³ + 1`)
//!
//! `formal_verification/Mayo/BitSlice.lean` proves both formulas and the
//! lane variants; `Mayo/MultiplyBins.lean` that [`multiply_bins`] (and the
//! chain-accumulator form `verify::sps_slot` uses) computes `Σ v·bins[v]`;
//! `Mayo/Reduction.lean` that [`mul_z_mod_f`] multiplies by `z` mod `f`.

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

/// `acc ^= x · src` on bit-sliced m-vecs. The reference form of the
/// scalings the `multiply_bins` chains and [`mul_x`] use; kept for the
/// cross-checks against the packed C formulas.
#[cfg(test)]
#[inline(always)]
pub fn xor_mul_x<const L: usize>(acc: &mut [u64; L], src: &[u64; L]) {
    acc[0] ^= src[3];
    acc[1] ^= src[0] ^ src[3];
    acc[2] ^= src[1];
    acc[3] ^= src[2];
    for q in 4..L {
        acc[q] ^= lane_mul_x([src[q]])[0];
    }
}

/// `acc ^= x⁻¹ · src` on bit-sliced m-vecs (see [`xor_mul_x`]).
#[cfg(test)]
#[inline(always)]
pub fn xor_mul_x_inv<const L: usize>(acc: &mut [u64; L], src: &[u64; L]) {
    acc[0] ^= src[0] ^ src[1];
    acc[1] ^= src[2];
    acc[2] ^= src[3];
    acc[3] ^= src[0];
    for q in 4..L {
        acc[q] ^= lane_mul_x_inv([src[q]])[0];
    }
}

/// `out = Σ_{v=0..16} v · bins[v]` over F_16^m.
///
/// The 14-step schedule from the C reference (`m_vec_multiply_bins`):
/// each step folds one bin into another scaled by `x` or `x⁻¹`, so the
/// whole distribution costs 14 cheap scalings instead of 15 general
/// multiplications. Written as straight-line code over per-bin locals so
/// every intermediate lives in registers across its two-step live range
/// (each step's destination is the next step's source).
///
/// The four planes and (for `L = 5`) the lane limb never interact, so
/// they run as two separate passes: two live bins of 4 limbs fit SBF's
/// registers, two live bins of 5 do not (they spill on every step).
#[inline]
pub fn multiply_bins<const L: usize>(bins: &[[u64; L]; 16], out: &mut [u64; L]) {
    let [o0, o1, o2, o3] = schedule::<4, _, _>(
        |v| {
            let b = &bins[v];
            [b[0], b[1], b[2], b[3]]
        },
        plane_mul_x,
        plane_mul_x_inv,
    );
    out[0] = o0;
    out[1] = o1;
    out[2] = o2;
    out[3] = o3;
    for q in 4..L {
        out[q] = lane_pass(bins.as_ptr() as *const u64, L, q);
    }
}

/// The lane-limb pass of [`multiply_bins`], kept out of line: inlined, the
/// scheduler interleaves its loads with the plane pass and spills.
#[inline(never)]
fn lane_pass(bins: *const u64, stride: usize, limb: usize) -> u64 {
    // SAFETY: called with a `[[u64; stride]; 16]`; limb `limb` of bin v is
    // at `stride·v + limb`.
    let [o] = schedule::<1, _, _>(
        |v| [unsafe { *bins.add(stride * v + limb) }],
        lane_mul_x,
        lane_mul_x_inv,
    );
    o
}

/// `x · v` on a whole bit-sliced m-vec (planes and, for `L = 5`, lanes).
#[inline(always)]
pub fn mul_x<const L: usize>(v: &mut [u64; L]) {
    let [a, b, c, d] = plane_mul_x([v[0], v[1], v[2], v[3]]);
    (v[0], v[1], v[2], v[3]) = (a, b, c, d);
    for q in 4..L {
        v[q] = lane_mul_x([v[q]])[0];
    }
}

/// `x⁻¹ · v` on a whole bit-sliced m-vec.
#[inline(always)]
pub fn mul_x_inv<const L: usize>(v: &mut [u64; L]) {
    let [a, b, c, d] = plane_mul_x_inv([v[0], v[1], v[2], v[3]]);
    (v[0], v[1], v[2], v[3]) = (a, b, c, d);
    for q in 4..L {
        v[q] = lane_mul_x_inv([v[q]])[0];
    }
}

/// The `x⁻¹` chain of the 14-step schedule, as bin indices: running
/// value `a ← x⁻¹·a + bins[v]` over these `v` ends in bin 1.
pub const CHAIN_X_INV: [usize; 8] = [5, 10, 7, 14, 15, 13, 9, 1];
/// The `x` chain: `b ← x·b + bins[v]`; the result is `a + x·b`.
pub const CHAIN_X: [usize; 7] = [11, 12, 6, 3, 8, 4, 2];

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

/// `x · src` on a lane limb (four 16-bit lanes = planes).
#[inline(always)]
fn lane_mul_x(s: [u64; 1]) -> [u64; 1] {
    let h = s[0];
    let t = h >> 48;
    [(h << 16) ^ t ^ (t << 16)]
}

/// `x⁻¹ · src` on a lane limb.
#[inline(always)]
fn lane_mul_x_inv(s: [u64; 1]) -> [u64; 1] {
    let h = s[0];
    [(h >> 16) ^ (h << 48) ^ (h & 0xFFFF)]
}

/// The 14-step `Σ v·bins[v]` schedule over a `W`-limb slice of each bin.
///
/// The C reference interleaves two independent chains — the `x⁻¹` chain
/// 5→10→7→14→15→13→9→1 and the `x` chain 11→12→6→3→8→4→2→1, which only
/// meet in bin 1 — so two running values are live at once and SBF spills.
/// Running each chain to completion keeps one running value live; the
/// first chain's result is parked in a local the compiler can spill once.
#[inline(always)]
fn schedule<const W: usize, F: Fn(usize) -> [u64; W], G: Fn([u64; W]) -> [u64; W]>(
    ld: F,
    mx: G,
    mxi: impl Fn([u64; W]) -> [u64; W],
) -> [u64; W] {
    #[inline(always)]
    fn x<const W: usize>(mut a: [u64; W], b: [u64; W]) -> [u64; W] {
        for i in 0..W {
            a[i] ^= b[i];
        }
        a
    }
    // x⁻¹ chain.
    let mut a = ld(CHAIN_X_INV[0]);
    for v in [10, 7, 14, 15, 13, 9, 1] {
        a = x(ld(v), mxi(a));
    }
    // x chain, folded into bin 1's running value at the end.
    let mut b = ld(CHAIN_X[0]);
    for v in [12, 6, 3, 8, 4, 2] {
        b = x(ld(v), mx(b));
    }
    x(a, mx(b))
}

/// Gather bit `B` of each of the 16 nibbles of `p` into a 16-bit value
/// (nibble `i` → bit `i`). Four-stage SWAR compress.
#[inline(always)]
const fn compress<const B: u32>(p: u64) -> u64 {
    let mut x = (p >> B) & 0x1111_1111_1111_1111;
    x = (x | (x >> 3)) & 0x0303_0303_0303_0303;
    x = (x | (x >> 6)) & 0x000F_000F_000F_000F;
    x = (x | (x >> 12)) & 0x0000_00FF_0000_00FF;
    (x | (x >> 24)) & 0xFFFF
}

/// Inverse of [`compress`]: spread a 16-bit value back to nibble bit `0`.
#[inline(always)]
const fn spread(x: u64) -> u64 {
    let mut x = x & 0xFFFF;
    x = (x | (x << 24)) & 0x0000_00FF_0000_00FF;
    x = (x | (x << 12)) & 0x000F_000F_000F_000F;
    x = (x | (x << 6)) & 0x0303_0303_0303_0303;
    (x | (x << 3)) & 0x1111_1111_1111_1111
}

/// Packed-nibble m-vec → bit-sliced m-vec (see the module docs).
#[inline]
pub fn to_bitsliced<const L: usize>(packed: &[u64; L]) -> [u64; L] {
    let mut bs = [0u64; L];
    for u in 0..4 {
        let p = packed[u];
        let sh = 16 * u;
        bs[0] |= compress::<0>(p) << sh;
        bs[1] |= compress::<1>(p) << sh;
        bs[2] |= compress::<2>(p) << sh;
        bs[3] |= compress::<3>(p) << sh;
    }
    for q in 4..L {
        let p = packed[q];
        bs[q] = compress::<0>(p)
            | (compress::<1>(p) << 16)
            | (compress::<2>(p) << 32)
            | (compress::<3>(p) << 48);
    }
    bs
}

/// Bit-sliced m-vec → packed-nibble m-vec. Inverse of [`to_bitsliced`].
/// Only the test hook ([`crate::Mayo1Signature::__public_map`]) uses it.
pub fn to_packed<const L: usize>(bs: &[u64; L]) -> [u64; L] {
    let mut packed = [0u64; L];
    for u in 0..4 {
        let sh = 16 * u;
        packed[u] = spread(bs[0] >> sh)
            | (spread(bs[1] >> sh) << 1)
            | (spread(bs[2] >> sh) << 2)
            | (spread(bs[3] >> sh) << 3);
    }
    for q in 4..L {
        let h = bs[q];
        packed[q] =
            spread(h) | (spread(h >> 16) << 1) | (spread(h >> 32) << 2) | (spread(h >> 48) << 3);
    }
    packed
}

/// Multiply a bit-sliced m-vec of `m` coefficients by `z` modulo
/// `f(z) = z^m + Σ f_tail[i]·z^i`: shift every coefficient up one slot and
/// fold the coefficient that falls off the top back in through the four
/// tail taps.
#[inline(always)]
pub fn mul_z_mod_f<const L: usize>(v: &mut [u64; L], m: usize, f_tail: &[u8; 4]) {
    const LANE_BIT0: u64 = 0x0001_0001_0001_0001;
    let top: u8;
    if L == 4 {
        top = ((v[0] >> 63) | ((v[1] >> 62) & 2) | ((v[2] >> 61) & 4) | ((v[3] >> 60) & 8)) as u8;
    } else {
        // Coefficient m−1 is lane bit `p` of the last lane limb.
        let p = (m - 1 - 64) % 16;
        let h = v[L - 1];
        top = (((h >> p) & 1)
            | ((h >> (p + 15)) & 2)
            | ((h >> (p + 30)) & 4)
            | ((h >> (p + 45)) & 8)) as u8;
        // Lane limbs, top down: shift each lane up one bit, carrying lane
        // bit 15 of the limb below (or plane bit 63) into lane bit 0, and
        // drop the slot past coefficient m−1 (it is `top`, reduced below).
        let mut q = L - 1;
        while q >= 4 {
            let below = if q == 4 {
                (v[0] >> 63) | ((v[1] >> 63) << 16) | ((v[2] >> 63) << 32) | ((v[3] >> 63) << 48)
            } else {
                (v[q - 1] >> 15) & LANE_BIT0
            };
            v[q] = ((v[q] << 1) & !LANE_BIT0) | below;
            q -= 1;
        }
        if p < 15 {
            v[L - 1] &= LANE_BIT0 * ((1u64 << (p + 1)) - 1);
        }
    }
    v[0] <<= 1;
    v[1] <<= 1;
    v[2] <<= 1;
    v[3] <<= 1;
    // Reduction taps land on coefficients 0..4 (always in the planes).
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

    /// Packed (C reference) `acc ^= a · in` for one m-vec of L limbs.
    fn packed_mul_add<const L: usize>(acc: &mut [u64; L], a: u8, input: &[u64; L]) {
        for u in 0..L {
            for i in 0..16 {
                let c = ((input[u] >> (4 * i)) & 0xf) as u8;
                acc[u] ^= (mul(a, c) as u64) << (4 * i);
            }
        }
    }

    fn rand_vec<const L: usize>(seed: &mut u64) -> [u64; L] {
        let mut out = [0u64; L];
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

    fn round_trip<const L: usize>() {
        let mut seed = 0x1234_5678_9abc_def1u64;
        for _ in 0..200 {
            let v = rand_vec::<L>(&mut seed);
            assert_eq!(to_packed(&to_bitsliced(&v)), v);
        }
    }

    #[test]
    fn bitslice_round_trips() {
        round_trip::<4>();
        round_trip::<5>();
        round_trip::<7>();
    }

    fn scaling_matches_packed<const L: usize>() {
        let mut seed = 0xdead_beef_0bad_f00du64;
        for _ in 0..200 {
            let v = rand_vec::<L>(&mut seed);
            let bs = to_bitsliced(&v);
            let mut want = [0u64; L];
            packed_mul_add(&mut want, 2, &v);
            let mut got = [0u64; L];
            xor_mul_x(&mut got, &bs);
            assert_eq!(to_packed(&got), want, "mul_x L={L}");
            let mut want = [0u64; L];
            packed_mul_add(&mut want, 9, &v);
            let mut got = [0u64; L];
            xor_mul_x_inv(&mut got, &bs);
            assert_eq!(to_packed(&got), want, "mul_x_inv L={L}");
        }
    }

    #[test]
    fn scalings_match_packed_reference() {
        scaling_matches_packed::<4>();
        scaling_matches_packed::<5>();
        scaling_matches_packed::<7>();
    }

    fn bins_match_reference<const L: usize>() {
        let mut seed = 0x0123_4567_89ab_cdefu64;
        for _ in 0..50 {
            let mut packed = [[0u64; L]; 16];
            let mut bins = [[0u64; L]; 16];
            for v in 0..16 {
                packed[v] = rand_vec::<L>(&mut seed);
                bins[v] = to_bitsliced(&packed[v]);
            }
            let mut want = [0u64; L];
            for v in 0..16 {
                packed_mul_add(&mut want, v as u8, &packed[v]);
            }
            let mut got = [0u64; L];
            multiply_bins(&bins, &mut got);
            assert_eq!(to_packed(&got), want, "multiply_bins L={L}");
        }
    }

    #[test]
    fn multiply_bins_matches_reference() {
        bins_match_reference::<4>();
        bins_match_reference::<5>();
        bins_match_reference::<7>();
    }

    /// Packed `v ← v·z mod f` exactly as `compute_rhs` in `mayo.c`, plus
    /// clearing the nibbles past `m` (the C code leaves garbage there that
    /// it never reads).
    fn packed_mul_z<const L: usize>(v: &mut [u64; L], m: usize, f_tail: &[u8; 4]) {
        let top_pos = ((m - 1) % 16) * 4;
        let top = ((v[L - 1] >> top_pos) & 0xf) as u8;
        v[L - 1] <<= 4;
        for k in (0..L - 1).rev() {
            v[k + 1] ^= v[k] >> 60;
            v[k] <<= 4;
        }
        for jj in 0..4 {
            v[0] ^= (mul(top, f_tail[jj]) as u64) << (4 * jj);
        }
        if !m.is_multiple_of(16) {
            v[L - 1] &= (1u64 << (4 * (m % 16))) - 1;
        }
    }

    fn mul_z_matches<const L: usize>(m: usize, f_tail: [u8; 4]) {
        let mut seed = 0x5555_aaaa_3333_ccccu64;
        for _ in 0..200 {
            let mut p = rand_vec::<L>(&mut seed);
            if !m.is_multiple_of(16) {
                p[L - 1] &= (1u64 << (4 * (m % 16))) - 1;
            }
            let mut bs = to_bitsliced(&p);
            packed_mul_z(&mut p, m, &f_tail);
            mul_z_mod_f(&mut bs, m, &f_tail);
            assert_eq!(to_packed(&bs), p, "mul_z L={L}");
        }
    }

    #[test]
    fn mul_z_matches_packed_reference() {
        mul_z_matches::<5>(80, crate::params::mayo1::F_TAIL);
        mul_z_matches::<4>(64, crate::params::mayo2::F_TAIL);
        mul_z_matches::<7>(108, crate::params::mayo3::F_TAIL);
    }
}
