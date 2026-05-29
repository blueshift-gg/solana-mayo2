// Indexed loops here mirror the per-nibble unpack — `.iter().enumerate()`
// reads worse against the bit-slice transpose description.
#![allow(clippy::needless_range_loop)]

//! GF(16) = F_2[x] / (x^4 + x + 1) arithmetic for MAYO, **bit-sliced**.
//!
//! Each `m`-vector (m = 64 nibbles) is stored as **4 u64 bit-planes**:
//! `b[0]` holds the low bit of every nibble, `b[1]` holds bit 1, etc.
//! Same 32 B per m-vec as the packed-nibble layout the C reference
//! uses (`[u64; 4]` either way), different interpretation — so XOR
//! addition is bit-for-bit identical (`m_vec_add`), but **scalar
//! multiplication and the `mul_x` / `mul_x_inv` operators collapse to a
//! few register-level XOR-and-rename ops** instead of the ~40-op
//! per-call dance the packed `(t = v & MSB)` trick requires.
//!
//! Specifically, with `b = (b0, b1, b2, b3)` a bit-sliced m-vec:
//! - `m_vec_mul_add_x`     (multiply by `x`     and XOR into acc):
//!   `acc[0] ^= b3; acc[1] ^= b0 ^ b3; acc[2] ^= b1; acc[3] ^= b2`.
//! - `m_vec_mul_add_x_inv` (multiply by `x⁻¹` and XOR into acc):
//!   `acc[0] ^= b0 ^ b1; acc[1] ^= b2; acc[2] ^= b3; acc[3] ^= b0`.
//!
//! Derivation: write `b = b0 + b1·x + b2·x² + b3·x³` per nibble. Then
//! `b·x mod (x⁴+x+1) = b3·(x+1) + b0·x + b1·x² + b2·x³`, i.e. the
//! result's bit `k` is the XOR of input bits whose new exponent (after
//! reduction) is `k`. Same exercise for `x⁻¹ = x³ + 1`. Because each
//! result-bit's contribution is the same across all 64 nibbles of the
//! m-vec, the per-nibble equation lifts unchanged to a u64-wide
//! bit-plane equation.
//!
//! **Wire-format implication**: `Mayo2PreparedPubkey` stores `P1`, `P2`,
//! `P3` in bit-sliced layout. The compact wire pubkey is unchanged
//! (the spec's `pk_seed ‖ P3` packed form); `expand_pk` does the
//! packed→bit-slice transpose once per registration.

/// `acc ^= in` over bit-sliced m-vecs (addition in F_16^m). XOR is
/// format-agnostic — both `[u64; 4]` packed and bit-sliced m-vecs
/// add the same way, since GF(16) addition is per-bit XOR and a
/// bit-plane just groups bits across nibbles instead of within them.
#[inline(always)]
pub fn m_vec_add<const L: usize>(input: &[u64; L], acc: &mut [u64; L]) {
    for i in 0..L {
        acc[i] ^= input[i];
    }
}

/// Bit-sliced `acc ^= in · x` (multiply by the F_16 generator `x` and
/// accumulate). For `L = 4` (the MAYO-2 m-vec shape) this is just 5
/// register-level XOR/move ops on the 4 input bit-planes — vs ~40
/// ops the packed-nibble form needs (per-byte `MSB & v`, then
/// `(v ^ t) << 1 ^ (t >> 3) · 3` per limb).
///
/// `L` stays const-generic so callers using other m sizes still work,
/// but every call site in this crate uses `L = 4`.
#[inline(always)]
pub fn m_vec_mul_add_x<const L: usize>(input: &[u64; L], acc: &mut [u64; L]) {
    // Only the L=4 path is exercised; assert it so a const-eval mismatch
    // doesn't silently compile to nonsense.
    debug_assert_eq!(L, 4);
    // Bit-plane k of `b·x mod (x⁴+x+1)`:
    //   r0 = b3
    //   r1 = b0 ^ b3
    //   r2 = b1
    //   r3 = b2
    acc[0] ^= input[3];
    acc[1] ^= input[0] ^ input[3];
    acc[2] ^= input[1];
    acc[3] ^= input[2];
}

/// Bit-sliced `acc ^= in · x⁻¹` (multiply by `x⁻¹ = x³ + 1` and
/// accumulate). Same ~5-op shape as `m_vec_mul_add_x`, derived the
/// same way: `b · (x³ + 1) = b₀ + b₁·x³ + b₂·x⁴ + b₃·x⁵
///                          + b₀·x³ + b₁·x⁴ + b₂·x⁵ + b₃·x⁶`,
/// which reduces (via `x⁴ = x+1`, `x⁵ = x²+x`, `x⁶ = x³+x²`) to
/// `(b₀ + b₁) + b₂·x + b₃·x² + b₀·x³`.
#[inline(always)]
pub fn m_vec_mul_add_x_inv<const L: usize>(input: &[u64; L], acc: &mut [u64; L]) {
    debug_assert_eq!(L, 4);
    acc[0] ^= input[0] ^ input[1];
    acc[1] ^= input[2];
    acc[2] ^= input[3];
    acc[3] ^= input[0];
}

/// Distribute a 16-bin accumulator into a single m-vec, **overwriting**
/// `out = Σ_{s=0..16} s · bins[s]` in F_16^m. Same Horner-on-bins
/// schedule as the C reference; with bit-sliced `mul_add_x` /
/// `mul_add_x_inv` each step is just ~13 ops (4 reads + 1 XOR + 4
/// read-modify-write) vs ~40 in the packed form, so the whole 14-step
/// schedule drops from ~560 ops to ~180 ops per call.
#[inline]
pub fn m_vec_multiply_bins<const L: usize>(bins: &mut [[u64; L]; 16], out: &mut [u64; L]) {
    let bins_ptr = bins.as_mut_ptr();
    macro_rules! mux {
        ($src:literal, $dst:literal) => {{
            unsafe {
                let lo: &[u64; L] = &*bins_ptr.add($src);
                let hi: &mut [u64; L] = &mut *bins_ptr.add($dst);
                m_vec_mul_add_x::<L>(lo, hi);
            }
        }};
    }
    macro_rules! muxi {
        ($src:literal, $dst:literal) => {{
            unsafe {
                let lo: &[u64; L] = &*bins_ptr.add($src);
                let hi: &mut [u64; L] = &mut *bins_ptr.add($dst);
                m_vec_mul_add_x_inv::<L>(lo, hi);
            }
        }};
    }
    muxi!(5, 10);
    mux!(11, 12);
    muxi!(10, 7);
    mux!(12, 6);
    muxi!(7, 14);
    mux!(6, 3);
    muxi!(14, 15);
    mux!(3, 8);
    muxi!(15, 13);
    mux!(8, 4);
    muxi!(13, 9);
    mux!(4, 2);
    muxi!(9, 1);
    mux!(2, 1);
    *out = bins[1];
}

/// Convert one m-vec from **packed-nibble** layout (16 nibbles per u64,
/// 4 u64s per m-vec) to **bit-sliced** layout (4 u64 bit-planes).
///
/// Naive implementation — 4 × 16 = 64 nibble extracts per m-vec. Only
/// called from `expand_pk` (the >10M-CU mode-2 registration path), so
/// the per-cell cost (~200 ops) doesn't matter against the AES-CTR's
/// ~12M-CU baseline. For 3321 cells the conversion adds ~600 k ops
/// (~300 k CU) to `prepare_into`, well under its current floor.
///
/// Inverse of [`bitslice_to_packed`].
#[inline]
pub fn packed_to_bitslice(packed: &[u64; 4]) -> [u64; 4] {
    let mut bs = [0u64; 4];
    for u in 0..4 {
        let mut p = packed[u];
        for i in 0..16 {
            let nibble = (p & 0xF) as u32;
            let pos = 16 * u + i;
            bs[0] |= ((nibble & 1) as u64) << pos;
            bs[1] |= (((nibble >> 1) & 1) as u64) << pos;
            bs[2] |= (((nibble >> 2) & 1) as u64) << pos;
            bs[3] |= (((nibble >> 3) & 1) as u64) << pos;
            p >>= 4;
        }
    }
    bs
}

/// Inverse of [`packed_to_bitslice`] — used by `compute_rhs` to recover
/// a packed view of the 16 SPS m-vecs (the Horner-in-z evaluation
/// needs byte-level nibble access, which is awkward in bit-sliced
/// form). 16 m-vecs × ~200 ops ≈ 3 k ops, negligible vs ~530 k verify.
#[inline]
pub fn bitslice_to_packed(bs: &[u64; 4]) -> [u64; 4] {
    let mut packed = [0u64; 4];
    for u in 0..4 {
        for i in 0..16 {
            let pos = 16 * u + i;
            let b0 = (bs[0] >> pos) & 1;
            let b1 = (bs[1] >> pos) & 1;
            let b2 = (bs[2] >> pos) & 1;
            let b3 = (bs[3] >> pos) & 1;
            let nibble = b0 | (b1 << 1) | (b2 << 2) | (b3 << 3);
            packed[u] |= nibble << (4 * i);
        }
    }
    packed
}

/// Multiply a single GF(16) nibble pair (`a · b mod x^4+x+1`). Used
/// only by `compute_rhs` (the f-tail polynomial reduction over a
/// byte-addressed scratch), so still in the packed-nibble form.
#[inline]
pub fn mul_f(a: u8, b: u8) -> u8 {
    let a = a as u16;
    let b = b as u16;
    let mut p = (a & 1) * b;
    p ^= (a & 2) * b;
    p ^= (a & 4) * b;
    p ^= (a & 8) * b;
    let top_p = p & 0xF0;
    ((p ^ (top_p >> 4) ^ (top_p >> 3)) & 0x0F) as u8
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Round-trip: packed → bit-slice → packed should be the identity.
    #[test]
    fn bitslice_round_trip() {
        let cases = [
            [0u64; 4],
            [u64::MAX; 4],
            [0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210, 1, 2],
            [0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0, 0, !0],
        ];
        for c in cases {
            let bs = packed_to_bitslice(&c);
            let back = bitslice_to_packed(&bs);
            assert_eq!(c, back, "round-trip failed for {c:#x?}");
        }
    }

    /// Cross-check the bit-sliced `mul_x` against the packed reference
    /// (`m_vec_mul_add_x` in the C ref): for every input m-vec, the
    /// bit-sliced output should match the packed output once converted
    /// back to packed form.
    #[test]
    fn mul_x_matches_packed_reference() {
        // Packed mul_x ref (same body as the pre-bit-slice version).
        fn packed_mul_x(input: [u64; 4]) -> [u64; 4] {
            let mask = 0x8888_8888_8888_8888u64;
            let mut out = [0u64; 4];
            for i in 0..4 {
                let v = input[i];
                let t = v & mask;
                out[i] = ((v ^ t) << 1) ^ (t >> 3).wrapping_mul(3);
            }
            out
        }
        let cases = [
            [0u64; 4],
            [0xFFFF_FFFF_FFFF_FFFF; 4],
            [
                0x0123_4567_89AB_CDEF,
                0xFEDC_BA98_7654_3210,
                0x1111_1111,
                0x8888_8888,
            ],
            [0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0, 0, !0],
        ];
        for c in cases {
            let expected_packed = packed_mul_x(c);
            let bs_in = packed_to_bitslice(&c);
            let mut bs_acc = [0u64; 4];
            m_vec_mul_add_x::<4>(&bs_in, &mut bs_acc);
            let got_packed = bitslice_to_packed(&bs_acc);
            assert_eq!(expected_packed, got_packed, "mul_x mismatch for {c:#x?}");
        }
    }

    /// Cross-check the bit-sliced `mul_x_inv` against the packed
    /// reference for every input.
    #[test]
    fn mul_x_inv_matches_packed_reference() {
        fn packed_mul_x_inv(input: [u64; 4]) -> [u64; 4] {
            let mask = 0x1111_1111_1111_1111u64;
            let mut out = [0u64; 4];
            for i in 0..4 {
                let v = input[i];
                let t = v & mask;
                out[i] = ((v ^ t) >> 1) ^ t.wrapping_mul(9);
            }
            out
        }
        let cases = [
            [0u64; 4],
            [0xFFFF_FFFF_FFFF_FFFF; 4],
            [
                0x0123_4567_89AB_CDEF,
                0xFEDC_BA98_7654_3210,
                0x1111_1111,
                0x8888_8888,
            ],
            [0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0, 0, !0],
        ];
        for c in cases {
            let expected_packed = packed_mul_x_inv(c);
            let bs_in = packed_to_bitslice(&c);
            let mut bs_acc = [0u64; 4];
            m_vec_mul_add_x_inv::<4>(&bs_in, &mut bs_acc);
            let got_packed = bitslice_to_packed(&bs_acc);
            assert_eq!(
                expected_packed, got_packed,
                "mul_x_inv mismatch for {c:#x?}"
            );
        }
    }
}
