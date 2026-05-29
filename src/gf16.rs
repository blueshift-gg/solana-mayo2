//! GF(16) = F_2[x] / (x^4 + x + 1) arithmetic for MAYO.
//!
//! Two views of the same field are needed:
//!
//! - per-nibble multiply on a 64-bit limb that packs 16 GF(16) elements,
//!   used by every `m_vec_mul_add` in `eval_public_map`.
//! - the `mul_table` byte→32-bit table that powers the 4-way parallel
//!   nibble-multiply trick (`tab[i] = a · 2^i` for i = 0..3) the MAYO
//!   reference uses.
//!
//! Addition/subtraction in GF(16) is XOR; negation is identity.

/// `acc ^= in` over 16-nibble-per-limb m-vecs (addition in F_16^m).
#[inline(always)]
pub fn m_vec_add<const L: usize>(input: &[u64; L], acc: &mut [u64; L]) {
    for i in 0..L {
        acc[i] ^= input[i];
    }
}

/// `acc ^= in · x` (multiply by the F_16 generator `x` and accumulate).
/// `x = 2`, so this is a "shift each nibble left by 1, reduce". The
/// reduction folds bit 3 (high) of each nibble back into bits 0 and 1
/// via `x^4 = x + 1`. Matches `m_vec_mul_add_x` in `arithmetic_fixed.h`.
#[inline(always)]
pub fn m_vec_mul_add_x<const L: usize>(input: &[u64; L], acc: &mut [u64; L]) {
    let mask_msb = 0x8888_8888_8888_8888u64;
    for i in 0..L {
        // Read once into a local — the original `let t = input[i] & m;
        // acc[i] ^= ((input[i] ^ t) << 1) ^ …` form has two reads of
        // `input[i]`. LLVM *usually* CSEs, but the explicit local is
        // free and avoids relying on it.
        let v = input[i];
        let t = v & mask_msb;
        // C: `((in ^ t) << 1) ^ ((t >> 3) * 3)`. `t >> 3 <= 0x1111…`, so
        // `(t >> 3) * 3 <= 0x3333…` and the multiply can't overflow u64
        // — `wrapping_mul` is just for parity with the wider helpers and
        // to silence the debug overflow check. Keep the multiply: on
        // SBF it's one native op, beating 2-shift-+-XOR.
        acc[i] ^= ((v ^ t) << 1) ^ (t >> 3).wrapping_mul(3);
    }
}

/// `acc ^= in · x⁻¹` (multiply by the inverse of `x` in F_16 and
/// accumulate). The reduction inverse is `x⁻¹ = x³ + 1` (since
/// `x · (x³ + 1) = x⁴ + x = (x + 1) + x = 1` mod `x⁴ + x + 1`). The
/// effect on a 4-bit nibble: shift right by 1, then fold the old bit 0
/// back into bits 0 and 3. Matches `m_vec_mul_add_x_inv` in the C ref.
#[inline(always)]
pub fn m_vec_mul_add_x_inv<const L: usize>(input: &[u64; L], acc: &mut [u64; L]) {
    let mask_lsb = 0x1111_1111_1111_1111u64;
    for i in 0..L {
        let v = input[i];
        let t = v & mask_lsb;
        // C: `((in ^ t) >> 1) ^ (t * 9)`. `t * 9 <= 0x9999… < 2^64`,
        // so wrap is impossible; the multiply is a native SBF op (one
        // ALU), faster than a 2-shift-XOR reformulation here too.
        acc[i] ^= ((v ^ t) >> 1) ^ t.wrapping_mul(9);
    }
}

/// Distribute a 16-bin accumulator into a single m-vec, **overwriting**
/// `out = Σ_{s=0..16} s · bins[s]` in F_16^m.
///
/// The 14 nested `mul_add_x` / `mul_add_x_inv` calls implement the
/// "Horner-on-bins" schedule from `m_vec_multiply_bins`
/// (`arithmetic_fixed.h`). Skipping per-add scalar broadcasting in the
/// inner P-walk loop is the whole point of the bin trick: each P_cell
/// goes into `bins[s_col[j]]` with a single XOR (an `m_vec_add`)
/// instead of a full `m_vec_mul_add`.
#[inline]
pub fn m_vec_multiply_bins<const L: usize>(bins: &mut [[u64; L]; 16], out: &mut [u64; L]) {
    // The schedule wants two disjoint borrows of `bins` per step.
    // `split_at_mut` does that safely but pays a runtime bounds check
    // every call. Const indices and a single `as_mut_ptr` emit two
    // straight pointer derefs per step instead.
    //
    // SAFETY: every `(src, dst)` pair in the schedule has `src ≠ dst`
    // and both are in `0..16`, so the two pointer derefs alias
    // disjoint elements of the `bins` array.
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

/// Multiply a single GF(16) nibble pair (`a · b mod x^4+x+1`).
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
