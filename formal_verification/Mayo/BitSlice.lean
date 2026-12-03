/-
  Mayo.BitSlice — the bit-sliced m-vec layout of `src/gf16.rs` (MAYO-2).

  MAYO-2 has m = 64, so an m-vec is exactly four u64 **planes**
  (`L = 4`): bit `i` of limb `b` is bit `b` of coefficient `i`.

  What is proved here:

  (a) Per-nibble formulas (`mul_two_ofBits`, `mul_nine_ofBits`,
      `bits_mul_two`, `bits_mul_nine`): for every `b = b₀ + b₁x + b₂x² + b₃x³`,
          `2·b` has bits `(b₃, b₀⊕b₃, b₁, b₂)`,
          `9·b` has bits `(b₀⊕b₁, b₂, b₃, b₀)`   (`9 = x³+1 = x⁻¹`).
      Lifted to the planes (`coeff_mulX`, `coeff_mulXInv` for the
      `plane_mul_x` / `plane_mul_x_inv` that `multiply_bins` uses;
      `coeff_xorMulX`, `coeff_xorMulXInv` for `xor_mul_x` /
      `xor_mul_x_inv`): at *every* coefficient position `i` they compute
      `2·src[i]` / `9·src[i]` (resp. `acc[i] + 2·src[i]`, `acc[i] + 9·src[i]`).
      The argument is per-bit (bit `i` of a plane only ever meets bit `i`
      of other planes), which is exactly "lane-wise independence".

  (b) `compress::<B>` (the 4-stage SWAR gather `to_bitsliced` applies to
      each of the 4 packed limbs) sends bit `B` of nibble `i` to bit `i`,
      `i < 16`, and clears bits 16..63 (`compress_getLsbD`, `compress_high`,
      B = 0..3), and `spread` undoes it (`spread_compress`, `compress_spread`).

  Bit-slicing is a fixed bit permutation, so addition stays a limb-wise
  XOR (`coeff_xor`).
-/

import Std.Tactic.BVDecide
import Mayo.GF16

namespace Mayo

open GF16

-- ============================================================================
-- (a) Per-nibble plane formulas
-- ============================================================================

/-- Adding two elements adds their bits. -/
theorem ofBits_add : ∀ a0 a1 a2 a3 c0 c1 c2 c3 : Bool,
    ofBits a0 a1 a2 a3 + ofBits c0 c1 c2 c3 = ofBits (a0 ^^ c0) (a1 ^^ c1) (a2 ^^ c2) (a3 ^^ c3) := by
  decide

/-- `x · (b₀ + b₁x + b₂x² + b₃x³) = b₃ + (b₀+b₃)x + b₁x² + b₂x³`. -/
theorem mul_two_ofBits : ∀ b0 b1 b2 b3 : Bool,
    (2 : GF16) * ofBits b0 b1 b2 b3 = ofBits b3 (b0 ^^ b3) b1 b2 := by
  decide

/-- `x⁻¹ · (b₀ + b₁x + b₂x² + b₃x³) = (b₀+b₁) + b₂x + b₃x² + b₀x³`. -/
theorem mul_nine_ofBits : ∀ b0 b1 b2 b3 : Bool,
    (9 : GF16) * ofBits b0 b1 b2 b3 = ofBits (b0 ^^ b1) b2 b3 b0 := by
  decide

/-- The same two formulas phrased with `bit`, for every `b : GF16`. -/
theorem bits_mul_two : ∀ b : GF16,
    ((2 : GF16) * b).bit 0 = b.bit 3 ∧ ((2 : GF16) * b).bit 1 = (b.bit 0 ^^ b.bit 3) ∧
    ((2 : GF16) * b).bit 2 = b.bit 1 ∧ ((2 : GF16) * b).bit 3 = b.bit 2 := by
  decide

theorem bits_mul_nine : ∀ b : GF16,
    ((9 : GF16) * b).bit 0 = (b.bit 0 ^^ b.bit 1) ∧ ((9 : GF16) * b).bit 1 = b.bit 2 ∧
    ((9 : GF16) * b).bit 2 = b.bit 3 ∧ ((9 : GF16) * b).bit 3 = b.bit 0 := by
  decide

/-- Limbs 0..3 of a bit-sliced m-vec (the whole m-vec when `L = 4`). -/
structure Planes where
  p0 : BitVec 64
  p1 : BitVec 64
  p2 : BitVec 64
  p3 : BitVec 64

namespace Planes

/-- Coefficient `i` (`i < 64`): bit `b` is bit `i` of plane `b`. -/
def coeff (P : Planes) (i : Nat) : GF16 :=
  ofBits (P.p0.getLsbD i) (P.p1.getLsbD i) (P.p2.getLsbD i) (P.p3.getLsbD i)

/-- Limb-wise XOR (m-vec addition). -/
def xor (A B : Planes) : Planes := ⟨A.p0 ^^^ B.p0, A.p1 ^^^ B.p1, A.p2 ^^^ B.p2, A.p3 ^^^ B.p3⟩

/-- `xor_mul_x` on limbs 0..3, verbatim:
    `acc[0] ^= src[3]; acc[1] ^= src[0] ^ src[3]; acc[2] ^= src[1]; acc[3] ^= src[2]`. -/
def xorMulX (acc src : Planes) : Planes :=
  ⟨acc.p0 ^^^ src.p3, acc.p1 ^^^ (src.p0 ^^^ src.p3), acc.p2 ^^^ src.p1, acc.p3 ^^^ src.p2⟩

/-- `xor_mul_x_inv` on limbs 0..3, verbatim:
    `acc[0] ^= src[0] ^ src[1]; acc[1] ^= src[2]; acc[2] ^= src[3]; acc[3] ^= src[0]`. -/
def xorMulXInv (acc src : Planes) : Planes :=
  ⟨acc.p0 ^^^ (src.p0 ^^^ src.p1), acc.p1 ^^^ src.p2, acc.p2 ^^^ src.p3, acc.p3 ^^^ src.p0⟩

/-- `plane_mul_x` (used by `multiply_bins`): `[s[3], s[0] ^ s[3], s[1], s[2]]`. -/
def mulX (s : Planes) : Planes := ⟨s.p3, s.p0 ^^^ s.p3, s.p1, s.p2⟩

/-- `plane_mul_x_inv` (used by `multiply_bins`): `[s[0] ^ s[1], s[2], s[3], s[0]]`. -/
def mulXInv (s : Planes) : Planes := ⟨s.p0 ^^^ s.p1, s.p2, s.p3, s.p0⟩

theorem coeff_xor (A B : Planes) (i : Nat) : (xor A B).coeff i = A.coeff i + B.coeff i := by
  simp only [coeff, xor, BitVec.getLsbD_xor, ofBits_add]

theorem coeff_xorMulX (acc src : Planes) (i : Nat) :
    (xorMulX acc src).coeff i = acc.coeff i + 2 * src.coeff i := by
  simp only [coeff, xorMulX, BitVec.getLsbD_xor, mul_two_ofBits, ofBits_add]

theorem coeff_xorMulXInv (acc src : Planes) (i : Nat) :
    (xorMulXInv acc src).coeff i = acc.coeff i + 9 * src.coeff i := by
  simp only [coeff, xorMulXInv, BitVec.getLsbD_xor, mul_nine_ofBits, ofBits_add]

theorem coeff_mulX (src : Planes) (i : Nat) : (mulX src).coeff i = 2 * src.coeff i := by
  simp only [coeff, mulX, BitVec.getLsbD_xor, mul_two_ofBits]

theorem coeff_mulXInv (src : Planes) (i : Nat) : (mulXInv src).coeff i = 9 * src.coeff i := by
  simp only [coeff, mulXInv, BitVec.getLsbD_xor, mul_nine_ofBits]

end Planes

-- ============================================================================
-- (b) `to_bitsliced`: four delta swaps per limb + a 4×4 lane transpose
-- ============================================================================

/-- `delta_swap(x, mask, d)`, verbatim: `t = ((x >> d) ^ x) & mask; x ^ t ^ (t << d)`. -/
def deltaSwap (x mask : BitVec 64) (d : Nat) : BitVec 64 :=
  let t := ((x >>> d) ^^^ x) &&& mask
  x ^^^ t ^^^ (t <<< d)

/-- The per-limb stage of `to_bitsliced`: the four delta swaps, in order. -/
def limbSwap (x : BitVec 64) : BitVec 64 :=
  let x := deltaSwap x 0x0a0a0a0a0a0a0a0a 3
  let x := deltaSwap x 0x00cc00cc00cc00cc 6
  let x := deltaSwap x 0x0000f0f00000f0f0 12
  deltaSwap x 0x00000000ff00ff00 24

/-- Bit-vector form with symbolic indices (bit-blasted through barrel
    shifters): bit `16b + i` of `limbSwap x` is bit `4i + b` of `x`. -/
theorem limbSwap_bit_bv (x b i : BitVec 64) (hb : b < 4) (hi : i < 16) :
    (limbSwap x >>> (16 * b + i)) &&& 1 = (x >>> (4 * i + b)) &&& 1 := by
  simp only [limbSwap, deltaSwap]
  bv_decide

/-- **Delta swaps**: bit `16b + i` of `limbSwap x` (lane `b`, position `i`)
    is bit `4i + b` of `x` (bit `b` of nibble `i`), for `b < 4`, `i < 16`. -/
theorem limbSwap_getLsbD (x : BitVec 64) (b i : Nat) (hb : b < 4) (hi : i < 16) :
    (limbSwap x).getLsbD (16 * b + i) = x.getLsbD (4 * i + b) := by
  have t1 : (1 : BitVec 64).getLsbD 0 = true := rfl
  have t4 : (4 : BitVec 64).toNat = 4 := rfl
  have t16 : (16 : BitVec 64).toNat = 16 := rfl
  have h := limbSwap_bit_bv x (BitVec.ofNat 64 b) (BitVec.ofNat 64 i)
    (by rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hb)
    (by rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi)
  have h0 := congrArg (fun y : BitVec 64 => y.getLsbD 0) h
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, t1, t4, t16, Bool.and_true,
    Nat.add_zero] at h0
  rw [Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (a := 16 * b) (by omega), Nat.mod_eq_of_lt (a := 4 * i) (by omega),
    Nat.mod_eq_of_lt (a := 16 * b + i) (by omega),
    Nat.mod_eq_of_lt (a := 4 * i + b) (by omega)] at h0
  exact h0

/-- The lane transpose of `to_bitsliced`, verbatim: `m u` lane `b` →
    plane `b` lane `u`. -/
def transpose (m0 m1 m2 m3 : BitVec 64) : Planes :=
  let lo32 : BitVec 64 := 0x00000000FFFFFFFF
  let lo16 : BitVec 64 := 0x0000FFFF0000FFFF
  let a0 := (m0 &&& lo32) ||| (m2 <<< 32)
  let a2 := (m0 >>> 32) ||| (m2 &&& ~~~lo32)
  let a1 := (m1 &&& lo32) ||| (m3 <<< 32)
  let a3 := (m1 >>> 32) ||| (m3 &&& ~~~lo32)
  ⟨(a0 &&& lo16) ||| ((a1 &&& lo16) <<< 16), ((a0 >>> 16) &&& lo16) ||| (a1 &&& ~~~lo16),
   (a2 &&& lo16) ||| ((a3 &&& lo16) <<< 16), ((a2 >>> 16) &&& lo16) ||| (a3 &&& ~~~lo16)⟩

/-- `to_bitsliced`, verbatim, on packed limbs `q 0 .. q 3`. -/
def toBitsliced (q : Nat → BitVec 64) : Planes :=
  transpose (limbSwap (q 0)) (limbSwap (q 1)) (limbSwap (q 2)) (limbSwap (q 3))

/-- Plane `b` of a bit-sliced m-vec. -/
def Planes.get (P : Planes) : Nat → BitVec 64
  | 0 => P.p0
  | 1 => P.p1
  | 2 => P.p2
  | _ => P.p3

/-- 16-bit lane `k` of a limb. -/
def lane16 (x : BitVec 64) (k : Nat) : BitVec 16 := x.extractLsb' (16 * k) 16

/-- **Transpose** (`bv_decide`): lane `u` of plane `b` is lane `b` of `m u`,
    all 16 `(b, u)`. -/
theorem transpose_lanes (m0 m1 m2 m3 : BitVec 64) :
    let P := transpose m0 m1 m2 m3
    (lane16 P.p0 0 = lane16 m0 0 ∧ lane16 P.p0 1 = lane16 m1 0 ∧
     lane16 P.p0 2 = lane16 m2 0 ∧ lane16 P.p0 3 = lane16 m3 0) ∧
    (lane16 P.p1 0 = lane16 m0 1 ∧ lane16 P.p1 1 = lane16 m1 1 ∧
     lane16 P.p1 2 = lane16 m2 1 ∧ lane16 P.p1 3 = lane16 m3 1) ∧
    (lane16 P.p2 0 = lane16 m0 2 ∧ lane16 P.p2 1 = lane16 m1 2 ∧
     lane16 P.p2 2 = lane16 m2 2 ∧ lane16 P.p2 3 = lane16 m3 2) ∧
    (lane16 P.p3 0 = lane16 m0 3 ∧ lane16 P.p3 1 = lane16 m1 3 ∧
     lane16 P.p3 2 = lane16 m2 3 ∧ lane16 P.p3 3 = lane16 m3 3) := by
  simp only [transpose, lane16]
  bv_decide

private theorem bit_of_lane {x y : BitVec 64} {s t : Nat} (h : lane16 x s = lane16 y t)
    (j : Nat) (hj : j < 16) : x.getLsbD (16 * s + j) = y.getLsbD (16 * t + j) := by
  have := congrArg (fun z : BitVec 16 => z.getLsbD j) h
  simpa [lane16, BitVec.getLsbD_extractLsb', hj] using this

theorem transpose_getLsbD (m : Nat → BitVec 64) (b u j : Nat) (hb : b < 4) (hu : u < 4)
    (hj : j < 16) :
    ((transpose (m 0) (m 1) (m 2) (m 3)).get b).getLsbD (16 * u + j) =
      (m u).getLsbD (16 * b + j) := by
  obtain ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩, ⟨e20, e21, e22, e23⟩,
    ⟨e30, e31, e32, e33⟩⟩ := transpose_lanes (m 0) (m 1) (m 2) (m 3)
  match b, u, hb, hu with
  | 0, 0, _, _ => exact bit_of_lane e00 j hj
  | 0, 1, _, _ => exact bit_of_lane e01 j hj
  | 0, 2, _, _ => exact bit_of_lane e02 j hj
  | 0, 3, _, _ => exact bit_of_lane e03 j hj
  | 1, 0, _, _ => exact bit_of_lane e10 j hj
  | 1, 1, _, _ => exact bit_of_lane e11 j hj
  | 1, 2, _, _ => exact bit_of_lane e12 j hj
  | 1, 3, _, _ => exact bit_of_lane e13 j hj
  | 2, 0, _, _ => exact bit_of_lane e20 j hj
  | 2, 1, _, _ => exact bit_of_lane e21 j hj
  | 2, 2, _, _ => exact bit_of_lane e22 j hj
  | 2, 3, _, _ => exact bit_of_lane e23 j hj
  | 3, 0, _, _ => exact bit_of_lane e30 j hj
  | 3, 1, _, _ => exact bit_of_lane e31 j hj
  | 3, 2, _, _ => exact bit_of_lane e32 j hj
  | 3, 3, _, _ => exact bit_of_lane e33 j hj

/-- **`to_bitsliced` is the bit-slice layout**: for every coefficient
    `i < 64` and bit `b < 4`, bit `i` of plane `b` is bit `4·(i mod 16) + b`
    of `packed[i / 16]` (bit `b` of nibble `i mod 16` of limb `i / 16`). -/
theorem toBitsliced_getLsbD (q : Nat → BitVec 64) (i b : Nat) (hi : i < 64) (hb : b < 4) :
    ((toBitsliced q).get b).getLsbD i = (q (i / 16)).getLsbD (4 * (i % 16) + b) := by
  have hi' : i = 16 * (i / 16) + i % 16 := (Nat.div_add_mod i 16).symm
  have hj : i % 16 < 16 := Nat.mod_lt _ (by decide)
  have hu : i / 16 < 4 := by omega
  conv => lhs; rw [hi']
  unfold toBitsliced
  rw [transpose_getLsbD (fun u => limbSwap (q u)) b (i / 16) (i % 16) hb hu hj,
    limbSwap_getLsbD _ _ _ hb hj]

/-- Coefficient form: coefficient `i` of `to_bitsliced(packed)` is nibble
    `i mod 16` of `packed[i / 16]`. -/
theorem toBitsliced_coeff (q : Nat → BitVec 64) (i : Nat) (hi : i < 64) :
    (toBitsliced q).coeff i =
      ofBits ((q (i / 16)).getLsbD (4 * (i % 16) + 0)) ((q (i / 16)).getLsbD (4 * (i % 16) + 1))
        ((q (i / 16)).getLsbD (4 * (i % 16) + 2)) ((q (i / 16)).getLsbD (4 * (i % 16) + 3)) := by
  rw [← toBitsliced_getLsbD q i 0 hi (by decide), ← toBitsliced_getLsbD q i 1 hi (by decide),
    ← toBitsliced_getLsbD q i 2 hi (by decide), ← toBitsliced_getLsbD q i 3 hi (by decide)]
  rfl

-- ----------------------------------------------------------------------------
-- `spread` / `to_packed` (test-only inverse)
-- ----------------------------------------------------------------------------

/-- `spread`, verbatim (used only by the test-only `to_packed`). -/
def spread (x : BitVec 64) : BitVec 64 :=
  let x := x &&& 0xFFFF
  let x := (x ||| (x <<< 24)) &&& 0x000000FF000000FF
  let x := (x ||| (x <<< 12)) &&& 0x000F000F000F000F
  let x := (x ||| (x <<< 6)) &&& 0x0303030303030303
  (x ||| (x <<< 3)) &&& 0x1111111111111111

/-- `to_packed` limb `u`, verbatim. -/
def toPackedLimb (P : Planes) (u : Nat) : BitVec 64 :=
  spread (P.p0 >>> (16 * u)) ||| (spread (P.p1 >>> (16 * u)) <<< 1) |||
    (spread (P.p2 >>> (16 * u)) <<< 2) ||| (spread (P.p3 >>> (16 * u)) <<< 3)

/-- `to_packed ∘ to_bitsliced = id` (each of the four limbs, `bv_decide`). -/
theorem toPacked_toBitsliced (q : Nat → BitVec 64) :
    toPackedLimb (toBitsliced q) 0 = q 0 ∧ toPackedLimb (toBitsliced q) 1 = q 1 ∧
    toPackedLimb (toBitsliced q) 2 = q 2 ∧ toPackedLimb (toBitsliced q) 3 = q 3 := by
  simp only [toPackedLimb, toBitsliced, transpose, limbSwap, deltaSwap, spread]
  generalize q 0 = q0
  generalize q 1 = q1
  generalize q 2 = q2
  generalize q 3 = q3
  bv_decide

end Mayo
