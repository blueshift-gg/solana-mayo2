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
-- (b) compress / spread (packed nibbles ↔ bit-sliced)
-- ============================================================================

/-- `compress::<B>`, verbatim. -/
def compress (B : Nat) (p : BitVec 64) : BitVec 64 :=
  let x := (p >>> B) &&& 0x1111111111111111
  let x := (x ||| (x >>> 3)) &&& 0x0303030303030303
  let x := (x ||| (x >>> 6)) &&& 0x000F000F000F000F
  let x := (x ||| (x >>> 12)) &&& 0x000000FF000000FF
  (x ||| (x >>> 24)) &&& 0xFFFF

/-- `spread`, verbatim. -/
def spread (x : BitVec 64) : BitVec 64 :=
  let x := x &&& 0xFFFF
  let x := (x ||| (x <<< 24)) &&& 0x000000FF000000FF
  let x := (x ||| (x <<< 12)) &&& 0x000F000F000F000F
  let x := (x ||| (x <<< 6)) &&& 0x0303030303030303
  (x ||| (x <<< 3)) &&& 0x1111111111111111

/-- Bit-vector form of the gather, with the bit index `i` symbolic
    (bit-blasted through a barrel shifter). -/
theorem compress_bit_bv (B : Nat) (hB : B < 4) (p i : BitVec 64) (hi : i < 16) :
    (compress B p >>> i) &&& 1 = (p >>> (4 * i + BitVec.ofNat 64 B)) &&& 1 := by
  simp only [compress]
  match B, hB with
  | 0, _ => bv_decide
  | 1, _ => bv_decide
  | 2, _ => bv_decide
  | 3, _ => bv_decide

/-- `compress::<B>` moves bit `B` of nibble `i` to bit `i`. -/
theorem compress_getLsbD (B : Nat) (hB : B < 4) (p : BitVec 64) (i : Nat) (hi : i < 16) :
    (compress B p).getLsbD i = p.getLsbD (4 * i + B) := by
  have t16 : (16 : BitVec 64).toNat = 16 := rfl
  have t4 : (4 : BitVec 64).toNat = 4 := rfl
  have t1 : (1 : BitVec 64).getLsbD 0 = true := rfl
  have h := compress_bit_bv B hB p (BitVec.ofNat 64 i) (by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, t16, Nat.mod_eq_of_lt (by omega)]; exact hi)
  have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, t4, t1, Bool.and_true,
    Nat.add_zero] at h0
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := B) (by omega),
    Nat.mod_eq_of_lt (a := 4 * i) (by omega),
    Nat.mod_eq_of_lt (a := 4 * i + B) (by omega)] at h0
  exact h0

/-- `compress::<B>` leaves bits 16..63 clear. -/
theorem compress_high (B : Nat) (hB : B < 4) (p : BitVec 64) : compress B p >>> 16 = 0 := by
  simp only [compress]
  match B, hB with
  | 0, _ => bv_decide
  | 1, _ => bv_decide
  | 2, _ => bv_decide
  | 3, _ => bv_decide

/-- `spread ∘ compress::<B>` keeps exactly bit `B` of every nibble (moved to bit 0). -/
theorem spread_compress (B : Nat) (hB : B < 4) (p : BitVec 64) :
    spread (compress B p) = (p >>> B) &&& 0x1111111111111111 := by
  simp only [compress, spread]
  match B, hB with
  | 0, _ => bv_decide
  | 1, _ => bv_decide
  | 2, _ => bv_decide
  | 3, _ => bv_decide

/-- `compress::<0> ∘ spread` is the identity on 16-bit values. -/
theorem compress_spread (x : BitVec 64) : compress 0 (spread x) = x &&& 0xFFFF := by
  simp only [compress, spread]
  bv_decide

end Mayo
