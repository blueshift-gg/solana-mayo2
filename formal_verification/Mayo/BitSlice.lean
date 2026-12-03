/-
  Mayo.BitSlice — the bit-sliced m-vec layout of `src/gf16.rs`.

  An m-vec of `m` GF(16) coefficients lives in `L = m/16` u64 limbs:

  * limbs 0..3 are four 64-bit **planes** for coefficients 0..63 —
    bit `i` of limb `b` is bit `b` of coefficient `i`;
  * limbs 4..L are **lane limbs**: lane limb `q` holds coefficients
    `64 + 16(q-4) + i` — bit `16·b + i` is bit `b` of that coefficient
    (lane `b` = bits `16b .. 16b+15`). MAYO-1 (m = 80, L = 5) has one full
    lane limb; MAYO-3 (m = 108, L = 7) has three, the last using lane bits
    0..11 (bits 12..15 of each lane are zero padding).

  What is proved here:

  (a) Per-nibble formulas (`mul_two_ofBits`, `mul_nine_ofBits`): for every
      `b = b₀ + b₁x + b₂x² + b₃x³`,
          `2·b` has bits `(b₃, b₀⊕b₃, b₁, b₂)`,
          `9·b` has bits `(b₀⊕b₁, b₂, b₃, b₀)`   (`9 = x³+1 = x⁻¹`).
      Lifted to the planes (`coeff_mulX`, `coeff_mulXInv` for the
      `plane_mul_x` / `plane_mul_x_inv` that `multiply_bins` uses;
      `coeff_xorMulX`, `coeff_xorMulXInv` for `xor_mul_x` /
      `xor_mul_x_inv`): at *every* coefficient position `i` they compute
      `2·src[i]` / `9·src[i]` (resp. `acc[i] + 2·src[i]`, `acc[i] + 9·src[i]`).
      The argument is per-bit (bit `i` of a plane only ever meets bit `i`
      of other planes), which is exactly "lane-wise independence".

  (b) The `L = 5` lane limb (`laneMulX_lanes`, `laneMulXInv_lanes`, by
      `bv_decide`): Rust's `(h << 16) ^ t ^ (t << 16)` with `t = h >> 48`,
      and `(h >> 16) ^ (h << 48) ^ (h & 0xFFFF)` (`lane_mul_x`,
      `lane_mul_x_inv`, and the lane limb of `xor_mul_x{,_inv}::<5>`), permute/XOR the four
      16-bit lanes exactly as the plane formulas do. Hence
      (`laneCoeff_xorMulX`, `laneCoeff_xorMulXInv`) the same coefficient
      statement for coefficients 64..79, and (`coeff5_xorMulX`,
      `coeff5_xorMulXInv`) for the full 80-coefficient MAYO-1 m-vec.

  (b') MAYO-3 (`L = 7`): lane limbs 4..6 each get the same lane ops
      (`MVec7.coeff_mulX`, `MVec7.coeff_mulXInv`, `MVec7.coeff_xor`, all
      108 coefficients). The lane ops keep the within-lane bit index, so
      zero padding stays zero (`laneMulX_pad`, `laneMulXInv_pad`,
      `xor_pad` for any per-lane mask; `MVec7.padZero_*` for lane bits
      12..15 of limb 6, mask `laneMask12 = LANE_BIT0 · 0xFFF`).

  (c) `compress::<B>` (the 4-stage SWAR gather used by `to_bitsliced`)
      sends bit `B` of nibble `i` to bit `i`, `i < 16`, and clears bits
      16..63 (`compress_getLsbD`, `compress_high`, B = 0..3), and
      `spread` undoes it (`spread_compress`, `compress_spread`).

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
-- (b) The L = 5 lane limb
-- ============================================================================

/-- Lane `b` (bits `16b .. 16b+15`) of the lane limb. -/
def lane (h : BitVec 64) (b : Nat) : BitVec 16 := h.extractLsb' (16 * b) 16

/-- Rust `lane_mul_x` (= the `xor_mul_x::<5>` limb-4 term): `t = h >> 48; (h << 16) ^ t ^ (t << 16)`. -/
def laneMulX (h : BitVec 64) : BitVec 64 :=
  let t := h >>> 48
  (h <<< 16) ^^^ t ^^^ (t <<< 16)

/-- Rust `lane_mul_x_inv` (= the `xor_mul_x_inv::<5>` limb-4 term): `(h >> 16) ^ (h << 48) ^ (h & 0xFFFF)`. -/
def laneMulXInv (h : BitVec 64) : BitVec 64 :=
  (h >>> 16) ^^^ (h <<< 48) ^^^ (h &&& 0xFFFF)

/-- Lane-wise, `laneMulX` is the `x·` plane formula `(b₃, b₀⊕b₃, b₁, b₂)`. -/
theorem laneMulX_lanes (h : BitVec 64) :
    lane (laneMulX h) 0 = lane h 3 ∧
    lane (laneMulX h) 1 = lane h 0 ^^^ lane h 3 ∧
    lane (laneMulX h) 2 = lane h 1 ∧
    lane (laneMulX h) 3 = lane h 2 := by
  simp only [lane, laneMulX]
  bv_decide

/-- Lane-wise, `laneMulXInv` is the `x⁻¹·` plane formula `(b₀⊕b₁, b₂, b₃, b₀)`. -/
theorem laneMulXInv_lanes (h : BitVec 64) :
    lane (laneMulXInv h) 0 = lane h 0 ^^^ lane h 1 ∧
    lane (laneMulXInv h) 1 = lane h 2 ∧
    lane (laneMulXInv h) 2 = lane h 3 ∧
    lane (laneMulXInv h) 3 = lane h 0 := by
  simp only [lane, laneMulXInv]
  bv_decide

/-- Coefficient `64 + i` (`i < 16`) read from the lane limb. -/
def laneCoeff (h : BitVec 64) (i : Nat) : GF16 :=
  ofBits (h.getLsbD (16 * 0 + i)) (h.getLsbD (16 * 1 + i))
    (h.getLsbD (16 * 2 + i)) (h.getLsbD (16 * 3 + i))

/-- Bit `i` of lane `b`. -/
theorem lane_getLsbD (h : BitVec 64) (b i : Nat) (hi : i < 16) :
    (lane h b).getLsbD i = h.getLsbD (16 * b + i) := by
  simp [lane, BitVec.getLsbD_extractLsb', hi]

private theorem bit_eq {x y : BitVec 16} (h : x = y) (i : Nat) : x.getLsbD i = y.getLsbD i := by
  rw [h]

theorem laneCoeff_xor (a c : BitVec 64) (i : Nat) :
    laneCoeff (a ^^^ c) i = laneCoeff a i + laneCoeff c i := by
  simp only [laneCoeff, BitVec.getLsbD_xor, ofBits_add]

theorem laneCoeff_laneMulX (h : BitVec 64) (i : Nat) (hi : i < 16) :
    laneCoeff (laneMulX h) i = 2 * laneCoeff h i := by
  obtain ⟨e0, e1, e2, e3⟩ := laneMulX_lanes h
  have b0 := bit_eq e0 i
  have b1 := bit_eq e1 i
  have b2 := bit_eq e2 i
  have b3 := bit_eq e3 i
  simp only [BitVec.getLsbD_xor, lane_getLsbD _ _ _ hi] at b0 b1 b2 b3
  simp only [laneCoeff, b0, b1, b2, b3, mul_two_ofBits]

theorem laneCoeff_laneMulXInv (h : BitVec 64) (i : Nat) (hi : i < 16) :
    laneCoeff (laneMulXInv h) i = 9 * laneCoeff h i := by
  obtain ⟨e0, e1, e2, e3⟩ := laneMulXInv_lanes h
  have b0 := bit_eq e0 i
  have b1 := bit_eq e1 i
  have b2 := bit_eq e2 i
  have b3 := bit_eq e3 i
  simp only [BitVec.getLsbD_xor, lane_getLsbD _ _ _ hi] at b0 b1 b2 b3
  simp only [laneCoeff, b0, b1, b2, b3, mul_nine_ofBits]

/-- A MAYO-1 (`L = 5`, m = 80) bit-sliced m-vec: planes plus lane limb. -/
structure MVec5 where
  planes : Planes
  h : BitVec 64

namespace MVec5

/-- Coefficient `i < 80`. -/
def coeff (v : MVec5) (i : Nat) : GF16 :=
  if i < 64 then v.planes.coeff i else laneCoeff v.h (i - 64)

def xor (a b : MVec5) : MVec5 := ⟨a.planes.xor b.planes, a.h ^^^ b.h⟩

/-- Full `xor_mul_x::<5>`. -/
def xorMulX (acc src : MVec5) : MVec5 := ⟨acc.planes.xorMulX src.planes, acc.h ^^^ laneMulX src.h⟩

/-- Full `xor_mul_x_inv::<5>`. -/
def xorMulXInv (acc src : MVec5) : MVec5 :=
  ⟨acc.planes.xorMulXInv src.planes, acc.h ^^^ laneMulXInv src.h⟩

theorem coeff_xor (a b : MVec5) (i : Nat) : (xor a b).coeff i = a.coeff i + b.coeff i := by
  unfold coeff xor
  split
  · exact Planes.coeff_xor _ _ _
  · exact laneCoeff_xor _ _ _

theorem coeff_xorMulX (acc src : MVec5) (i : Nat) (hi : i < 80) :
    (xorMulX acc src).coeff i = acc.coeff i + 2 * src.coeff i := by
  unfold coeff xorMulX
  split
  · exact Planes.coeff_xorMulX _ _ _
  · rw [laneCoeff_xor, laneCoeff_laneMulX _ _ (by omega)]

theorem coeff_xorMulXInv (acc src : MVec5) (i : Nat) (hi : i < 80) :
    (xorMulXInv acc src).coeff i = acc.coeff i + 9 * src.coeff i := by
  unfold coeff xorMulXInv
  split
  · exact Planes.coeff_xorMulXInv _ _ _
  · rw [laneCoeff_xor, laneCoeff_laneMulXInv _ _ (by omega)]

end MVec5

-- ----------------------------------------------------------------------------
-- (b') Several lane limbs (MAYO-3, L = 7) and zero padding
-- ----------------------------------------------------------------------------

/-- A 16-bit lane mask replicated into all four lanes. -/
def rep16 (k : BitVec 16) : BitVec 64 :=
  k.zeroExtend 64 ||| (k.zeroExtend 64 <<< 16) ||| (k.zeroExtend 64 <<< 32) |||
    (k.zeroExtend 64 <<< 48)

/-- The lane ops keep the within-lane bit index: if `h` is zero outside the
    lane bits selected by `k` (in every lane), so are `laneMulX h` and
    `laneMulXInv h`. In particular zero padding bits stay zero. -/
theorem laneMulX_pad (k : BitVec 16) (h : BitVec 64) (hp : h &&& ~~~rep16 k = 0) :
    laneMulX h &&& ~~~rep16 k = 0 := by
  simp only [laneMulX, rep16] at *
  bv_decide

theorem laneMulXInv_pad (k : BitVec 16) (h : BitVec 64) (hp : h &&& ~~~rep16 k = 0) :
    laneMulXInv h &&& ~~~rep16 k = 0 := by
  simp only [laneMulXInv, rep16] at *
  bv_decide

theorem xor_pad (k : BitVec 16) (a b : BitVec 64) (ha : a &&& ~~~rep16 k = 0)
    (hb : b &&& ~~~rep16 k = 0) : (a ^^^ b) &&& ~~~rep16 k = 0 := by
  simp only [rep16] at *
  bv_decide

/-- MAYO-3's last lane limb uses lane bits 0..11: the mask Rust writes as
    `LANE_BIT0 * ((1 << 12) - 1)`. -/
def laneMask12 : BitVec 64 := 0x0001000100010001 * ((1 <<< 12) - 1)

theorem laneMask12_eq : laneMask12 = rep16 0x0FFF ∧ laneMask12 = 0x0FFF0FFF0FFF0FFF := by
  simp only [laneMask12, rep16]; bv_decide

/-- A MAYO-3 (`L = 7`, m = 108) bit-sliced m-vec: planes (coefficients
    0..63) and lane limbs `h4` (64..79), `h5` (80..95), `h6` (96..107, lane
    bits 0..11; lane bits 12..15 are padding). -/
structure MVec7 where
  planes : Planes
  h4 : BitVec 64
  h5 : BitVec 64
  h6 : BitVec 64

namespace MVec7

/-- Coefficient `i < 108`. -/
def coeff (v : MVec7) (i : Nat) : GF16 :=
  if i < 64 then v.planes.coeff i
  else if i < 80 then laneCoeff v.h4 (i - 64)
  else if i < 96 then laneCoeff v.h5 (i - 80)
  else laneCoeff v.h6 (i - 96)

/-- Padding (lane bits 12..15 of the last lane limb) is zero. -/
def padZero (v : MVec7) : Prop := v.h6 &&& ~~~laneMask12 = 0

def xor (a b : MVec7) : MVec7 := ⟨a.planes.xor b.planes, a.h4 ^^^ b.h4, a.h5 ^^^ b.h5, a.h6 ^^^ b.h6⟩

/-- `gf16::mul_x::<7>`: `plane_mul_x`, then `lane_mul_x` on limbs 4..7. -/
def mulX (v : MVec7) : MVec7 := ⟨v.planes.mulX, laneMulX v.h4, laneMulX v.h5, laneMulX v.h6⟩

/-- `gf16::mul_x_inv::<7>`. -/
def mulXInv (v : MVec7) : MVec7 :=
  ⟨v.planes.mulXInv, laneMulXInv v.h4, laneMulXInv v.h5, laneMulXInv v.h6⟩

theorem coeff_xor (a b : MVec7) (i : Nat) : (xor a b).coeff i = a.coeff i + b.coeff i := by
  unfold coeff xor
  split
  · exact Planes.coeff_xor _ _ _
  split
  · exact laneCoeff_xor _ _ _
  split
  · exact laneCoeff_xor _ _ _
  · exact laneCoeff_xor _ _ _

theorem coeff_mulX (v : MVec7) (i : Nat) (hi : i < 108) : (mulX v).coeff i = 2 * v.coeff i := by
  unfold coeff mulX
  split
  · exact Planes.coeff_mulX _ _
  split
  · exact laneCoeff_laneMulX _ _ (by omega)
  split
  · exact laneCoeff_laneMulX _ _ (by omega)
  · exact laneCoeff_laneMulX _ _ (by omega)

theorem coeff_mulXInv (v : MVec7) (i : Nat) (hi : i < 108) :
    (mulXInv v).coeff i = 9 * v.coeff i := by
  unfold coeff mulXInv
  split
  · exact Planes.coeff_mulXInv _ _
  split
  · exact laneCoeff_laneMulXInv _ _ (by omega)
  split
  · exact laneCoeff_laneMulXInv _ _ (by omega)
  · exact laneCoeff_laneMulXInv _ _ (by omega)

theorem padZero_xor (a b : MVec7) (ha : a.padZero) (hb : b.padZero) : (xor a b).padZero := by
  unfold padZero at *; rw [laneMask12_eq.1] at *; exact xor_pad _ _ _ ha hb

theorem padZero_mulX (v : MVec7) (h : v.padZero) : (mulX v).padZero := by
  unfold padZero at *; rw [laneMask12_eq.1] at *; exact laneMulX_pad _ _ h

theorem padZero_mulXInv (v : MVec7) (h : v.padZero) : (mulXInv v).padZero := by
  unfold padZero at *; rw [laneMask12_eq.1] at *; exact laneMulXInv_pad _ _ h

end MVec7

-- ============================================================================
-- (c) compress / spread (packed nibbles ↔ bit-sliced)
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

/-- `to_bitsliced`, `L = 5`, limb 4: lane `b` is `compress::<b>` of packed limb 4. -/
def toLane (p : BitVec 64) : BitVec 64 :=
  compress 0 p ||| (compress 1 p <<< 16) ||| (compress 2 p <<< 32) ||| (compress 3 p <<< 48)

theorem toLane_lanes (p : BitVec 64) :
    lane (toLane p) 0 = (compress 0 p).truncate 16 ∧
    lane (toLane p) 1 = (compress 1 p).truncate 16 ∧
    lane (toLane p) 2 = (compress 2 p).truncate 16 ∧
    lane (toLane p) 3 = (compress 3 p).truncate 16 := by
  simp only [lane, toLane, compress]
  bv_decide

end Mayo
