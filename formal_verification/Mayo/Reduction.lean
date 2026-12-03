/-
  Mayo.Reduction — `src/gf16.rs::mul_z_mod_f`: multiply a bit-sliced
  m-vec by `z` modulo `f(z) = z^m + Σ_{jj<4} F_TAIL[jj]·z^jj`.

  The spec (`host-tests/src/reference.rs`, `compute_rhs` in `mayo.c`):
      top = y[m-1];  y ← (0, y[0], …, y[m-2]);  y[jj] += top · F_TAIL[jj].
  (`z^m ≡ Σ F_TAIL[jj]·z^jj` in characteristic 2.)

  What is proved:

  * Top extraction (`top4_eq`, `top5_eq`, by `bv_decide`): Rust's
    `(v0>>63) | ((v1>>62)&2) | ((v2>>61)&4) | ((v3>>60)&8)` (`L = 4`) and
    `((h>>15)&1) | ((h>>30)&2) | ((h>>45)&4) | ((h>>60)&8)` (`L = 5`, lane
    bits 15/31/47/63) are coefficient `m − 1` and fit in a nibble.
  * The `L = 5` carry layout (`carry_lanes`, by `bv_decide`):
    `((h << 1) & !0x0001_0001_0001_0001) | carry`, with plane `b`'s bit 63
    placed at lane bit `16b`, shifts every lane up one bit and feeds it the
    old coefficient 63 — "multiply by z" on coefficients 63..79.
  * Reduction taps (`coeff_tap`): XORing bit `b` of
    `q = mul(top, F_TAIL[jj])` into bit `jj` of plane `b` adds `q` to
    coefficient `jj` and nothing elsewhere; `rustMul_lt_16` (GF16.lean)
    makes `mul(..) as u64` exactly that nibble.
  * Generic `mul_z_mod_f<L>(v, m, f_tail)` for `L ≥ 5`
    (`mulZ5_is_generic`): the `L = 5` model is the generic loop at
    `p = (m − 65) % 16 = 15`. For MAYO-3 (`m = 108`, `L = 7`, `p = 11`):
    `top7_eq`, the limb-to-limb carry `(v[q-1] >> 15) & LANE_BIT0`
    (`shiftFrom_lanes`, by `bv_decide`; `laneCoeff_shiftFrom`), the final
    mask `LANE_BIT0·0xFFF` (`laneCoeff_mask12`), the full spec
    (`mulZ7_coeff`, `mulZ_mayo3`) and zero output padding (`mulZ7_padZero`).
  * The whole function, both layouts (`mulZ4_coeff`, `mulZ5_coeff`): every
    output coefficient matches the spec, for any tail — in particular
    `mayo2FTail` (`L = 4`) and `mayo1FTail` (`L = 5`) (`mulZ_mayo1`,
    `mulZ_mayo2`). `ftail_taps` lists the tap products per tail.
-/

import Std.Tactic.BVDecide
import Mayo.GF16
import Mayo.BitSlice
import Mayo.Params

namespace Mayo

open GF16

/-- `ofBits` as a concatenation of the four bits (`b₃` most significant). -/
theorem ofBits_eq_append : ∀ b0 b1 b2 b3 : Bool,
    ofBits b0 b1 b2 b3 =
      ⟨BitVec.ofBool b3 ++ BitVec.ofBool b2 ++ BitVec.ofBool b1 ++ BitVec.ofBool b0⟩ := by
  decide

-- ============================================================================
-- Top coefficient
-- ============================================================================

/-- Rust, `L = 4`: `(v[0]>>63) | ((v[1]>>62)&2) | ((v[2]>>61)&4) | ((v[3]>>60)&8)`. -/
def top4 (v : Planes) : BitVec 64 :=
  (v.p0 >>> 63) ||| ((v.p1 >>> 62) &&& 2) ||| ((v.p2 >>> 61) &&& 4) ||| ((v.p3 >>> 60) &&& 8)

/-- Rust, `L = 5`: `((h>>15)&1) | ((h>>30)&2) | ((h>>45)&4) | ((h>>60)&8)`. -/
def top5 (h : BitVec 64) : BitVec 64 :=
  ((h >>> 15) &&& 1) ||| ((h >>> 30) &&& 2) ||| ((h >>> 45) &&& 4) ||| ((h >>> 60) &&& 8)

theorem top4_lt (v : Planes) : top4 v < 16 := by
  simp only [top4]; bv_decide

theorem top5_lt (h : BitVec 64) : top5 h < 16 := by
  simp only [top5]; bv_decide

/-- `top` (`as u8`, then used as a nibble) is coefficient 63. -/
theorem top4_eq (v : Planes) : (⟨(top4 v).truncate 4⟩ : GF16) = v.coeff 63 := by
  rw [Planes.coeff, ofBits_eq_append]
  congr 1
  simp only [top4]
  bv_decide

/-- `top` is coefficient 79 = lane bits 15 / 31 / 47 / 63. -/
theorem top5_eq (h : BitVec 64) : (⟨(top5 h).truncate 4⟩ : GF16) = laneCoeff h 15 := by
  rw [laneCoeff, ofBits_eq_append]
  congr 1
  simp only [top5]
  bv_decide

-- ============================================================================
-- The shift by z
-- ============================================================================

/-- `v[b] <<= 1` on the four planes. -/
def shl1 (v : Planes) : Planes := ⟨v.p0 <<< 1, v.p1 <<< 1, v.p2 <<< 1, v.p3 <<< 1⟩

theorem coeff_shl1 (v : Planes) (i : Nat) (hi : i < 64) :
    (shl1 v).coeff i = if i = 0 then 0 else v.coeff (i - 1) := by
  simp only [Planes.coeff, shl1, BitVec.getLsbD_shiftLeft]
  by_cases h : i = 0
  · subst h; simp; rfl
  · have h1 : ¬ i < 1 := by omega
    simp [hi, h1, h]

/-- Rust `carry`: plane `b`'s bit 63 at lane bit `16b`. -/
def carry (v : Planes) : BitVec 64 :=
  (v.p0 >>> 63) ||| ((v.p1 >>> 63) <<< 16) ||| ((v.p2 >>> 63) <<< 32) ||| ((v.p3 >>> 63) <<< 48)

/-- Rust: `v[4] = ((h << 1) & !0x0001_0001_0001_0001) | carry`. -/
def laneShift (v : Planes) (h : BitVec 64) : BitVec 64 :=
  ((h <<< 1) &&& ~~~0x0001000100010001) ||| carry v

/-- **L = 5 carry layout**: each lane shifts up one bit (its bit 15, the
    old top coefficient, falls off) and receives plane `b`'s bit 63
    (coefficient 63) at lane bit 0 (coefficient 64). -/
theorem carry_lanes (v : Planes) (h : BitVec 64) :
    lane (laneShift v h) 0 = (lane h 0 <<< 1) ||| (v.p0.extractLsb' 63 1).zeroExtend 16 ∧
    lane (laneShift v h) 1 = (lane h 1 <<< 1) ||| (v.p1.extractLsb' 63 1).zeroExtend 16 ∧
    lane (laneShift v h) 2 = (lane h 2 <<< 1) ||| (v.p2.extractLsb' 63 1).zeroExtend 16 ∧
    lane (laneShift v h) 3 = (lane h 3 <<< 1) ||| (v.p3.extractLsb' 63 1).zeroExtend 16 := by
  simp only [lane, laneShift, carry]
  bv_decide

private theorem shiftedLane_bit (x : BitVec 16) (p : BitVec 64) (j : Nat) (hj : j < 16) :
    ((x <<< 1) ||| (p.extractLsb' 63 1).zeroExtend 16).getLsbD j =
      if j = 0 then p.getLsbD 63 else x.getLsbD (j - 1) := by
  by_cases h : j = 0
  · subst h; simp
  · have h1 : ¬ j < 1 := by omega
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hj, h1, h]

private theorem laneShift_bit (v : Planes) (h : BitVec 64) (j : Nat) (hj : j < 16) :
    (laneShift v h).getLsbD (16 * 0 + j) = (if j = 0 then v.p0.getLsbD 63 else h.getLsbD (16 * 0 + (j - 1))) ∧
    (laneShift v h).getLsbD (16 * 1 + j) = (if j = 0 then v.p1.getLsbD 63 else h.getLsbD (16 * 1 + (j - 1))) ∧
    (laneShift v h).getLsbD (16 * 2 + j) = (if j = 0 then v.p2.getLsbD 63 else h.getLsbD (16 * 2 + (j - 1))) ∧
    (laneShift v h).getLsbD (16 * 3 + j) = (if j = 0 then v.p3.getLsbD 63 else h.getLsbD (16 * 3 + (j - 1))) := by
  obtain ⟨e0, e1, e2, e3⟩ := carry_lanes v h
  have hj1 : j - 1 < 16 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · first
    | (have := congrArg (fun x : BitVec 16 => x.getLsbD j) e0
       simp only [lane_getLsbD _ _ _ hj, shiftedLane_bit _ _ _ hj] at this
       rw [this]; split <;> simp [lane_getLsbD _ _ _ hj1])
    | (have := congrArg (fun x : BitVec 16 => x.getLsbD j) e1
       simp only [lane_getLsbD _ _ _ hj, shiftedLane_bit _ _ _ hj] at this
       rw [this]; split <;> simp [lane_getLsbD _ _ _ hj1])
    | (have := congrArg (fun x : BitVec 16 => x.getLsbD j) e2
       simp only [lane_getLsbD _ _ _ hj, shiftedLane_bit _ _ _ hj] at this
       rw [this]; split <;> simp [lane_getLsbD _ _ _ hj1])
    | (have := congrArg (fun x : BitVec 16 => x.getLsbD j) e3
       simp only [lane_getLsbD _ _ _ hj, shiftedLane_bit _ _ _ hj] at this
       rw [this]; split <;> simp [lane_getLsbD _ _ _ hj1])

/-- Coefficient-level: the new lane limb holds old coefficients 63..78. -/
theorem laneCoeff_laneShift (v : Planes) (h : BitVec 64) (j : Nat) (hj : j < 16) :
    laneCoeff (laneShift v h) j = if j = 0 then v.coeff 63 else laneCoeff h (j - 1) := by
  obtain ⟨b0, b1, b2, b3⟩ := laneShift_bit v h j hj
  simp only [laneCoeff, b0, b1, b2, b3, Planes.coeff]
  split <;> rfl

-- ============================================================================
-- Reduction taps
-- ============================================================================

/-- One plane of a tap: Rust `((q >> b) & 1) << jj` with `q = mul(..) as u64`. -/
def tapBit (q : GF16) (b jj : Nat) : BitVec 64 := ((q.val.zeroExtend 64 >>> b) &&& 1) <<< jj

/-- Tap `jj`: `v[b] ^= ((q >> b) & 1) << jj` for `b = 0..3`. -/
def tap (q : GF16) (jj : Nat) : Planes := ⟨tapBit q 0 jj, tapBit q 1 jj, tapBit q 2 jj, tapBit q 3 jj⟩

theorem tapBit_getLsbD (q : GF16) (b jj i : Nat) (hb : b < 4) (hjj : jj < 4) (hi : i < 64) :
    (tapBit q b jj).getLsbD i = (decide (i = jj) && q.val.getLsbD b) := by
  simp only [tapBit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_one]
  by_cases h : i = jj
  · subst h
    simp [hi, hb, Nat.lt_irrefl]
    intro _; omega
  · by_cases h' : i < jj
    · simp [h, h']
    · have : i - jj ≠ 0 := by omega
      simp [h, h', this]

/-- A tap adds `q` to coefficient `jj` and nothing else. -/
theorem coeff_tap (q : GF16) (jj i : Nat) (hjj : jj < 4) (hi : i < 64) :
    (tap q jj).coeff i = if i = jj then q else 0 := by
  simp only [Planes.coeff, tap]
  rw [tapBit_getLsbD q 0 jj i (by decide) hjj hi, tapBit_getLsbD q 1 jj i (by decide) hjj hi,
    tapBit_getLsbD q 2 jj i (by decide) hjj hi, tapBit_getLsbD q 3 jj i (by decide) hjj hi]
  by_cases h : i = jj
  · simp only [h, decide_true, Bool.true_and, if_true]
    exact ofBits_bit q
  · simp only [h, decide_false, Bool.false_and, if_false]
    rfl

-- ============================================================================
-- The whole function
-- ============================================================================

/-- The taps loop: `for jj in 0..4 { q = mul(top, f_tail[jj]); … }`. -/
def taps (top : GF16) (f : Fin 4 → GF16) (w : Planes) : Planes :=
  (((w.xor (tap (top * f 0) 0)).xor (tap (top * f 1) 1)).xor (tap (top * f 2) 2)).xor
    (tap (top * f 3) 3)

/-- `mul_z_mod_f::<4>` (MAYO-2 layout). -/
def mulZ4 (f : Fin 4 → GF16) (v : Planes) : Planes :=
  taps ⟨(top4 v).truncate 4⟩ f (shl1 v)

/-- `mul_z_mod_f::<5>` (MAYO-1 layout). -/
def mulZ5 (f : Fin 4 → GF16) (v : MVec5) : MVec5 :=
  ⟨taps ⟨(top5 v.h).truncate 4⟩ f (shl1 v.planes), laneShift v.planes v.h⟩

/-- `Σ_jj [i = jj] · top · f[jj]`: the tap contribution at coefficient `i`. -/
def tapTerm (top : GF16) (f : Fin 4 → GF16) (i : Nat) : GF16 :=
  if h : i < 4 then top * f ⟨i, h⟩ else 0

theorem coeff_taps (top : GF16) (f : Fin 4 → GF16) (w : Planes) (i : Nat) (hi : i < 64) :
    (taps top f w).coeff i = w.coeff i + tapTerm top f i := by
  simp only [taps, Planes.coeff_xor, coeff_tap _ 0 i (by decide) hi, coeff_tap _ 1 i (by decide) hi,
    coeff_tap _ 2 i (by decide) hi, coeff_tap _ 3 i (by decide) hi, tapTerm]
  match i, hi with
  | 0, _ => simp [GF16.add_zero]
  | 1, _ => simp [GF16.add_zero]
  | 2, _ => simp [GF16.add_zero]
  | 3, _ => simp [GF16.add_zero]
  | n + 4, _ =>
    have h4 : ¬ n + 4 < 4 := by omega
    simp [h4, GF16.add_zero]

/-- **`mul_z_mod_f::<4>` is correct**: coefficient `i < 64` of the result is
    `y[i-1]` (0 for `i = 0`) plus `y[63] · F_TAIL[i]` for `i < 4`. -/
theorem mulZ4_coeff (f : Fin 4 → GF16) (v : Planes) (i : Nat) (hi : i < 64) :
    (mulZ4 f v).coeff i =
      (if i = 0 then 0 else v.coeff (i - 1)) + tapTerm (v.coeff 63) f i := by
  rw [mulZ4, coeff_taps _ _ _ _ hi, coeff_shl1 _ _ hi, top4_eq]

/-- **`mul_z_mod_f::<5>` is correct**: coefficient `i < 80` of the result is
    `y[i-1]` (0 for `i = 0`) plus `y[79] · F_TAIL[i]` for `i < 4`. -/
theorem mulZ5_coeff (f : Fin 4 → GF16) (v : MVec5) (i : Nat) (hi : i < 80) :
    (mulZ5 f v).coeff i =
      (if i = 0 then 0 else v.coeff (i - 1)) + tapTerm (v.coeff 79) f i := by
  have t : v.coeff 79 = laneCoeff v.h 15 := by simp [MVec5.coeff]
  rw [t, ← top5_eq]
  unfold mulZ5
  by_cases h : i < 64
  · simp only [MVec5.coeff, h, if_true]
    rw [coeff_taps _ _ _ _ h, coeff_shl1 _ _ h]
    by_cases h0 : i = 0
    · simp [h0]
    · have : i - 1 < 64 := by omega
      simp [h0, this]
  · have h4 : ¬ i < 4 := by omega
    have h0 : i ≠ 0 := by omega
    simp only [MVec5.coeff, h, if_false, h0, tapTerm, h4, dite_false, GF16.add_zero]
    rw [laneCoeff_laneShift _ _ _ (by omega)]
    by_cases h64 : i = 64
    · subst h64; simp
    · have h1 : ¬ i - 1 < 64 := by omega
      have h2 : i - 64 ≠ 0 := by omega
      have h3 : i - 64 - 1 = i - 1 - 64 := by omega
      simp [h1, h2, h3]

-- ============================================================================
-- The two concrete tails
-- ============================================================================

/-- A tail list as the function `Fin 4 → GF16` used above. -/
def tailFn (t : List Nat) : Fin 4 → GF16 := fun i => (⟨BitVec.ofNat 4 (t.getD i.val 0)⟩ : GF16)

/-- The per-tail tap products, for every possible `top`: MAYO-1
    `{2, 0, 4, 2}` → `(x·top, 0, x²·top, x·top)`, MAYO-2 `{8, 0, 2, 8}` →
    `(x³·top, 0, x·top, x³·top)`; tap 1 is always zero. -/
theorem ftail_taps : ∀ top : GF16,
    (top * tailFn Params.mayo1FTail 0 = 2 * top ∧ top * tailFn Params.mayo1FTail 1 = 0 ∧
     top * tailFn Params.mayo1FTail 2 = 4 * top ∧ top * tailFn Params.mayo1FTail 3 = 2 * top) ∧
    (top * tailFn Params.mayo2FTail 0 = 8 * top ∧ top * tailFn Params.mayo2FTail 1 = 0 ∧
     top * tailFn Params.mayo2FTail 2 = 2 * top ∧ top * tailFn Params.mayo2FTail 3 = 8 * top) := by
  decide

/-- MAYO-1 instance (`L = 5`, `F_TAIL = [2, 0, 4, 2]`). -/
theorem mulZ_mayo1 (v : MVec5) (i : Nat) (hi : i < 80) :
    (mulZ5 (tailFn Params.mayo1FTail) v).coeff i =
      (if i = 0 then 0 else v.coeff (i - 1)) + tapTerm (v.coeff 79) (tailFn Params.mayo1FTail) i :=
  mulZ5_coeff _ v i hi

/-- MAYO-2 instance (`L = 4`, `F_TAIL = [8, 0, 2, 8]`). -/
theorem mulZ_mayo2 (v : Planes) (i : Nat) (hi : i < 64) :
    (mulZ4 (tailFn Params.mayo2FTail) v).coeff i =
      (if i = 0 then 0 else v.coeff (i - 1)) + tapTerm (v.coeff 63) (tailFn Params.mayo2FTail) i :=
  mulZ4_coeff _ v i hi

-- ============================================================================
-- The generic lane-limb loop (Rust `mul_z_mod_f<L>(v, m, f_tail)`, L ≥ 5)
-- ============================================================================

/-- `LANE_BIT0`: bit 0 of every lane. -/
def laneBit0 : BitVec 64 := 0x0001000100010001

/-- Generic top: lane bit `p = (m − 65) % 16` of the last lane limb,
    `((h>>p)&1) | ((h>>(p+15))&2) | ((h>>(p+30))&4) | ((h>>(p+45))&8)`. -/
def topP (p : Nat) (h : BitVec 64) : BitVec 64 :=
  ((h >>> p) &&& 1) ||| ((h >>> (p + 15)) &&& 2) ||| ((h >>> (p + 30)) &&& 4) |||
    ((h >>> (p + 45)) &&& 8)

/-- One step of the top-down lane loop: `v[q] = ((v[q] << 1) & !LANE_BIT0) | below`. -/
def shiftFrom (below h : BitVec 64) : BitVec 64 := ((h <<< 1) &&& ~~~laneBit0) ||| below

/-- `below` for `q > 4`: `(v[q-1] >> 15) & LANE_BIT0` (lane bit 15 of the limb below). -/
def belowLane (hb : BitVec 64) : BitVec 64 := (hb >>> 15) &&& laneBit0

/-- The `L = 5` model above IS the generic loop at `m = 80`: `p = 15`, one
    lane limb with `below = carry` (plane bit 63), and no final mask (`p = 15`). -/
theorem mulZ5_is_generic (v : Planes) (h : BitVec 64) :
    top5 h = topP 15 h ∧ laneShift v h = shiftFrom (carry v) h ∧ (80 - 1 - 64) % 16 = 15 :=
  ⟨rfl, rfl, rfl⟩

/-- MAYO-3 top: `p = (108 − 65) % 16 = 11`, coefficient 107 = lane bit 11 of limb 6. -/
theorem top7_eq (h : BitVec 64) : (⟨(topP 11 h).truncate 4⟩ : GF16) = laneCoeff h 11 := by
  rw [laneCoeff, ofBits_eq_append]
  congr 1
  simp only [topP]
  bv_decide

theorem top7_lt (h : BitVec 64) : topP 11 h < 16 := by
  simp only [topP]; bv_decide

/-- Lane-limb carry from the limb below: each lane shifts up one bit and
    receives the same lane's bit 15 of the limb below at bit 0. -/
theorem shiftFrom_lanes (hb h : BitVec 64) :
    lane (shiftFrom (belowLane hb) h) 0 =
      (lane h 0 <<< 1) ||| (hb.extractLsb' (16 * 0 + 15) 1).zeroExtend 16 ∧
    lane (shiftFrom (belowLane hb) h) 1 =
      (lane h 1 <<< 1) ||| (hb.extractLsb' (16 * 1 + 15) 1).zeroExtend 16 ∧
    lane (shiftFrom (belowLane hb) h) 2 =
      (lane h 2 <<< 1) ||| (hb.extractLsb' (16 * 2 + 15) 1).zeroExtend 16 ∧
    lane (shiftFrom (belowLane hb) h) 3 =
      (lane h 3 <<< 1) ||| (hb.extractLsb' (16 * 3 + 15) 1).zeroExtend 16 := by
  simp only [lane, shiftFrom, belowLane, laneBit0]
  bv_decide

private theorem shiftedLane_bitK (x : BitVec 16) (p : BitVec 64) (k j : Nat) (hj : j < 16) :
    ((x <<< 1) ||| (p.extractLsb' k 1).zeroExtend 16).getLsbD j =
      if j = 0 then p.getLsbD k else x.getLsbD (j - 1) := by
  by_cases h : j = 0
  · subst h; simp
  · have h1 : ¬ j < 1 := by omega
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hj, h1, h]

private theorem bitOfLane {r h p : BitVec 64} {b k : Nat} (j : Nat) (hj : j < 16)
    (e : lane r b = (lane h b <<< 1) ||| (p.extractLsb' k 1).zeroExtend 16) :
    r.getLsbD (16 * b + j) = if j = 0 then p.getLsbD k else h.getLsbD (16 * b + (j - 1)) := by
  have := congrArg (fun x : BitVec 16 => x.getLsbD j) e
  simp only [lane_getLsbD _ _ _ hj, shiftedLane_bitK _ _ _ _ hj] at this
  rw [this]
  split
  · rfl
  · rw [lane_getLsbD _ _ _ (by omega)]

theorem laneCoeff_shiftFrom (hb h : BitVec 64) (j : Nat) (hj : j < 16) :
    laneCoeff (shiftFrom (belowLane hb) h) j = if j = 0 then laneCoeff hb 15 else laneCoeff h (j - 1) := by
  obtain ⟨e0, e1, e2, e3⟩ := shiftFrom_lanes hb h
  simp only [laneCoeff, bitOfLane j hj e0, bitOfLane j hj e1, bitOfLane j hj e2,
    bitOfLane j hj e3]
  split <;> rfl

private theorem laneMask12_bits :
    (∀ j, j < 12 → laneMask12.getLsbD (16 * 0 + j) = true) ∧
    (∀ j, j < 12 → laneMask12.getLsbD (16 * 1 + j) = true) ∧
    (∀ j, j < 12 → laneMask12.getLsbD (16 * 2 + j) = true) ∧
    (∀ j, j < 12 → laneMask12.getLsbD (16 * 3 + j) = true) := by
  rw [laneMask12_eq.2]; decide +kernel

/-- Masking the last limb to lane bits 0..11 keeps coefficients 96..107. -/
theorem laneCoeff_mask12 (h : BitVec 64) (j : Nat) (hj : j < 12) :
    laneCoeff (h &&& laneMask12) j = laneCoeff h j := by
  obtain ⟨m0, m1, m2, m3⟩ := laneMask12_bits
  simp only [laneCoeff, BitVec.getLsbD_and, m0 j hj, m1 j hj, m2 j hj, m3 j hj, Bool.and_true]

/-- `mul_z_mod_f::<7>(v, 108, f_tail)`, verbatim: top from lane bit 11 of
    limb 6; limbs 6, 5, 4 shifted top-down with `below` from limb 5, limb 4,
    the planes; limb 6 masked to lane bits 0..11 (`p = 11 < 15`); then the
    planes shift and the four taps. -/
def mulZ7 (f : Fin 4 → GF16) (v : MVec7) : MVec7 :=
  let top : GF16 := ⟨(topP 11 v.h6).truncate 4⟩
  let h6 := shiftFrom (belowLane v.h5) v.h6
  let h5 := shiftFrom (belowLane v.h4) v.h5
  let h4 := shiftFrom (carry v.planes) v.h4
  ⟨taps top f (shl1 v.planes), h4, h5, h6 &&& laneMask12⟩

/-- Output padding is zero, for every input. -/
theorem mulZ7_padZero (f : Fin 4 → GF16) (v : MVec7) : (mulZ7 f v).padZero := by
  simp only [mulZ7, MVec7.padZero, laneMask12]
  bv_decide

/-- **`mul_z_mod_f::<7>` (m = 108) is correct**: coefficient `i < 108` of
    the result is `y[i-1]` (0 for `i = 0`) plus `y[107] · F_TAIL[i]` for
    `i < 4`. (Padding bits of the input are never read: the dropped slot
    past coefficient 107 is masked off, so no input precondition is needed;
    `mulZ7_padZero` gives zero output padding.) -/
theorem mulZ7_coeff (f : Fin 4 → GF16) (v : MVec7) (i : Nat) (hi : i < 108) :
    (mulZ7 f v).coeff i =
      (if i = 0 then 0 else v.coeff (i - 1)) + tapTerm (v.coeff 107) f i := by
  have t : v.coeff 107 = laneCoeff v.h6 11 := by simp [MVec7.coeff]
  rw [t, ← top7_eq]
  unfold mulZ7
  by_cases a : i < 64
  · simp only [MVec7.coeff, a, if_true]
    rw [coeff_taps _ _ _ _ a, coeff_shl1 _ _ a]
    by_cases h0 : i = 0
    · simp [h0]
    · have : i - 1 < 64 := by omega
      simp [h0, this]
  have h4 : ¬ i < 4 := by omega
  have h0 : i ≠ 0 := by omega
  simp only [tapTerm, h4, dite_false, GF16.add_zero, h0, if_false]
  by_cases b : i < 80
  · simp only [MVec7.coeff, a, b, if_true, if_false]
    rw [show shiftFrom (carry v.planes) v.h4 = laneShift v.planes v.h4 from rfl,
      laneCoeff_laneShift _ _ _ (by omega)]
    by_cases e : i = 64
    · subst e; simp
    · have h1 : ¬ i - 1 < 64 := by omega
      have h2 : i - 64 ≠ 0 := by omega
      have h3 : i - 1 < 80 := by omega
      have h5 : i - 64 - 1 = i - 1 - 64 := by omega
      simp [h1, h2, h3, h5]
  by_cases c : i < 96
  · simp only [MVec7.coeff, a, b, c, if_true, if_false]
    rw [laneCoeff_shiftFrom _ _ _ (by omega)]
    by_cases e : i = 80
    · subst e; simp
    · have h1 : ¬ i - 1 < 64 := by omega
      have h1' : ¬ i - 1 < 80 := by omega
      have h2 : i - 80 ≠ 0 := by omega
      have h3 : i - 1 < 96 := by omega
      have h5 : i - 80 - 1 = i - 1 - 80 := by omega
      simp [h1, h1', h2, h3, h5]
  · simp only [MVec7.coeff, a, b, c, if_false]
    rw [laneCoeff_mask12 _ _ (by omega), laneCoeff_shiftFrom _ _ _ (by omega)]
    by_cases e : i = 96
    · subst e; simp
    · have h1 : ¬ i - 1 < 64 := by omega
      have h1' : ¬ i - 1 < 80 := by omega
      have h1'' : ¬ i - 1 < 96 := by omega
      have h2 : i - 96 ≠ 0 := by omega
      have h5 : i - 96 - 1 = i - 1 - 96 := by omega
      simp [h1, h1', h1'', h2, h5]

/-- MAYO-3 instance (`L = 7`, `F_TAIL = [8, 0, 1, 7]`). -/
theorem mulZ_mayo3 (v : MVec7) (i : Nat) (hi : i < 108) :
    (mulZ7 (tailFn Params.mayo3FTail) v).coeff i =
      (if i = 0 then 0 else v.coeff (i - 1)) + tapTerm (v.coeff 107) (tailFn Params.mayo3FTail) i :=
  mulZ7_coeff _ v i hi

/-- MAYO-3 tap products: `(x³·top, 0, top, (x²+x+1)·top)`. -/
theorem ftail_taps_mayo3 : ∀ top : GF16,
    top * tailFn Params.mayo3FTail 0 = 8 * top ∧ top * tailFn Params.mayo3FTail 1 = 0 ∧
    top * tailFn Params.mayo3FTail 2 = top ∧ top * tailFn Params.mayo3FTail 3 = 7 * top := by
  decide

end Mayo
