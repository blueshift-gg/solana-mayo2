/-
  Mayo.Reduction — `src/gf16.rs::mul_z_mod_f` (MAYO-2, four planes):
  multiply a bit-sliced m-vec by `z` modulo
  `f(z) = z^64 + Σ_{jj<4} F_TAIL[jj]·z^jj`.

  The spec (`host-tests/src/reference.rs`, `compute_rhs` in `mayo.c`):
      top = y[63];  y ← (0, y[0], …, y[62]);  y[jj] += top · F_TAIL[jj].
  (`z^64 ≡ Σ F_TAIL[jj]·z^jj` in characteristic 2.)

  What is proved:

  * Top extraction (`top4_eq`, `top4_lt`, by `bv_decide`): Rust's
    `(v0>>63) | ((v1>>62)&2) | ((v2>>61)&4) | ((v3>>60)&8)` is
    coefficient 63 (bit 63 of each plane) and fits in a nibble.
  * The shift (`coeff_shl1`): `v[b] <<= 1` moves coefficient `i-1` to `i`.
  * Reduction taps (`tapBit_getLsbD`, `coeff_tap`, `coeff_taps`): XORing
    bit `b` of `q = mul(top, F_TAIL[jj])` into bit `jj` of plane `b` adds
    `q` to coefficient `jj` and nothing elsewhere; `rustMul_lt_16`
    (GF16.lean) makes `mul(..) as u64` exactly that nibble.
  * The whole function (`mulZ4_coeff`, any tail; `mulZ_mayo2` for
    `F_TAIL = [8, 0, 2, 8]`): every output coefficient matches the spec.
    `ftail_taps` lists the MAYO-2 tap products.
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

/-- Rust: `(v[0]>>63) | ((v[1]>>62)&2) | ((v[2]>>61)&4) | ((v[3]>>60)&8)`. -/
def top4 (v : Planes) : BitVec 64 :=
  (v.p0 >>> 63) ||| ((v.p1 >>> 62) &&& 2) ||| ((v.p2 >>> 61) &&& 4) ||| ((v.p3 >>> 60) &&& 8)

theorem top4_lt (v : Planes) : top4 v < 16 := by
  simp only [top4]; bv_decide

/-- `top` (`as u8`, then used as a nibble) is coefficient 63. -/
theorem top4_eq (v : Planes) : (⟨(top4 v).truncate 4⟩ : GF16) = v.coeff 63 := by
  rw [Planes.coeff, ofBits_eq_append]
  congr 1
  simp only [top4]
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

/-- `mul_z_mod_f` (MAYO-2, four planes). -/
def mulZ4 (f : Fin 4 → GF16) (v : Planes) : Planes :=
  taps ⟨(top4 v).truncate 4⟩ f (shl1 v)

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

/-- **`mul_z_mod_f` is correct**: coefficient `i < 64` of the result is
    `y[i-1]` (0 for `i = 0`) plus `y[63] · F_TAIL[i]` for `i < 4`. -/
theorem mulZ4_coeff (f : Fin 4 → GF16) (v : Planes) (i : Nat) (hi : i < 64) :
    (mulZ4 f v).coeff i =
      (if i = 0 then 0 else v.coeff (i - 1)) + tapTerm (v.coeff 63) f i := by
  rw [mulZ4, coeff_taps _ _ _ _ hi, coeff_shl1 _ _ hi, top4_eq]

-- ============================================================================
-- The MAYO-2 tail
-- ============================================================================

/-- A tail list as the function `Fin 4 → GF16` used above. -/
def tailFn (t : List Nat) : Fin 4 → GF16 := fun i => (⟨BitVec.ofNat 4 (t.getD i.val 0)⟩ : GF16)

/-- MAYO-2 tap products `{8, 0, 2, 8}` → `(x³·top, 0, x·top, x³·top)`, for
    every possible `top`; tap 1 is always zero. -/
theorem ftail_taps : ∀ top : GF16,
    top * tailFn Params.mayo2FTail 0 = 8 * top ∧ top * tailFn Params.mayo2FTail 1 = 0 ∧
    top * tailFn Params.mayo2FTail 2 = 2 * top ∧ top * tailFn Params.mayo2FTail 3 = 8 * top := by
  decide

/-- MAYO-2 instance (`F_TAIL = [8, 0, 2, 8]`). -/
theorem mulZ_mayo2 (v : Planes) (i : Nat) (hi : i < 64) :
    (mulZ4 (tailFn Params.mayo2FTail) v).coeff i =
      (if i = 0 then 0 else v.coeff (i - 1)) + tapTerm (v.coeff 63) (tailFn Params.mayo2FTail) i :=
  mulZ4_coeff _ v i hi

end Mayo
