/-
  Mayo.MultiplyBins — the 14-step `multiply_bins` schedule computes
  `Σ_{v=0..15} v · bins[v]`.

  `schedule` is `src/gf16.rs::schedule` (the body of `multiply_bins`:
  the `x⁻¹` chain `CHAIN_X_INV` run to completion, then the `x` chain
  `CHAIN_X`, joined as `a + x·b`) transcribed step for step, generic over the limb-slice type exactly as
  the Rust is generic over `W`: `x` is the limb-wise XOR, `ld v` loads
  bin `v`, and `mx` / `mxi` are the unary scalings by `x` / `x⁻¹`
  (`plane_mul_x{,_inv}` for `W = 4`, `lane_mul_x{,_inv}` for `W = 1`).
  Each bin is read exactly once.

  Scalar theorem (`multiplyBins_correct`): over GF(16),
      ∀ b : Fin 16 → GF16,  schedule (+) (2·) (9·) b = Σ_v v · b v.
  16¹⁶ inputs is too many to enumerate, so the proof is by linearity:
  the schedule is additive in `b` (`scalarSched_add`; it is built from `+`
  and the constant multiplications by 2 and 9 only), the 16 one-hot bin
  sets `single v x` are checked by `decide` (`scalarSched_single`), and
  every `b` is a sum of one-hot sets (induction over `truncBins k b`, the
  first `k` bins of `b`).

  Vector theorems (`multiplyBins_planes`, `multiplyBins_mvec5`): Rust runs
  the schedule once on the four planes and, for `L = 5`, once more on the
  lane limb (the two never interact). Coefficient `i` of each output is
  the scalar schedule applied to the bins' coefficient `i`, because
  `BitSlice.lean` shows every step acts coefficient-wise (bit-slicing is
  lane-wise independent) — `schedule_map` transfers that through all 14
  steps. Together: coefficient `i` of `multiply_bins(bins)` is
  `Σ_v v · bins[v][i]`, for every `i < 64` (`L = 4`) / `i < 80` (`L = 5`).

  Chain accumulator from zero (`chainAcc_eq_schedule`, `chainAcc_correct`,
  `chainAcc_planes`, `chainAcc_mvec5`): `src/verify.rs::sps_slot` never
  stores bins. It starts `acc = 0` and for each `v` of `CHAIN_X_INV` does
  `acc = x⁻¹·acc; acc ^= bin_v`, then a fresh `acc = 0` over `CHAIN_X`
  with `x·`, and returns `x_inv_acc ^ x·x_acc`. Since `x⁻¹·0 = x·0 = 0`
  and XOR is commutative, this equals `schedule` for ANY vector type with
  those properties — proved once generically, then instantiated for GF(16)
  scalars, the `L = 4` planes and the full `L = 5` m-vec (`mul_x` /
  `mul_x_inv` on all five limbs), so it too is `Σ_v v·bin_v` coefficient-wise.

  MAYO-3 (`L = 7`, three lane limbs): `multiplyBins_mvec7`,
  `chainAcc_mvec7` (all 108 coefficients), and zero padding is preserved
  (`schedule_invariant`, `multiplyBins7_padZero`, `chainAcc_mvec7_padZero`).
-/

import Mayo.GF16
import Mayo.BitSlice

namespace Mayo

open GF16

/-- `src/gf16.rs::CHAIN_X_INV`: running value `a ← x⁻¹·a + bins[v]`, ends in bin 1. -/
def chainXInv : List (Fin 16) := [5, 10, 7, 14, 15, 13, 9, 1]

/-- `src/gf16.rs::CHAIN_X`: running value `b ← x·b + bins[v]`; result `a + x·b`. -/
def chainX : List (Fin 16) := [11, 12, 6, 3, 8, 4, 2]

/-- `src/gf16.rs::schedule`, verbatim, generic in the limb-slice type:
    `x` = limb-wise XOR, `mx` / `mxi` = multiply by `x` / `x⁻¹`, `ld v` = bin `v`.
    The two chains run sequentially:
    `a = ld(5); for v in [10,7,14,15,13,9,1] { a = x(ld(v), mxi(a)) }`,
    `b = ld(11); for v in [12,6,3,8,4,2] { b = x(ld(v), mx(b)) }`, `x(a, mx(b))`. -/
def schedule {α : Type} (x : α → α → α) (mx mxi : α → α) (ld : Fin 16 → α) : α :=
  let a := ([10, 7, 14, 15, 13, 9, 1] : List (Fin 16)).foldl (fun a v => x (ld v) (mxi a)) (ld 5)
  let b := ([12, 6, 3, 8, 4, 2] : List (Fin 16)).foldl (fun b v => x (ld v) (mx b)) (ld 11)
  x a (mx b)

/-- The loop bodies above are exactly the tails of `chainXInv` / `chainX`. -/
theorem schedule_chains : chainXInv = 5 :: [10, 7, 14, 15, 13, 9, 1] ∧
    chainX = 11 :: [12, 6, 3, 8, 4, 2] := ⟨rfl, rfl⟩

/-- The schedule over GF(16) scalars. -/
def scalarSched (b : Fin 16 → GF16) : GF16 :=
  schedule (· + ·) (fun s => 2 * s) (fun s => 9 * s) b

/-- Homomorphism transfer: any map that turns the vector XOR / scalings
    into the scalar ones commutes with the whole schedule. -/
theorem schedule_map {α : Type} (x : α → α → α) (mx mxi : α → α) (φ : α → GF16)
    (hadd : ∀ a b, φ (x a b) = φ a + φ b)
    (hx : ∀ a, φ (mx a) = 2 * φ a)
    (hxi : ∀ a, φ (mxi a) = 9 * φ a) (ld : Fin 16 → α) :
    φ (schedule x mx mxi ld) = scalarSched (fun v => φ (ld v)) := by
  simp only [schedule, scalarSched, List.foldl, hadd, hx, hxi]

-- ============================================================================
-- Scalar correctness by linearity
-- ============================================================================

theorem scalarSched_add (b c : Fin 16 → GF16) :
    scalarSched (addBins b c) = scalarSched b + scalarSched c := by
  simp only [scalarSched, schedule, List.foldl, addBins, GF16.mul_add]
  ac_rfl

/-- The 16 one-hot inputs (×16 values each): checked exhaustively. -/
theorem scalarSched_single :
    ∀ (v : Fin 16) (x : GF16), scalarSched (single v x) = dot16 (single v x) := by
  decide +kernel

/-- Bins `0 .. k-1` of `b`, the rest zero. -/
def truncBins (k : Nat) (b : Fin 16 → GF16) : Fin 16 → GF16 :=
  fun w => if w.val < k then b w else 0

/-- Bin `k` of `b` alone. -/
def pickBin (k : Nat) (b : Fin 16 → GF16) : Fin 16 → GF16 :=
  fun w => if w.val = k then b w else 0

theorem truncBins_succ (k : Nat) (b : Fin 16 → GF16) :
    truncBins (k + 1) b = addBins (truncBins k b) (pickBin k b) := by
  funext w
  simp only [truncBins, addBins, pickBin]
  by_cases h1 : w.val < k
  · have h2 : w.val < k + 1 := by omega
    have h3 : w.val ≠ k := by omega
    simp [h1, h2, h3, GF16.add_zero]
  · by_cases h3 : w.val = k
    · have h2 : w.val < k + 1 := by omega
      simp [h1, h2, h3, GF16.zero_add]
    · have h2 : ¬ w.val < k + 1 := by omega
      simp [h1, h2, h3, GF16.add_zero]

theorem pickBin_eq (k : Nat) (b : Fin 16 → GF16) :
    (∃ v : Fin 16, pickBin k b = single v (b v)) ∨ pickBin k b = zeroBins := by
  by_cases hk : k < 16
  · refine Or.inl ⟨⟨k, hk⟩, ?_⟩
    funext w
    simp only [pickBin, single]
    by_cases h : w.val = k
    · have : w = ⟨k, hk⟩ := Fin.ext h
      subst this
      simp
    · have : w ≠ ⟨k, hk⟩ := fun e => h (congrArg Fin.val e)
      simp [h, this]
  · refine Or.inr ?_
    funext w
    have : w.val ≠ k := by have := w.isLt; omega
    simp [pickBin, zeroBins, this]

theorem scalarSched_zero : scalarSched zeroBins = dot16 zeroBins := by decide

theorem scalarSched_pick (k : Nat) (b : Fin 16 → GF16) :
    scalarSched (pickBin k b) = dot16 (pickBin k b) := by
  rcases pickBin_eq k b with ⟨v, h⟩ | h <;> rw [h]
  · exact scalarSched_single v (b v)
  · exact scalarSched_zero

theorem scalarSched_trunc (k : Nat) (b : Fin 16 → GF16) :
    scalarSched (truncBins k b) = dot16 (truncBins k b) := by
  induction k with
  | zero =>
    have : truncBins 0 b = zeroBins := by funext w; simp [truncBins, zeroBins]
    rw [this]; exact scalarSched_zero
  | succ k ih =>
    rw [truncBins_succ, scalarSched_add, dot16_add, ih, scalarSched_pick]

/-- **`multiply_bins` is correct over GF(16)**, for all 16¹⁶ bin contents. -/
theorem multiplyBins_correct (b : Fin 16 → GF16) : scalarSched b = dot16 b := by
  have : truncBins 16 b = b := by funext w; simp [truncBins, w.isLt]
  rw [← this]; exact scalarSched_trunc 16 b

-- ============================================================================
-- Vector form: the Rust bit-sliced steps, coefficient by coefficient
-- ============================================================================

/-- `multiply_bins::<4>` (MAYO-2): `schedule::<4>` over the planes. -/
def multiplyBins4 (bins : Fin 16 → Planes) : Planes :=
  schedule Planes.xor Planes.mulX Planes.mulXInv bins

/-- `schedule::<1>` over the lane limb (`lane_mul_x`, `lane_mul_x_inv`). -/
def laneSched (hs : Fin 16 → BitVec 64) : BitVec 64 :=
  schedule (· ^^^ ·) laneMulX laneMulXInv hs

/-- `multiply_bins::<5>` (MAYO-1): planes pass, then the separate lane pass. -/
def multiplyBins5 (bins : Fin 16 → MVec5) : MVec5 :=
  ⟨multiplyBins4 (fun v => (bins v).planes), laneSched (fun v => (bins v).h)⟩

/-- `L = 4`: coefficient `i` of the output is `Σ_v v · bins[v][i]`. -/
theorem multiplyBins_planes (bins : Fin 16 → Planes) (i : Nat) :
    (multiplyBins4 bins).coeff i = dot16 (fun v => (bins v).coeff i) := by
  rw [multiplyBins4, schedule_map _ _ _ (fun P => P.coeff i)
    (fun a b => Planes.coeff_xor a b i) (fun a => Planes.coeff_mulX a i)
    (fun a => Planes.coeff_mulXInv a i), multiplyBins_correct]

/-- The lane pass: coefficient `64 + j` (`j < 16`) is `Σ_v v · bins[v][64 + j]`. -/
theorem laneSched_correct (hs : Fin 16 → BitVec 64) (j : Nat) (hj : j < 16) :
    laneCoeff (laneSched hs) j = dot16 (fun v => laneCoeff (hs v) j) := by
  rw [laneSched, schedule_map _ _ _ (fun h => laneCoeff h j)
    (fun a b => laneCoeff_xor a b j) (fun a => laneCoeff_laneMulX a j hj)
    (fun a => laneCoeff_laneMulXInv a j hj), multiplyBins_correct]

/-- `L = 5`: coefficient `i < 80` of the output is `Σ_v v · bins[v][i]`. -/
theorem multiplyBins_mvec5 (bins : Fin 16 → MVec5) (i : Nat) (hi : i < 80) :
    (multiplyBins5 bins).coeff i = dot16 (fun v => (bins v).coeff i) := by
  unfold multiplyBins5 MVec5.coeff
  by_cases h : i < 64
  · simp only [h, if_true]; exact multiplyBins_planes _ i
  · simp only [h, if_false]; exact laneSched_correct _ (i - 64) (by omega)

-- ============================================================================
-- Chain accumulator from zero (`src/verify.rs::sps_slot`)
-- ============================================================================

/-- `sps_slot`'s chains: `acc = mxi(acc); acc ^= bin_v` from `acc = 0` over
    `CHAIN_X_INV`, then likewise with `mx` over `CHAIN_X`; result
    `x_inv ^ mx(x)`. -/
def chainAcc {α : Type} (x : α → α → α) (mx mxi : α → α) (zero : α) (bin : Fin 16 → α) : α :=
  let xInv := chainXInv.foldl (fun acc v => x (mxi acc) (bin v)) zero
  let xAcc := chainX.foldl (fun acc v => x (mx acc) (bin v)) zero
  x xInv (mx xAcc)

/-- Generic: the zero-started accumulator equals `schedule` whenever XOR is
    commutative, `0` is its left unit and both scalings fix `0`. -/
theorem chainAcc_eq_schedule {α : Type} (x : α → α → α) (mx mxi : α → α) (zero : α)
    (hcomm : ∀ a b, x a b = x b a) (hzero : ∀ a, x zero a = a)
    (hmx : mx zero = zero) (hmxi : mxi zero = zero) (bin : Fin 16 → α) :
    chainAcc x mx mxi zero bin = schedule x mx mxi bin := by
  simp only [chainAcc, schedule, chainXInv, chainX, List.foldl, hmx, hmxi, hzero]
  simp only [hcomm _ (bin _)]

/-- Over GF(16): the chain accumulator computes `Σ_v v · bin_v`, all inputs. -/
theorem chainAcc_correct (bin : Fin 16 → GF16) :
    chainAcc (· + ·) (fun s => 2 * s) (fun s => 9 * s) 0 bin = dot16 bin := by
  rw [chainAcc_eq_schedule _ _ _ _ GF16.add_comm GF16.zero_add (GF16.mul_zero 2)
    (GF16.mul_zero 9)]
  exact multiplyBins_correct bin

namespace Planes
/-- The all-zero m-vec (`[0u64; 4]`). -/
def zero : Planes := ⟨0, 0, 0, 0⟩
theorem xor_comm (a b : Planes) : xor a b = xor b a := by
  simp only [xor, BitVec.xor_comm]
theorem zero_xor (a : Planes) : xor zero a = a := by
  cases a; simp only [xor, zero]; congr <;> bv_decide
theorem mulX_zero : mulX zero = zero := by
  simp only [mulX, zero]; congr <;> bv_decide
theorem mulXInv_zero : mulXInv zero = zero := by
  simp only [mulXInv, zero]; congr <;> bv_decide
end Planes

/-- `L = 4` `sps_slot`: coefficient `i` is `Σ_v v · bin_v[i]`. -/
theorem chainAcc_planes (bin : Fin 16 → Planes) (i : Nat) :
    (chainAcc Planes.xor Planes.mulX Planes.mulXInv Planes.zero bin).coeff i =
      dot16 (fun v => (bin v).coeff i) := by
  rw [chainAcc_eq_schedule _ _ _ _ Planes.xor_comm Planes.zero_xor Planes.mulX_zero
    Planes.mulXInv_zero]
  exact multiplyBins_planes bin i

namespace MVec5
/-- `gf16::mul_x::<5>`: `plane_mul_x` on limbs 0..3, `lane_mul_x` on limb 4. -/
def mulX (v : MVec5) : MVec5 := ⟨v.planes.mulX, laneMulX v.h⟩
/-- `gf16::mul_x_inv::<5>`. -/
def mulXInv (v : MVec5) : MVec5 := ⟨v.planes.mulXInv, laneMulXInv v.h⟩
def zero : MVec5 := ⟨Planes.zero, 0⟩

theorem coeff_mulX (v : MVec5) (i : Nat) (hi : i < 80) : (mulX v).coeff i = 2 * v.coeff i := by
  unfold coeff mulX
  split
  · exact Planes.coeff_mulX _ _
  · exact laneCoeff_laneMulX _ _ (by omega)

theorem coeff_mulXInv (v : MVec5) (i : Nat) (hi : i < 80) :
    (mulXInv v).coeff i = 9 * v.coeff i := by
  unfold coeff mulXInv
  split
  · exact Planes.coeff_mulXInv _ _
  · exact laneCoeff_laneMulXInv _ _ (by omega)

theorem xor_comm (a b : MVec5) : xor a b = xor b a := by
  simp only [xor, Planes.xor_comm, BitVec.xor_comm]
theorem zero_xor (a : MVec5) : xor zero a = a := by
  cases a; simp only [xor, zero, Planes.zero_xor]; congr; bv_decide
theorem mulX_zero : mulX zero = zero := by
  simp only [mulX, zero, Planes.mulX_zero, laneMulX]; congr 1
theorem mulXInv_zero : mulXInv zero = zero := by
  simp only [mulXInv, zero, Planes.mulXInv_zero, laneMulXInv]; congr 1
end MVec5

/-- `L = 5` `sps_slot` (whole-m-vec `mul_x` / `mul_x_inv`): coefficient
    `i < 80` is `Σ_v v · bin_v[i]`. -/
theorem chainAcc_mvec5 (bin : Fin 16 → MVec5) (i : Nat) (hi : i < 80) :
    (chainAcc MVec5.xor MVec5.mulX MVec5.mulXInv MVec5.zero bin).coeff i =
      dot16 (fun v => (bin v).coeff i) := by
  rw [chainAcc_eq_schedule _ _ _ _ MVec5.xor_comm MVec5.zero_xor MVec5.mulX_zero
    MVec5.mulXInv_zero]
  rw [schedule_map _ _ _ (fun P => P.coeff i) (fun a b => MVec5.coeff_xor a b i)
    (fun a => MVec5.coeff_mulX a i hi) (fun a => MVec5.coeff_mulXInv a i hi),
    multiplyBins_correct]

-- ============================================================================
-- MAYO-3 (L = 7): three lane limbs, zero padding
-- ============================================================================

/-- `multiply_bins::<7>`: the planes pass, then one `lane_pass` per lane limb 4..6. -/
def multiplyBins7 (bins : Fin 16 → MVec7) : MVec7 :=
  ⟨multiplyBins4 (fun v => (bins v).planes), laneSched (fun v => (bins v).h4),
    laneSched (fun v => (bins v).h5), laneSched (fun v => (bins v).h6)⟩

/-- `L = 7`: coefficient `i < 108` of the output is `Σ_v v · bins[v][i]`. -/
theorem multiplyBins_mvec7 (bins : Fin 16 → MVec7) (i : Nat) (hi : i < 108) :
    (multiplyBins7 bins).coeff i = dot16 (fun v => (bins v).coeff i) := by
  unfold multiplyBins7 MVec7.coeff
  by_cases a : i < 64
  · simp only [a, if_true]; exact multiplyBins_planes _ i
  by_cases b : i < 80
  · simp only [a, b, if_true, if_false]; exact laneSched_correct _ _ (by omega)
  by_cases c : i < 96
  · simp only [a, b, c, if_true, if_false]; exact laneSched_correct _ _ (by omega)
  · simp only [a, b, c, if_false]; exact laneSched_correct _ _ (by omega)

/-- Any predicate closed under the schedule's three operations and true of
    every bin holds of the schedule's output. -/
theorem schedule_invariant {α : Type} (x : α → α → α) (mx mxi : α → α) (P : α → Prop)
    (hx : ∀ a b, P a → P b → P (x a b)) (hmx : ∀ a, P a → P (mx a))
    (hmxi : ∀ a, P a → P (mxi a)) (ld : Fin 16 → α) (hld : ∀ v, P (ld v)) :
    P (schedule x mx mxi ld) := by
  simp only [schedule, List.foldl]
  repeat (first | apply hx | apply hmx | apply hmxi | apply hld)

/-- Zero padding in every bin ⇒ zero padding in the `multiply_bins::<7>` output. -/
theorem multiplyBins7_padZero (bins : Fin 16 → MVec7) (h : ∀ v, (bins v).padZero) :
    (multiplyBins7 bins).padZero := by
  unfold multiplyBins7 MVec7.padZero laneSched
  rw [laneMask12_eq.1]
  exact schedule_invariant _ _ _ (fun a => a &&& ~~~rep16 0x0FFF = 0)
    (fun a b ha hb => xor_pad _ a b ha hb) (fun a ha => laneMulX_pad _ a ha)
    (fun a ha => laneMulXInv_pad _ a ha) _ (fun v => by
      have := h v; unfold MVec7.padZero at this; rw [laneMask12_eq.1] at this; exact this)

namespace MVec7
def zero : MVec7 := ⟨Planes.zero, 0, 0, 0⟩
theorem xor_comm (a b : MVec7) : xor a b = xor b a := by
  simp only [xor, Planes.xor_comm, BitVec.xor_comm]
theorem zero_xor (a : MVec7) : xor zero a = a := by
  cases a; simp only [xor, zero, Planes.zero_xor]; congr <;> bv_decide
theorem mulX_zero : mulX zero = zero := by
  simp only [mulX, zero, Planes.mulX_zero, laneMulX]; congr 1
theorem mulXInv_zero : mulXInv zero = zero := by
  simp only [mulXInv, zero, Planes.mulXInv_zero, laneMulXInv]; congr 1
theorem padZero_zero : zero.padZero := by
  simp only [padZero, zero, laneMask12]; bv_decide
end MVec7

/-- `L = 7` `sps_slot` (whole-m-vec `mul_x` / `mul_x_inv` on all 7 limbs):
    coefficient `i < 108` is `Σ_v v · bin_v[i]`. -/
theorem chainAcc_mvec7 (bin : Fin 16 → MVec7) (i : Nat) (hi : i < 108) :
    (chainAcc MVec7.xor MVec7.mulX MVec7.mulXInv MVec7.zero bin).coeff i =
      dot16 (fun v => (bin v).coeff i) := by
  rw [chainAcc_eq_schedule _ _ _ _ MVec7.xor_comm MVec7.zero_xor MVec7.mulX_zero
    MVec7.mulXInv_zero]
  rw [schedule_map _ _ _ (fun P => P.coeff i) (fun a b => MVec7.coeff_xor a b i)
    (fun a => MVec7.coeff_mulX a i hi) (fun a => MVec7.coeff_mulXInv a i hi),
    multiplyBins_correct]

/-- …and its output keeps zero padding when every bin does. -/
theorem chainAcc_mvec7_padZero (bin : Fin 16 → MVec7) (h : ∀ v, (bin v).padZero) :
    (chainAcc MVec7.xor MVec7.mulX MVec7.mulXInv MVec7.zero bin).padZero := by
  rw [chainAcc_eq_schedule _ _ _ _ MVec7.xor_comm MVec7.zero_xor MVec7.mulX_zero
    MVec7.mulXInv_zero]
  exact schedule_invariant _ _ _ MVec7.padZero MVec7.padZero_xor MVec7.padZero_mulX
    MVec7.padZero_mulXInv _ h

end Mayo
