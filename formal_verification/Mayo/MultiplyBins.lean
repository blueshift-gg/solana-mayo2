/-
  Mayo.MultiplyBins — the 14-step `multiply_bins` schedule computes
  `Σ_{v=0..15} v · bins[v]`.

  `schedule` is `src/gf16.rs::schedule` (the body of `multiply_bins`:
  the `x⁻¹` chain `CHAIN_X_INV` run to completion, then the `x` chain
  `CHAIN_X`, joined as `a + x·b`) transcribed step for step, generic over
  the vector type: `x` is the limb-wise XOR, `ld v` loads bin `v`, and
  `mx` / `mxi` are the unary scalings by `x` / `x⁻¹` (`plane_mul_x{,_inv}`).
  Each bin is read exactly once.

  Scalar theorem (`multiplyBins_correct`): over GF(16),
      ∀ b : Fin 16 → GF16,  schedule (+) (2·) (9·) b = Σ_v v · b v.
  16¹⁶ inputs is too many to enumerate, so the proof is by linearity:
  the schedule is additive in `b` (`scalarSched_add`; it is built from `+`
  and the constant multiplications by 2 and 9 only), the 16 one-hot bin
  sets `single v x` are checked by `decide` (`scalarSched_single`), and
  every `b` is a sum of one-hot sets (induction over `truncBins k b`, the
  first `k` bins of `b`).

  Vector theorem (`multiplyBins_planes`): coefficient `i` of the output on
  the four planes is the scalar schedule applied to the bins' coefficient
  `i`, because `BitSlice.lean` shows every step acts coefficient-wise
  (bit-slicing is lane-wise independent) — `schedule_map` transfers that
  through all 14 steps. So coefficient `i` of `multiply_bins(bins)` is
  `Σ_v v · bins[v][i]` for every `i < 64`.

  Chain accumulator from zero (`chainAcc_eq_schedule`, `chainAcc_correct`,
  `chainAcc_planes`): `src/verify.rs::ps_col` (`asm/ps_col.s` on SBF)
  computes each `PS[r][c]` without bins. The key's columns are
  counting-sorted by the chain position of `s_c[j]`; group `v`'s live
  range (its cells with `j ≥ r`, tracked by a cursor that drops a group's
  smallest column as the walk passes it) is XORed straight into one
  accumulator: from `acc = 0`, for each `v` of `CHAIN_X_INV`,
  `acc = x⁻¹·acc; acc ^= Σ group v`, then a fresh `acc = 0` over `CHAIN_X`
  with `x·`, returning `x_inv_acc ^ x·x_acc`. Since `x⁻¹·0 = x·0 = 0`
  and XOR is commutative, this equals `schedule` for ANY vector type with
  those properties — proved once generically, then instantiated for GF(16)
  scalars and the four planes, so it too is `Σ_v v·bin_v` coefficient-wise.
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

/-- `multiply_bins` (MAYO-2, four planes): `schedule` over the planes. -/
def multiplyBins4 (bins : Fin 16 → Planes) : Planes :=
  schedule Planes.xor Planes.mulX Planes.mulXInv bins

/-- Coefficient `i` of the output is `Σ_v v · bins[v][i]`. -/
theorem multiplyBins_planes (bins : Fin 16 → Planes) (i : Nat) :
    (multiplyBins4 bins).coeff i = dot16 (fun v => (bins v).coeff i) := by
  rw [multiplyBins4, schedule_map _ _ _ (fun P => P.coeff i)
    (fun a b => Planes.coeff_xor a b i) (fun a => Planes.coeff_mulX a i)
    (fun a => Planes.coeff_mulXInv a i), multiplyBins_correct]

-- ============================================================================
-- Chain accumulator from zero (`verify.rs::ps_col`)
-- ============================================================================

/-- `ps_col`'s chains: `acc = mxi(acc); acc ^= bin_v` from `acc = 0` over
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

/-- `ps_col` on the planes: coefficient `i` is `Σ_v v · bin_v[i]`. -/
theorem chainAcc_planes (bin : Fin 16 → Planes) (i : Nat) :
    (chainAcc Planes.xor Planes.mulX Planes.mulXInv Planes.zero bin).coeff i =
      dot16 (fun v => (bin v).coeff i) := by
  rw [chainAcc_eq_schedule _ _ _ _ Planes.xor_comm Planes.zero_xor Planes.mulX_zero
    Planes.mulXInv_zero]
  exact multiplyBins_planes bin i

end Mayo
