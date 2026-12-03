/-
  Mayo.Sps — the binning identity, the symmetric-pair SPS merge and
  λ folding of `src/verify.rs`.

  1. Binning (`binning`): filling 16 bins with `bins[s_r] += x_r` for the
     entries of any list, then taking `Σ_v v · bins[v]` (`multiply_bins`,
     proved in `MultiplyBins.lean`), yields `Σ_r s_r · x_r`. This is how
     every `PS[r][c] = Σ_{j ≥ r} P[r][j] · s_c[j]` (`ps_by_bins`, and its
     streamed form `psCol_correct`) and every SPS slot is evaluated
     without a single general GF(16) multiply.

  2. Symmetric pairs (`symBins_offdiag`, `symBins_diag`, `slot_eq_whip`):
     `compute_rhs` only reads `SPS[a][c] + SPS[c][a]` (a ≠ c) or
     `SPS[a][a]`. Rust fills ONE bin set per unordered pair `{a, c}`,
     `a ≤ c`: for each row `r`, `bins[s_a[r]] += PS[r][c]` and, if
     `a ≠ c`, `bins[s_c[r]] += PS[r][a]`. Its `multiply_bins` is exactly
     `SPS[a][c] + SPS[c][a]` (resp. `SPS[a][a]`), where
     `SPS[a][c] = Σ_r s_a[r] · PS[r][c]` as in `reference.rs`.

  2b. Streaming (`fill_apply`, `fill_perm`, `binning_perm`,
     `chainAcc_groups`, `psCol_correct`): bin `v` is the sum of the
     entries keyed `v` whatever their order, so `verify.rs`'s counting
     sort of the key's columns by the chain position of `s_c[j]` only
     permutes the fill; and `ps_col`'s zero-started chain accumulator over
     the group totals — each group's live range being its cells with
     `j ≥ r` — yields `PS[r][c] = Σ_{j ≥ r} P[r][j] · s_c[j]` with no bins
     stored. (`spsSlot_offdiag` / `spsSlot_diag` state the same streaming
     for an SPS slot; main's SPS stage uses the stored symmetric bins of
     item 2 instead.)

  3. λ folding (`lam_fold_slot`, `lam_fold_other`): XORing `λ[r]` into
     `PS[r][0]` before the fan adds exactly `Λ(s_a) = Σ_r s_a[r] · λ[r]`
     to slot `{a, 0}` and leaves every slot `{a, c}` with `a, c ≠ 0`
     unchanged (linearity of the SPS map in its `PS` argument).

  Everything here is stated for one GF(16) coefficient; the Rust m-vec
  operations are coefficient-wise (`BitSlice.lean`, `MultiplyBins.lean`),
  so the identities hold at every coefficient of the m-vec.
-/

import Mayo.GF16
import Mayo.MultiplyBins

namespace Mayo

open GF16

-- ============================================================================
-- 1. Binning
-- ============================================================================

/-- `bins[s] ^= x` (Rust: per-limb XOR of an m-vec into bin `s`). -/
def addBin (bins : Fin 16 → GF16) (s : Fin 16) (x : GF16) : Fin 16 → GF16 :=
  fun w => if w = s then bins w + x else bins w

theorem addBin_eq (bins : Fin 16 → GF16) (s : Fin 16) (x : GF16) :
    addBin bins s x = addBins bins (single s x) := by
  funext w
  simp only [addBin, addBins, single]
  by_cases h : w = s <;> simp [h, GF16.add_zero]

theorem dot16_addBin (bins : Fin 16 → GF16) (s : Fin 16) (x : GF16) :
    dot16 (addBin bins s x) = dot16 bins + ofFin s * x := by
  rw [addBin_eq, dot16_add, dot16_single]

/-- Fill bins from a list of `(bin, value)` entries, in order. -/
def fill (bins : Fin 16 → GF16) : List (Fin 16 × GF16) → Fin 16 → GF16
  | [] => bins
  | (s, x) :: rest => fill (addBin bins s x) rest

/-- `Σ_r s_r · x_r` over a list of entries. -/
def wsum : List (Fin 16 × GF16) → GF16
  | [] => 0
  | (s, x) :: rest => ofFin s * x + wsum rest

theorem fill_correct (bins : Fin 16 → GF16) (l : List (Fin 16 × GF16)) :
    dot16 (fill bins l) = dot16 bins + wsum l := by
  induction l generalizing bins with
  | nil => simp [fill, wsum, GF16.add_zero]
  | cons e rest ih =>
    obtain ⟨s, x⟩ := e
    simp only [fill, wsum, ih, dot16_addBin, GF16.add_assoc]

/-- **Binning identity**: `Σ_v v · bins[v] = Σ_r s_r · x_r` after
    `bins[s_r] += x_r` for every entry, from zeroed bins. -/
theorem binning (l : List (Fin 16 × GF16)) : dot16 (fill zeroBins l) = wsum l := by
  rw [fill_correct, dot16_zero, GF16.zero_add]

/-- PS by bins: for row cells `P[r][j]` (`j ∈ cols`), filling column `c`'s
    bins with `bins[s_c[j]] += P[r][j]` gives `Σ_j P[r][j] · s_c[j]`. -/
theorem ps_by_bins (cols : List Nat) (P : Nat → GF16) (sc : Nat → Fin 16) :
    dot16 (fill zeroBins (cols.map fun j => (sc j, P j))) =
      (cols.map fun j => P j * ofFin (sc j)).foldr (· + ·) 0 := by
  rw [binning]
  induction cols with
  | nil => rfl
  | cons j rest ih => simp only [List.map, wsum, List.foldr, ih, GF16.mul_comm]

-- ----------------------------------------------------------------------------
-- Order independence (justifies `ps_col`'s counting sort + streaming)
-- ----------------------------------------------------------------------------

/-- Group `w`'s total: the sum of the values of the entries with bin `w`. -/
def binAt (w : Fin 16) : List (Fin 16 × GF16) → GF16
  | [] => 0
  | (s, x) :: rest => (if s = w then x else 0) + binAt w rest

/-- Bin `w` after the fill is its initial value plus group `w`'s total —
    it depends only on which entries land in `w`, not on their order. -/
theorem fill_apply (bins : Fin 16 → GF16) (l : List (Fin 16 × GF16)) (w : Fin 16) :
    fill bins l w = bins w + binAt w l := by
  induction l generalizing bins with
  | nil => simp [fill, binAt, GF16.add_zero]
  | cons e rest ih =>
    obtain ⟨s, x⟩ := e
    simp only [fill, binAt, ih, addBin]
    by_cases h : w = s
    · subst h; simp only [if_true]; ac_rfl
    · have h' : ¬ s = w := fun e => h e.symm
      simp only [h, h', if_false, GF16.zero_add]

theorem addBin_comm (b : Fin 16 → GF16) (s t : Fin 16) (x y : GF16) :
    addBin (addBin b s x) t y = addBin (addBin b t y) s x := by
  funext w
  simp only [addBin_eq, addBins]
  ac_rfl

/-- Filling is invariant under any permutation of the entry list. -/
theorem fill_perm {l₁ l₂ : List (Fin 16 × GF16)} (h : l₁.Perm l₂) (bins : Fin 16 → GF16) :
    fill bins l₁ = fill bins l₂ := by
  induction h generalizing bins with
  | nil => rfl
  | cons e _ ih => obtain ⟨s, x⟩ := e; simp only [fill, ih]
  | swap e f l => obtain ⟨s, x⟩ := e; obtain ⟨t, y⟩ := f; simp only [fill, addBin_comm]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- Hence `Σ_v v·bins[v]` is invariant under reordering the rows. -/
theorem binning_perm {l₁ l₂ : List (Fin 16 × GF16)} (h : l₁.Perm l₂) :
    dot16 (fill zeroBins l₁) = dot16 (fill zeroBins l₂) := by
  rw [fill_perm h]

theorem wsum_append (l₁ l₂ : List (Fin 16 × GF16)) : wsum (l₁ ++ l₂) = wsum l₁ + wsum l₂ := by
  induction l₁ with
  | nil => simp [wsum, GF16.zero_add]
  | cons e rest ih =>
    obtain ⟨s, x⟩ := e
    show wsum ((s, x) :: (rest ++ l₂)) = _
    simp only [wsum, ih, GF16.add_assoc]

/-- **Streaming**: running the zero-started chain accumulator
    (`chainAcc`, `MultiplyBins.lean`) on the group totals `binAt v l` —
    never materialising bins, consuming each group whole, in any order
    within or across groups — yields `Σ_r s_r · x_r`. -/
theorem chainAcc_groups (l : List (Fin 16 × GF16)) :
    chainAcc (· + ·) (fun s => 2 * s) (fun s => 9 * s) 0 (fun v => binAt v l) = wsum l := by
  have : (fun v => binAt v l) = fill zeroBins l := by
    funext v; rw [fill_apply]; simp [zeroBins, GF16.zero_add]
  rw [this, chainAcc_correct, binning]

/-- **`ps_col` is correct**: for the live cells `P[r][j]` of a row (`cols`
    = the columns `j ≥ r`, in any order — e.g. grouped by chain position),
    the chain accumulator over the group totals `Σ_{j : s_c[j] = v} P[r][j]`
    is `Σ_j P[r][j] · s_c[j] = PS[r][c]`. -/
theorem psCol_correct (cols : List Nat) (P : Nat → GF16) (sc : Nat → Fin 16) :
    chainAcc (· + ·) (fun s => 2 * s) (fun s => 9 * s) 0
        (fun v => binAt v (cols.map fun j => (sc j, P j))) =
      (cols.map fun j => P j * ofFin (sc j)).foldr (· + ·) 0 := by
  rw [chainAcc_groups, ← binning, ps_by_bins]

-- ============================================================================
-- 2. Symmetric-pair SPS bins
-- ============================================================================

section Symmetric

-- `s a r`: nibble `r` of signature vector `s_a`.
variable (s : Nat → Nat → Fin 16)

/-- `SPS[a][c]` over the first `n` rows: `Σ_{r<n} s_a[r] · PS[r][c]`. -/
def sps (ps : Nat → Nat → GF16) (a c : Nat) : Nat → GF16
  | 0 => 0
  | n + 1 => sps ps a c n + ofFin (s a n) * ps n c

/-- The Rust symmetric bin set for pair `(a, c)` after `n` rows:
    `bins[s_a[r]] ^= PS[r][c]`, and off the diagonal `bins[s_c[r]] ^= PS[r][a]`. -/
def symBins (ps : Nat → Nat → GF16) (a c : Nat) : Nat → Fin 16 → GF16
  | 0 => zeroBins
  | n + 1 =>
    let b := addBin (symBins ps a c n) (s a n) (ps n c)
    if a = c then b else addBin b (s c n) (ps n a)

/-- Off the diagonal the shared bin set yields `SPS[a][c] + SPS[c][a]`. -/
theorem symBins_offdiag (ps : Nat → Nat → GF16) (a c : Nat) (h : a ≠ c) (n : Nat) :
    dot16 (symBins s ps a c n) = sps s ps a c n + sps s ps c a n := by
  induction n with
  | zero => simp only [symBins, sps, dot16_zero, GF16.add_zero]
  | succ n ih =>
    simp only [symBins, sps, h, if_false, dot16_addBin, ih]
    ac_rfl

/-- On the diagonal it yields `SPS[a][a]`. -/
theorem symBins_diag (ps : Nat → Nat → GF16) (a n : Nat) :
    dot16 (symBins s ps a a n) = sps s ps a a n := by
  induction n with
  | zero => simp only [symBins, sps, dot16_zero]
  | succ n ih => simp only [symBins, sps, if_true, dot16_addBin, ih]

/-- The value `compute_rhs` adds for whipping label `(row, col)`, `row ≥ col`
    (`reference.rs`: `SPS[row][col] + SPS[col][row]·[row ≠ col]`), equals
    the `multiply_bins` of Rust slot `{col, row}`. -/
theorem slot_eq_whip (ps : Nat → Nat → GF16) (row col n : Nat) :
    dot16 (symBins s ps col row n) =
      sps s ps row col n + (if row ≠ col then sps s ps col row n else 0) := by
  by_cases h : col = row
  · subst h; simp [symBins_diag, GF16.add_zero]
  · have h' : row ≠ col := fun e => h e.symm
    rw [symBins_offdiag s ps col row h n, if_pos h', GF16.add_comm]

-- ============================================================================
-- 3. λ folding into PS column 0
-- ============================================================================

/-- `PS` with `λ[r]` XORed into column 0 (`ps[0][l] ^= lambda[r][l]`). -/
def psLam (ps : Nat → Nat → GF16) (lam : Nat → GF16) : Nat → Nat → GF16 :=
  fun r c => ps r c + (if c = 0 then lam r else 0)

/-- `Λ(s_a) = Σ_{r<n} s_a[r] · λ[r]`. -/
def lamSum (lam : Nat → GF16) (a : Nat) : Nat → GF16
  | 0 => 0
  | n + 1 => lamSum lam a n + ofFin (s a n) * lam n

theorem sps_psLam (ps : Nat → Nat → GF16) (lam : Nat → GF16) (a c n : Nat) :
    sps s (psLam ps lam) a c n = sps s ps a c n + (if c = 0 then lamSum s lam a n else 0) := by
  induction n with
  | zero => by_cases hc : c = 0 <;> simp [sps, lamSum, hc, GF16.add_zero]
  | succ n ih =>
    by_cases hc : c = 0
    · subst hc
      simp only [sps, lamSum, ih, psLam, if_true, GF16.mul_add]
      ac_rfl
    · simp only [sps, ih, psLam, hc, if_false, GF16.add_zero]

/-- **λ folding**: slot `{a, 0}` gains exactly `Λ(s_a)`. -/
theorem lam_fold_slot (ps : Nat → Nat → GF16) (lam : Nat → GF16) (a n : Nat) :
    dot16 (symBins s (psLam ps lam) 0 a n) = dot16 (symBins s ps 0 a n) + lamSum s lam a n := by
  by_cases ha : a = 0
  · subst ha
    rw [symBins_diag, symBins_diag, sps_psLam, if_pos rfl]
  · have h0 : (0 : Nat) ≠ a := fun e => ha e.symm
    rw [symBins_offdiag s _ 0 a h0, symBins_offdiag s _ 0 a h0, sps_psLam, sps_psLam,
      if_neg ha, if_pos rfl, GF16.add_zero]
    ac_rfl

/-- Every slot `{a, c}` with `a, c ≠ 0` is untouched by λ. -/
theorem lam_fold_other (ps : Nat → Nat → GF16) (lam : Nat → GF16) (a c n : Nat)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    dot16 (symBins s (psLam ps lam) a c n) = dot16 (symBins s ps a c n) := by
  by_cases h : a = c
  · subst h
    rw [symBins_diag, symBins_diag, sps_psLam, if_neg ha, GF16.add_zero]
  · rw [symBins_offdiag s _ a c h, symBins_offdiag s _ a c h, sps_psLam, sps_psLam,
      if_neg ha, if_neg hc, GF16.add_zero, GF16.add_zero]

-- ----------------------------------------------------------------------------
-- Streamed SPS slot (not used by main's SPS stage; kept as a statement
-- of the same streaming identity for a symmetric slot)
-- ----------------------------------------------------------------------------

/-- Column `c` entries keyed by `s_a`: `(s_a[r], PS[r][c])` for `r < n`. -/
def colEntries (ps : Nat → Nat → GF16) (a c n : Nat) : List (Fin 16 × GF16) :=
  (List.range n).map fun r => (s a r, ps r c)

theorem wsum_colEntries (ps : Nat → Nat → GF16) (a c n : Nat) :
    wsum (colEntries s ps a c n) = sps s ps a c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [colEntries, List.range_succ, List.map_append, wsum_append] at ih ⊢
    rw [ih]; simp [wsum, sps, GF16.add_zero]

/-- Streamed slot `{A, C}`, `A ≠ C`: bin `v` streams `A`'s group `v`
    (column `C`) and `C`'s group `v` (column `A`); the chain accumulator
    over those bins is `SPS[A][C] + SPS[C][A]`. -/
theorem spsSlot_offdiag (ps : Nat → Nat → GF16) (a c n : Nat) :
    chainAcc (· + ·) (fun s => 2 * s) (fun s => 9 * s) 0
        (fun v => binAt v (colEntries s ps a c n ++ colEntries s ps c a n)) =
      sps s ps a c n + sps s ps c a n := by
  rw [chainAcc_groups, wsum_append, wsum_colEntries, wsum_colEntries]

/-- Streamed slot `{A, A}`: only `A`'s groups (column `A`); result `SPS[A][A]`. -/
theorem spsSlot_diag (ps : Nat → Nat → GF16) (a n : Nat) :
    chainAcc (· + ·) (fun s => 2 * s) (fun s => 9 * s) 0
        (fun v => binAt v (colEntries s ps a a n)) = sps s ps a a n := by
  rw [chainAcc_groups, wsum_colEntries]

end Symmetric

end Mayo
