/-
  Mayo.Params — the MAYO-2 Round 3 parameter set, mirroring
  `src/params.rs` VERBATIM (same numbers, same order).

  A Rust test parses this file and compares every value below with the
  `const`s in `src/params.rs`, so the tables stay single
  `def … : List Nat := [ … ]` and each scalar a single `def … := <n>`.

  Proved (all by `decide`):
  * the whipping table has `2 · k(k+1)/2 = 30` entries, all `< k`, with
    `row ≥ col` for every label;
  * label ↦ `(row, col)` is a bijection onto the unordered pairs
    `{(r, c) | c ≤ r < k}` (every such pair occurs exactly once among the
    15 labels), equivalently the slot list `r(r+1)/2 + c` that
    `whip_slots` computes is a permutation of `0 .. 15`;
  * compact public key `16 + o(o+1)/2 · m/2 = 2928` bytes, signature
    `⌈k·n/2⌉ + 24 = 239` bytes; the public key fits a 4096-byte v1
    transaction with ≥ 500 bytes to spare but not a 1232-byte legacy one;
  * `m = 64` is exactly four u64 planes, and the expanded-key block sizes.
-/

namespace Mayo.Params

-- ============================================================================
-- MAYO-2 (`src/params.rs`, `param_set! { mayo2 { … } }`)
-- ============================================================================

def mayo2N := 86
def mayo2M := 64
def mayo2O := 13
def mayo2K := 5
def mayo2Salt := 24
def mayo2Digest := 32

/-- `f(z) = z^64 + x^3·z^3 + x·z^2 + x^3`. -/
def mayo2FTail : List Nat := [8, 0, 2, 8]

def mayo2WhipPos : List Nat := [
    1,1, 3,2, 4,1, 2,0, 3,0, 4,2, 4,0, 4,4,
    2,2, 4,3, 3,1, 0,0, 3,3, 1,0, 2,1
]

-- ============================================================================
-- Derived quantities (the `const` formulas of `param_set!`)
-- ============================================================================

/-- `KS = k(k+1)/2`: labels / symmetric SPS slots. -/
def ks (k : Nat) : Nat := k * (k + 1) / 2

/-- `WHIP_POS` as `(row, col)` per label: `[2l], [2l+1]`. -/
def pairs : List Nat → List (Nat × Nat)
  | r :: c :: rest => (r, c) :: pairs rest
  | _ => []

/-- `whip_slots`: label ↦ triangular index `r(r+1)/2 + c`. -/
def slots (w : List Nat) : List Nat := (pairs w).map fun p => p.1 * (p.1 + 1) / 2 + p.2

/-- `PUBKEY_LEN = PK_SEED_BYTES + P3_VECS · M_BYTES`. -/
def cpkLen (m o : Nat) : Nat := 16 + o * (o + 1) / 2 * (m / 2)

/-- `SIGNATURE_LEN = ⌈k·n/2⌉ + SALT_BYTES`. -/
def sigLen (n k salt : Nat) : Nat := (k * n + 1) / 2 + salt

/-- `P1_VECS · M_BYTES` with `v = n − o`. -/
def p1Bytes (n m o : Nat) : Nat := (n - o) * (n - o + 1) / 2 * (m / 2)

/-- `P2_VECS · M_BYTES`. -/
def p2Bytes (n m o : Nat) : Nat := (n - o) * o * (m / 2)

-- ============================================================================
-- Whipping table
-- ============================================================================

theorem mayo2_whip_length : mayo2WhipPos.length = 2 * ks mayo2K := by decide

theorem mayo2_whip_lt_k : ∀ x ∈ mayo2WhipPos, x < mayo2K := by decide

theorem mayo2_whip_row_ge_col : ∀ p ∈ pairs mayo2WhipPos, p.2 ≤ p.1 := by decide

theorem mayo2_pairs_length : (pairs mayo2WhipPos).length = ks mayo2K := by decide

/-- Every unordered pair `c ≤ r < k` is the `(row, col)` of exactly one label. -/
theorem mayo2_pairs_bijective :
    ∀ r, r < mayo2K → ∀ c, c ≤ r → (pairs mayo2WhipPos).count (r, c) = 1 := by
  decide +kernel

/-- `whip_slots` is a permutation of `0 .. KS` (`KS = 15`). -/
theorem mayo2_slots_perm :
    ks mayo2K = 15 ∧
    (slots mayo2WhipPos).length = ks mayo2K ∧
    (∀ s ∈ slots mayo2WhipPos, s < ks mayo2K) ∧
    ∀ i, i < ks mayo2K → (slots mayo2WhipPos).count i = 1 := by
  decide +kernel

-- ============================================================================
-- Sizes
-- ============================================================================

theorem mayo2_cpk : cpkLen mayo2M mayo2O = 2928 := by decide
theorem mayo2_sig : sigLen mayo2N mayo2K mayo2Salt = 239 := by decide

/-- The compact public key fits a 4096-byte v1 transaction with ≥ 500 bytes
    left for the signature, message and framing. -/
theorem cpk_fits_txv1 : cpkLen mayo2M mayo2O + 500 ≤ 4096 := by decide

/-- …but alone exceeds a 1232-byte legacy transaction. -/
theorem mayo2_cpk_exceeds_legacy : 1232 < cpkLen mayo2M mayo2O := by decide

/-- The expanded-key block sizes asserted in `params.rs::sizes_match_reference`. -/
theorem epk_block_sizes :
    p1Bytes mayo2N mayo2M mayo2O = 86432 ∧ p2Bytes mayo2N mayo2M mayo2O = 30368 := by decide

/-- `m = 64`: exactly four u64 planes (`L = 4`), no padding nibbles; one
    m-vec is 32 bytes = two whole AES blocks. -/
theorem limb_count : mayo2M = 64 ∧ mayo2M / 16 = 4 ∧ mayo2M % 16 = 0 ∧ (mayo2M / 2) % 16 = 0 := by
  decide

end Mayo.Params
