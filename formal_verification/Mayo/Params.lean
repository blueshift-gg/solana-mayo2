/-
  Mayo.Params — the three MAYO Round 3 parameter sets, mirroring
  `src/params.rs` VERBATIM (same numbers, same order).

  A Rust test parses this file and compares every value below with the
  `const`s in `src/params.rs`, so each table stays a single
  `def … : List Nat := [ … ]` and each scalar a single `def … := <n>`.

  Proved (all by `decide`):
  * each whipping table has `2 · k(k+1)/2` entries, all `< k`, with
    `row ≥ col` for every label;
  * label ↦ `(row, col)` is a bijection onto the unordered pairs
    `{(r, c) | c ≤ r < k}` (every such pair occurs exactly once among the
    `k(k+1)/2` labels), equivalently the slot list `r(r+1)/2 + c` that
    `whip_slots` computes is a permutation of `0 .. KS`;
  * compact public key `16 + o(o+1)/2 · m/2` = 1456 / 2928 / 2986 bytes and
    signature `⌈k·n/2⌉ + salt` = 464 / 239 / 681 bytes; all three public
    keys fit a 4096-byte v1 transaction with ≥ 500 bytes to spare, while
    MAYO-2's (and MAYO-1's) does not fit a 1232-byte legacy transaction;
  * `L = ⌈m/16⌉` = 5 / 4 / 7, expanded-key block sizes, and
    `EXPAND_STEP_VECS = 16 / gcd(m/2, 16)` = 2 / 1 / 8 (whole AES blocks).
-/

namespace Mayo.Params

-- ============================================================================
-- MAYO-1 (`src/params.rs`, `param_set! { mayo1 { … } }`)
-- ============================================================================

def mayo1N := 88
def mayo1M := 80
def mayo1O := 8
def mayo1K := 10
def mayo1Salt := 24
def mayo1Digest := 32

/-- `f(z) = z^80 + x·z^3 + x^2·z^2 + x`. -/
def mayo1FTail : List Nat := [2, 0, 4, 2]

def mayo1WhipPos : List Nat := [
    5,1, 6,4, 8,5, 8,8, 9,2, 8,0, 1,1, 2,0,
    7,2, 9,7, 0,0, 6,1, 6,0, 5,5, 7,1, 3,3,
    3,2, 7,5, 9,4, 4,1, 7,6, 8,2, 4,4, 8,3,
    5,0, 1,0, 5,3, 9,0, 9,9, 8,7, 5,2, 9,8,
    7,0, 5,4, 9,3, 7,4, 6,6, 8,1, 7,7, 4,3,
    4,0, 8,4, 4,2, 9,6, 3,0, 2,1, 6,5, 9,5,
    6,3, 8,6, 3,1, 2,2, 9,1, 6,2, 7,3
]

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
-- MAYO-3 (`src/params.rs`, `param_set! { mayo3 { … } }`)
-- ============================================================================

def mayo3N := 118
def mayo3M := 108
def mayo3O := 10
def mayo3K := 11
def mayo3Salt := 32
def mayo3Digest := 48

/-- `f(z) = z^108 + (x^2 + x + 1)·z^3 + z^2 + x^3`. -/
def mayo3FTail : List Nat := [8, 0, 1, 7]

def mayo3WhipPos : List Nat := [
    5,4, 9,6, 10,8, 8,5, 4,0, 4,3, 2,2, 5,0,
    10,5, 9,8, 7,3, 3,1, 9,1, 1,0, 7,0, 3,2,
    6,2, 10,6, 3,3, 5,1, 10,1, 5,3, 5,5, 10,4,
    9,3, 8,8, 7,7, 6,5, 6,3, 7,4, 8,6, 10,3,
    3,0, 10,10, 7,2, 0,0, 8,1, 6,6, 4,4, 2,0,
    6,0, 10,7, 2,1, 8,0, 8,2, 7,6, 9,2, 5,2,
    9,5, 7,1, 10,2, 8,3, 8,7, 9,9, 8,4, 1,1,
    6,4, 4,2, 6,1, 9,7, 9,4, 7,5, 9,0, 4,1,
    10,0, 10,9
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

/-- `L = ⌈m/16⌉` u64 limbs per m-vec. -/
def limbs (m : Nat) : Nat := (m + 15) / 16

/-- `EXPAND_STEP_VECS = 16 / gcd(M_BYTES, 16)`. -/
def expandStepVecs (m : Nat) : Nat := 16 / Nat.gcd (m / 2) 16

/-- `P1_VECS · M_BYTES` with `v = n − o`. -/
def p1Bytes (n m o : Nat) : Nat := (n - o) * (n - o + 1) / 2 * (m / 2)

/-- `P2_VECS · M_BYTES`. -/
def p2Bytes (n m o : Nat) : Nat := (n - o) * o * (m / 2)

-- ============================================================================
-- Whipping tables
-- ============================================================================

theorem mayo1_whip_length : mayo1WhipPos.length = 2 * ks mayo1K := by decide
theorem mayo2_whip_length : mayo2WhipPos.length = 2 * ks mayo2K := by decide
theorem mayo3_whip_length : mayo3WhipPos.length = 2 * ks mayo3K := by decide +kernel

theorem mayo1_whip_lt_k : ∀ x ∈ mayo1WhipPos, x < mayo1K := by decide
theorem mayo2_whip_lt_k : ∀ x ∈ mayo2WhipPos, x < mayo2K := by decide
theorem mayo3_whip_lt_k : ∀ x ∈ mayo3WhipPos, x < mayo3K := by decide +kernel

theorem mayo1_whip_row_ge_col : ∀ p ∈ pairs mayo1WhipPos, p.2 ≤ p.1 := by decide
theorem mayo2_whip_row_ge_col : ∀ p ∈ pairs mayo2WhipPos, p.2 ≤ p.1 := by decide
theorem mayo3_whip_row_ge_col : ∀ p ∈ pairs mayo3WhipPos, p.2 ≤ p.1 := by decide +kernel

theorem mayo1_pairs_length : (pairs mayo1WhipPos).length = ks mayo1K := by decide
theorem mayo2_pairs_length : (pairs mayo2WhipPos).length = ks mayo2K := by decide
theorem mayo3_pairs_length : (pairs mayo3WhipPos).length = ks mayo3K := by decide +kernel

/-- Every unordered pair `c ≤ r < k` is the `(row, col)` of exactly one label. -/
theorem mayo1_pairs_bijective :
    ∀ r, r < mayo1K → ∀ c, c ≤ r → (pairs mayo1WhipPos).count (r, c) = 1 := by
  decide +kernel

theorem mayo2_pairs_bijective :
    ∀ r, r < mayo2K → ∀ c, c ≤ r → (pairs mayo2WhipPos).count (r, c) = 1 := by
  decide +kernel

theorem mayo3_pairs_bijective :
    ∀ r, r < mayo3K → ∀ c, c ≤ r → (pairs mayo3WhipPos).count (r, c) = 1 := by
  decide +kernel

/-- `whip_slots` is a permutation of `0 .. KS`. -/
theorem mayo1_slots_perm :
    (slots mayo1WhipPos).length = ks mayo1K ∧
    (∀ s ∈ slots mayo1WhipPos, s < ks mayo1K) ∧
    ∀ i, i < ks mayo1K → (slots mayo1WhipPos).count i = 1 := by
  decide +kernel

theorem mayo2_slots_perm :
    (slots mayo2WhipPos).length = ks mayo2K ∧
    (∀ s ∈ slots mayo2WhipPos, s < ks mayo2K) ∧
    ∀ i, i < ks mayo2K → (slots mayo2WhipPos).count i = 1 := by
  decide +kernel

/-- MAYO-3: `KS = 66`, slots are a permutation of `0 .. 66`. -/
theorem mayo3_slots_perm :
    ks mayo3K = 66 ∧
    (slots mayo3WhipPos).length = ks mayo3K ∧
    (∀ s ∈ slots mayo3WhipPos, s < ks mayo3K) ∧
    ∀ i, i < ks mayo3K → (slots mayo3WhipPos).count i = 1 := by
  decide +kernel

-- ============================================================================
-- Sizes
-- ============================================================================

theorem mayo1_cpk : cpkLen mayo1M mayo1O = 1456 := by decide
theorem mayo2_cpk : cpkLen mayo2M mayo2O = 2928 := by decide
theorem mayo1_sig : sigLen mayo1N mayo1K mayo1Salt = 464 := by decide
theorem mayo2_sig : sigLen mayo2N mayo2K mayo2Salt = 239 := by decide

/-- MAYO-3: `cpk = 16 + 55·54 = 2986`. -/
theorem mayo3_cpk : cpkLen mayo3M mayo3O = 2986 ∧ cpkLen mayo3M mayo3O = 16 + 55 * 54 := by decide
/-- MAYO-3: `sig = 649 + 32 = 681`. -/
theorem mayo3_sig : sigLen mayo3N mayo3K mayo3Salt = 681 ∧ (mayo3K * mayo3N + 1) / 2 = 649 := by
  decide

/-- All three compact public keys fit a 4096-byte v1 transaction with ≥ 500
    bytes left for the signature, message and framing. -/
theorem cpk_fits_txv1 :
    cpkLen mayo1M mayo1O + 500 ≤ 4096 ∧ cpkLen mayo2M mayo2O + 500 ≤ 4096 ∧
    cpkLen mayo3M mayo3O + 500 ≤ 4096 := by decide

/-- MAYO-2's compact public key alone exceeds a 1232-byte legacy transaction. -/
theorem mayo2_cpk_exceeds_legacy : 1232 < cpkLen mayo2M mayo2O := by decide

/-- So does MAYO-1's. -/
theorem mayo1_cpk_exceeds_legacy : 1232 < cpkLen mayo1M mayo1O := by decide

/-- The expanded-key block sizes asserted in `params.rs::sizes_match_reference`. -/
theorem epk_block_sizes :
    p1Bytes mayo1N mayo1M mayo1O = 129600 ∧ p2Bytes mayo1N mayo1M mayo1O = 25600 ∧
    p1Bytes mayo2N mayo2M mayo2O = 86432 ∧ p2Bytes mayo2N mayo2M mayo2O = 30368 ∧
    p1Bytes mayo3N mayo3M mayo3O = 317844 ∧ p2Bytes mayo3N mayo3M mayo3O = 58320 := by decide

/-- `L = ⌈m/16⌉` is 5 / 4 / 7; MAYO-1/2 have `m ≡ 0 (mod 16)` (no padding),
    MAYO-3's last lane limb holds `108 − 96 = 12` coefficients (lane bits 0..11). -/
theorem limb_counts :
    limbs mayo1M = 5 ∧ limbs mayo2M = 4 ∧ limbs mayo3M = 7 ∧
    mayo1M % 16 = 0 ∧ mayo2M % 16 = 0 ∧ mayo3M - 64 - 16 * 2 = 12 ∧
    (mayo3M - 1 - 64) % 16 = 11 ∧ (mayo1M - 1 - 64) % 16 = 15 := by decide

/-- `EXPAND_STEP_VECS = 16 / gcd(m/2, 16)` is 2 / 1 / 8, and each step
    (`EXPAND_STEP_VECS · m/2` bytes) is a whole number of AES blocks. -/
theorem expand_step_vecs :
    expandStepVecs mayo1M = 2 ∧ expandStepVecs mayo2M = 1 ∧ expandStepVecs mayo3M = 8 ∧
    expandStepVecs mayo1M * (mayo1M / 2) % 16 = 0 ∧
    expandStepVecs mayo2M * (mayo2M / 2) % 16 = 0 ∧
    expandStepVecs mayo3M * (mayo3M / 2) % 16 = 0 := by decide +kernel

/-- Salt / digest lengths are within the crate-wide maxima (32 / 48). -/
theorem salt_digest_max :
    mayo1Salt ≤ 32 ∧ mayo2Salt ≤ 32 ∧ mayo3Salt ≤ 32 ∧
    mayo1Digest ≤ 48 ∧ mayo2Digest ≤ 48 ∧ mayo3Digest ≤ 48 ∧
    mayo1K ≤ 11 ∧ mayo2K ≤ 11 ∧ mayo3K ≤ 11 := by decide

end Mayo.Params
