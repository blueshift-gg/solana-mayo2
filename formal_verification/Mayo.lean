-- MAYO-2 Verify Formal Verification (Lean 4, core only; no Mathlib).
--
-- Lean's scope here is the math: we verify the algebraic and bit-level
-- facts each Rust optimisation in `src/gf16.rs` / `src/verify.rs` rests on,
-- in our concrete setting (GF(16) = F₂[x]/(x⁴+x+1), the bit-sliced u64
-- layout of four u64 planes (m = 64, L = 4), the MAYO-2 Round 3 parameters).
-- Loop-level composition — that `walk_row` visits every cell of the
-- upper-triangular P exactly once with the right bin pointers, that the
-- Horner loop in `finish` walks the whipping labels in order, that
-- AES / SHAKE / nibble decoding are right — is checked operationally by
-- the Rust differential tests (`host-tests/tests/differential.rs`) against
-- the spec-mirror reference verifier (`host-tests/src/reference.rs`),
-- which compares the whole evaluated vector P*(s) + L(s), plus the KAT
-- and soak tests. That division is intentional: Lean checks the math of
-- each optimisation; the Rust loops are checked by composition tests on
-- real inputs.
--
-- Every theorem is fully proved by `decide` (kernel evaluation), `bv_decide`
-- (SAT bit-blasting, cadical), `omega`, `simp`, or induction: no proof holes,
-- no `native_decide`. Trust base: `decide` / `omega` / `simp` proofs use only
-- the standard axioms (`propext`, `Quot.sound`, sometimes `Classical.choice`);
-- `bv_decide` proofs additionally use `Lean.ofReduceBool`, because the
-- SAT solver's LRAT certificate is checked by compiled (not kernel) code.
-- `#print axioms` on any theorem shows which applies.
--
-- What Lean covers:
--   1. GF(16): the Rust `mul` bit trick is a field multiplication
--      (commutative, associative, distributive, unit 1, inverses,
--      x⁻¹ = 9) and agrees with the reference bit-serial multiply.
--   2. Bit-slicing: the per-nibble formulas for ·x and ·x⁻¹ and their lift
--      to the four 64-bit planes at every coefficient (lane-wise
--      independence), and the SWAR `compress` / `spread` gathers.
--   3. `multiply_bins`: the 14-step schedule (x⁻¹ chain CHAIN_X_INV, then
--      x chain CHAIN_X, run sequentially) computes Σ_v v·bins[v] for all
--      16¹⁶ inputs (linearity + 16 one-hot cases), and therefore —
--      coefficient by coefficient — on whole bit-sliced m-vecs.
--      The chain-accumulator-from-zero form (`acc = x⁻¹·acc; acc ^= bin_v`,
--      bins never stored — the streamed-SPS engine on the `mayo-1-2-3`
--      branch; main's stack engine stores the bins instead) equals the
--      schedule for any XOR-commutative vector type whose scalings fix 0
--      (`chainAcc_eq_schedule`), hence also Σ_v v·bin_v (`chainAcc_correct`,
--      `chainAcc_planes`).
--   4. SPS: the binning identity and its order independence (`fill_perm`),
--      the symmetric-pair merge main's `verify.rs` uses (one bin set per
--      unordered pair yields SPS[a][c] + SPS[c][a]: `symBins_offdiag`,
--      `symBins_diag`; `spsSlot_offdiag` for the streamed form), and λ
--      folding into PS column 0 (`lam_fold_slot`).
--   5. Parameters: MAYO-2 verbatim from `src/params.rs`; the whipping table
--      is a bijection onto unordered pairs; key / signature sizes and the
--      Solana transaction-size budget.
--   6. `mul_z_mod_f`: top-coefficient extraction (bit 63 of each plane), the
--      plane shift, the reduction taps, and the full coefficient-level spec
--      for f(z) = z^64 + x³z³ + xz² + x³.

import Mayo.GF16          -- GF(16) on 4-bit values; Rust `mul`; field laws by `decide`
import Mayo.BitSlice      -- Plane formulas for ·x, ·x⁻¹; compress / spread
import Mayo.MultiplyBins  -- 14-step schedule & chain accumulator = Σ v·bins[v] (scalar, planes)
import Mayo.Sps           -- Binning, order independence, symmetric-pair SPS, sps_slot, λ folding
import Mayo.Params        -- MAYO-2 parameters verbatim; whip bijection; sizes
import Mayo.Reduction     -- mul_z_mod_f: top extraction, shift, taps, full spec
