-- MAYO-1 / MAYO-2 / MAYO-3 Verify Formal Verification (Lean 4, core only; no Mathlib).
--
-- Lean's scope here is the math: we verify the algebraic and bit-level
-- facts each Rust optimisation in `src/gf16.rs` / `src/verify.rs` rests on,
-- in our concrete setting (GF(16) = F₂[x]/(x⁴+x+1), the bit-sliced u64
-- layout with L = 4, 5 or 7 limbs, the three Round 3 parameter sets).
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
--   2. Bit-slicing: the per-nibble formulas for ·x and ·x⁻¹, their lift to
--      four 64-bit planes at every coefficient, the 16-bit-lane limb
--      rotations (applied to every lane limb 4..L; they keep the within-lane
--      bit index, so MAYO-3's zero padding stays zero), and the SWAR
--      `compress` / `spread` gathers.
--   3. `multiply_bins`: the 14-step schedule (x⁻¹ chain CHAIN_X_INV, then
--      x chain CHAIN_X, run sequentially) computes Σ_v v·bins[v] for all
--      16¹⁶ inputs (linearity + 16 one-hot cases), and therefore —
--      coefficient by coefficient — on whole bit-sliced m-vecs (L = 4, 5, 7;
--      L = 7 also preserves zero padding).
--      The chain-accumulator-from-zero form used by `verify.rs::sps_slot`
--      (`acc = x⁻¹·acc; acc ^= bin_v`, bins never stored) equals the
--      schedule for any XOR-commutative vector type whose scalings fix 0
--      (`chainAcc_eq_schedule`), hence also Σ_v v·bin_v (`chainAcc_correct`,
--      `chainAcc_planes`, `chainAcc_mvec5`, `chainAcc_mvec7`).
--   4. SPS: the binning identity, its order independence (`fill_perm`:
--      `group_rows`' counting sort only permutes the fill), the
--      symmetric-pair merge (one bin set per unordered pair yields
--      SPS[a][c] + SPS[c][a]; `spsSlot_offdiag` for the streamed
--      chain-accumulator form), and λ folding into PS column 0.
--   5. Parameters: all three sets verbatim from `src/params.rs`; whipping tables
--      are bijections onto unordered pairs; key / signature sizes and the
--      Solana transaction-size budget; L = ⌈m/16⌉ and EXPAND_STEP_VECS.
--   6. `mul_z_mod_f`: top-coefficient extraction, the lane carry layouts
--      (planes → limb 4, limb q-1 → limb q), the last-limb mask, the
--      reduction taps, and the full coefficient-level spec for m = 64, 80
--      and 108 with their f(z) tails (MAYO-3 output padding stays zero).

import Mayo.GF16          -- GF(16) on 4-bit values; Rust `mul`; field laws by `decide`
import Mayo.BitSlice      -- Plane / lane formulas for ·x, ·x⁻¹; compress / spread
import Mayo.MultiplyBins  -- 14-step schedule & chain accumulator = Σ v·bins[v] (scalar, L = 4, 5, 7)
import Mayo.Sps           -- Binning, order independence, symmetric-pair SPS, sps_slot, λ folding
import Mayo.Params        -- All three parameter sets verbatim; whip bijections; sizes
import Mayo.Reduction     -- mul_z_mod_f: top extraction, lane carries, mask, taps, full spec
