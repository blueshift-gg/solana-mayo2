# solana-mayo

Pure-Rust **MAYO-2 signature verification** (NIST Round 3, security level
L1), optimised for Solana SBF programs.

- `no_std`, allocation-free, bit-for-bit compatible with the official
  [MAYO-C] Round 3 reference (`eb67d6a`): every NIST KAT vector and 128
  reference-generated signatures verify, and the optimised engine agrees
  with a spec-mirror verifier on the **whole evaluated vector** for valid,
  random and tampered inputs.
- **~650k CU per verify, one transaction**, reading the key straight out
  of its account — **no heap, no scratch account**: the verify's ~14 KiB of
  state lives on the SBF stack.
- The 2 928-byte compact key goes on chain in **one TXv1 transaction**
  (SIMD-0385, 4 096 B) and is expanded into its **key account** by
  resumable, budget-filling instructions.
- A **Lean 4 bridge** (`formal_verification/`, 97 theorems, core Lean only)
  proves the algebra and bit tricks behind every optimisation, and the Rust
  tests pin the Lean constants to the code.

MAYO-1 and MAYO-3 are on the `mayo-1-2-3` branch: they work, but their
verifies need 2 and 3 transactions on Solana.

[MAYO-C]: https://github.com/PQCMayo/MAYO-C

| n  | m  | o  | k | compact pk | signature | prepared pk |
|----|----|----|---|-----------:|----------:|------------:|
| 86 | 64 | 13 | 5 |    2 928 B |     239 B |   119 712 B |

## Benchmarks

Measured with Mollusk 0.17 on the demo program (`cargo-build-sbf` 4.5,
SBPF v3, platform-tools v1.57), every instruction under the mainnet
**1.4M CU per-transaction cap**, over the first 10 NIST KAT vectors.

| operation                                   | cost                              |
|---------------------------------------------|-----------------------------------|
| verify (`Verify`, one transaction, no heap)  | **639k–660k CU**                  |
| key registration (`Register`, TXv1)          | 3 298 B transaction, 1.37M CU     |
| key expansion (`Register` + 6 × `Expand`)    | 7 instructions, 9.07M CU total    |
| verify transaction                           | 488 B                             |
| key account                                  | 119 744 B, 0.834 SOL rent (refundable on close) |

Where verify's compute goes (KAT 0):

| phase                                                        |   CU |
|--------------------------------------------------------------|-----:|
| 2 × SHAKE256 (digest, `t ‖ λ-seed`)                           |  20k |
| P walk: bins, `multiply_bins`, λ (172 AES blocks), SPS fan    | 617k |
| `compute_rhs` + compare                                       |   2k |

λ alone is ~200k of the walk: AES-128 is ~1.1k CU per block on SBF even
hand-scheduled (a bit-sliced AES measured ~2× slower: its S-box circuit
does not fit SBF's ten registers).

## On-chain flow

The demo program (`program/`, ~130 KB) shows the intended shape.
Instruction data is `[tag][payload]`.

1. **Register — one TXv1 transaction.** `SystemProgram::CreateAccount` for
   the key account (owner = program) + `0 Register` with the compact key.
   The program stores the AES seed, bit-slices `P3`, then **expands as much
   of `P1 ‖ P2` as the transaction's compute allows** into the account.
2. **Expand.** `1 Expand` (permissionless, no payload) continues from the
   stored cursor until compute runs out, and marks the key ready on the
   last step. Each step is one AES-CTR seek, so any split works.
3. **Verify.** `2 Verify` with `signature ‖ message`. The prepared key is
   borrowed from the account in place; nothing touches the heap, so it
   coexists with any allocator (e.g. pinocchio's).

A TXv1 transaction gets **0** loaded-accounts-data budget unless it asks:
set `loaded_accounts_data_size_limit` to cover the key account plus the
program, or it fails to load.

## Usage

### Host

```rust
use solana_mayo::{Mayo2Pubkey, Mayo2Signature};

let pubkey = Mayo2Pubkey::try_from(&pk_bytes[..])?;
let signature = Mayo2Signature::try_from(&sig_bytes[..])?;
let ok = signature.verify(message, &pubkey); // expands the key, then verifies
```

### Prepared key (on chain)

```rust
use solana_mayo::{Mayo2PreparedPubkey, Mayo2Signature};

// The prepared key lives in an account; borrow it zero-copy (8-aligned).
let prepared = Mayo2PreparedPubkey::try_from_slice(&key_account_data[32..])?;
let ok = Mayo2Signature::try_from_slice(sig)?.verify_with_prepared(msg, prepared);
```

### Expanding a key in steps

```rust
use solana_mayo::{Mayo2Pubkey, MAYO2_EXPAND_STEPS};

pk.prepare_p3_into(out)?;                                    // cheap
let done = Mayo2Pubkey::expand_steps_while(pk.pk_seed(), out, cursor, || budget_left())?;
cursor += done;                                              // until MAYO2_EXPAND_STEPS
```

`prepare_into` does everything at once (host, or off-chain upload).

## How it is fast

A verify evaluates `P*(s) + L(s)`: for each of the 3 741 cells of the
upper-triangular `86 × 86` public matrix `P` (64 field elements each) and
each of the 5 signature vectors, a GF(16) scalar × vector product, then a
`5 × 5` contraction and a polynomial reduction.

- **Bit-sliced GF(16).** The prepared key stores every m-vec as four 64-bit
  bit-planes. Multiplying by `x` / `x⁻¹` — the only scalings
  `multiply_bins` needs — becomes a register rename and one XOR instead of
  a ~40-op packed-nibble dance.
- **Bins instead of multiplications.** Each cell is XORed into bin
  `s_c[j]` of each column (via a precomputed bin-pointer table), and one
  14-step `multiply_bins` per row and column turns 16 bins into
  `Σ v·bin[v]`.
- **Symmetric slots, nothing stored.** `compute_rhs` only ever reads
  `SPS[a][c] + SPS[c][a]`, so the `k²` contraction collapses to 15 slots
  sharing one bin set, and each row's `PS` fans straight into them. λ[r]
  (two AES blocks) is derived for its row. Neither `PS`, `SPS` nor λ is
  ever materialised.
- **Stack, not heap.** The remaining state — 15 slot bin sets (7.5 KiB),
  the bin-pointer table (3.4 KiB) and one row's bins (2.5 KiB) — is spread
  over five nested `#[inline(never)]` frames, each under SBF's 4 KiB frame
  cap (checked by `cargo build-sbf`), zeroed in place with `sol_memset_`.
- **Budget-driven expansion.** Key expansion is split into AES runs with a
  caller budget check, so every instruction fills its 1.4M CU.
- **Hand-scheduled sBPF kernels** (`asm/`, generated by `asm/gen_*.py`,
  assembled by `build.rs` with the platform-tools `clang` on the Solana
  target only): the AES-128 block (T-tables in its own `.rodata`, state in
  two alternating register sets, ~1 000 instructions vs ~1 290 from LLVM)
  and `multiply_bins` (plane registers renamed instead of moved, 143 vs
  186). Host builds use the Rust versions, which the kernels are generated
  from. −35k CU per verify.
- **SBF-specific details** that measured better: `sol_memset_` for bin
  resets, bump pointers in the cell walk, `#[inline(never)]` frame
  boundaries against register spills, and the two `multiply_bins` chains run
  sequentially (they only meet in bin 1).

## Formal verification (Lean bridge)

`formal_verification/` (Lean 4.15, core only — no Mathlib) follows the same
split as the [`solana-falcon512`] crate: **Lean proves the math each
optimisation rests on; the loops are checked by differential tests against
a spec-mirror reference.**

- `GF16.lean` — the Rust multiply is GF(16) (field laws by `decide`).
- `BitSlice.lean` — the plane formulas for `·x`, `·x⁻¹`; the SWAR bit
  gathers behind the packed ↔ bit-sliced transpose.
- `MultiplyBins.lean` — the 14-step schedule computes `Σ_v v·bins[v]` for
  all `16¹⁶` inputs.
- `Sps.lean` — binning and its order independence (`fill_perm`), the
  symmetric-slot merge (`symBins_offdiag`, `symBins_diag`), and λ folding
  (`lam_fold_slot`).
- `Reduction.lean` — `mul_z_mod_f` multiplies by `z` mod `f(z)`.
- `Params.lean` — the parameter set, the whip table is a bijection onto
  unordered pairs, sizes, and the transaction budget (the compact key fits
  a TXv1 transaction but not a legacy one).

The bridge back to Rust:

- `host-tests/tests/lean_bridge.rs` parses the Lean parameter and chain
  definitions and asserts they equal the Rust constants.
- `host-tests/src/reference.rs` is a naive transcription of the spec
  (independent AES and SHAKE crates); `host-tests/tests/differential.rs`
  requires the optimised engine to produce the same `y = P*(s) + L(s)` and
  `t` on KATs, MAYO-C signatures, random signatures and random keys.

```sh
cd formal_verification && lake build   # ~30 s, no sorry / native_decide
```

`bv_decide` proofs also trust `Lean.ofReduceBool` (the SAT certificate is
checked by compiled code); see the header of `Mayo.lean`.

The sBPF kernels in `asm/` are outside the Lean bridge (it covers the
`multiply_bins` schedule and the Rust code they are generated from, not the
assembly). They are checked on chain instead: registration must reproduce
the host-expanded key byte for byte (7 300 AES blocks), and every NIST KAT
and all 128 MAYO-C soak signatures must verify — with a single flipped
signature bit rejected each time (`program/tests/tests.rs`).

[`solana-falcon512`]: https://github.com/blueshift-gg/solana-falcon512

## Testing

```sh
cargo test --release -p solana-mayo --lib        # GF(16) / layout unit tests
cargo test --release -p host-tests               # KAT, soak, differential, prepared, Lean pins
cargo build-sbf --manifest-path program/Cargo.toml
cargo test --release -p program --test tests -- --nocapture   # Mollusk, prints the CU numbers
cargo clippy --workspace --all-targets -- -D warnings
```

`--features cu-trace` on the program logs remaining compute at every verify
phase boundary (the breakdown above). The soak corpus is regenerated from
MAYO-C with `host-tests/gen/` (see its README).

## Compatibility

- **NIST Round 3** MAYO-2 (MAYO-C `eb67d6a`: whipping schedule,
  hash-derived linear term λ). Round 2 keys and signatures are **not**
  compatible — the parameters and verification equation changed.
- Verify only. Generate keys and sign with [MAYO-C] or any conforming
  implementation.
- The **prepared key** format (bit-sliced planes) is specific to this
  crate; the compact key is the interoperability boundary.

## Security notes

- **Not audited.** Use at your own risk for protecting anything of value.
- Verification operates on **public data only** (signature, key, message)
  and is deliberately **not** constant-time — table-driven AES and
  data-dependent bin addresses leak nothing secret here.
- A compact key that parses is not proof that anyone holds its secret key;
  bind keys to identities with a signature challenge if that matters.
- MAYO signatures are randomised (salted): never deduplicate by signature.
- No built-in domain separation: put a protocol tag in the message if one
  key signs for several purposes.

## License

MIT. See [LICENSE](LICENSE).
