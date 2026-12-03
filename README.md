# solana-mayo

Pure-Rust **MAYO signature verification** — **MAYO-1, MAYO-2 and MAYO-3**,
NIST Round 3 — optimised for Solana SBF programs.

- `no_std`, allocation-free, bit-for-bit compatible with the official
  [MAYO-C] Round 3 reference (`eb67d6a`): every NIST KAT vector and 384
  reference-generated signatures verify, and the optimised engine agrees
  with a spec-mirror verifier on the **whole evaluated vector** for valid,
  random and tampered inputs.
- Compact keys go on chain in **one TXv1 transaction** each (SIMD-0385,
  4 096 B), are expanded into a **key account** by resumable instructions,
  and every later signature verifies against that account.
- Signatures verify in **one transaction for MAYO-2 (~670k CU)** and in a
  resumable **verify session** of 2 (MAYO-1) or 3 (MAYO-3) transactions.
- A **Lean 4 bridge** (`formal_verification/`, 171 theorems, core Lean
  only) proves the algebra and bit tricks behind every optimisation, and
  the Rust tests pin the Lean constants to the code.

[MAYO-C]: https://github.com/PQCMayo/MAYO-C

| set    | NIST | n   | m   | o  | k  | compact pk | signature | prepared pk |
|--------|------|-----|-----|----|----|-----------:|----------:|------------:|
| MAYO-1 | L1   | 88  | 80  | 8  | 10 |    1 456 B |     464 B |   156 640 B |
| MAYO-2 | L1   | 86  | 64  | 13 | 5  |    2 928 B |     239 B |   119 712 B |
| MAYO-3 | L3   | 118 | 108 | 10 | 11 |    2 986 B |     681 B |   393 176 B |

## Benchmarks

Measured with Mollusk 0.17 on the demo program (`cargo-build-sbf` 4.5,
SBPF v3, platform-tools v1.57), every instruction under the mainnet
**1.4M CU per-transaction cap**, over the first 10 NIST KAT vectors.

### Verify

| set    | one transaction        | verify session (resumable)                  |
|--------|------------------------|---------------------------------------------|
| MAYO-1 | ✗ (1.56–1.58M)         | **2 txs**: ~1.34M + ~0.24M = 1.57–1.59M     |
| MAYO-2 | **✓ 658k–678k**        | 1 tx: 669k–690k                             |
| MAYO-3 | ✗ (3.94–3.97M)         | **3 txs**: ~1.38M + 1.36M + 1.29M = 4.02–4.05M |

Where the compute goes (one-shot, KAT 0):

| phase                                   | MAYO-1 | MAYO-2 | MAYO-3 |
|-----------------------------------------|-------:|-------:|-------:|
| 2 × SHAKE256 (digest, `t ‖ λ-seed`)      |    20k |    20k |    20k |
| λ: AES-128 keystream + bit-slice         |   283k |   224k |   520k |
| P walk: bins + `multiply_bins` per row   |  1.02M |   356k |  2.91M |
| symmetric SPS slots                      |   222k |    56k |   483k |
| `compute_rhs` + compare                  |    14k |     3k |    19k |

### Key registration

| set    | registration tx (TXv1) | instructions to expand | total CU |
|--------|-----------------------:|-----------------------:|---------:|
| MAYO-1 | 1 831 B                | 10                     |   12.6M  |
| MAYO-2 | 3 303 B                | 7                      |    9.5M  |
| MAYO-3 | 3 361 B                | 23                     |   31.4M  |

Every compact key needs TXv1: none of the registration transactions fit a
legacy 1 232-byte transaction. Verify transactions are 526 B (MAYO-2) to
968 B (MAYO-3).

### Accounts

| set    | key account | rent      | session account | rent (reusable) |
|--------|------------:|----------:|----------------:|----------------:|
| MAYO-1 |   156 672 B | 1.091 SOL |        62 680 B |       0.437 SOL |
| MAYO-2 |   119 744 B | 0.834 SOL |        27 168 B |       0.190 SOL |
| MAYO-3 |   393 208 B | 2.738 SOL |       115 352 B |       0.804 SOL |

## On-chain flow

The demo program (`program/`) shows the intended shape. Instruction data
is `[tag][variant][payload]` (variant 1, 2, 3).

1. **Register — one TXv1 transaction.**
   `SystemProgram::CreateAccount` for the key account (owner = program) +
   `0 Register` with the compact key. The program stores the AES seed,
   bit-slices `P3`, then **expands as much of `P1 ‖ P2` as the
   transaction's compute allows** straight into the account.
2. **Expand.** `1 Expand` (permissionless, no payload) continues from the
   stored cursor, again until compute runs out, and marks the key ready on
   the last step. Each step is one AES-CTR seek, so any split works.
3. **Verify.**
   - `2 Verify` — one transaction (MAYO-2). Scratch is the SBF heap (MAYO-2
     fits the default 32 KiB).
   - `3 VerifyBegin` (session account signs) + `4 VerifyContinue` — a
     session account holds the verify's state; each instruction runs as many
     units (λ, one row of `P`, finish) as its budget allows. The session
     records its key account and the message's SHAKE256 digest and ends
     `accepted` / `rejected`; a consuming program checks all three.

A TXv1 transaction gets **0** loaded-accounts-data budget unless it asks:
set `loaded_accounts_data_size_limit` to cover the key account (and session)
plus the program, or it fails to load. The program binary is ~600 KB.

## Usage

### Host

```rust
use solana_mayo::{Mayo2Pubkey, Mayo2Signature};

let pubkey = Mayo2Pubkey::try_from(&pk_bytes[..])?;
let signature = Mayo2Signature::try_from(&sig_bytes[..])?;
let ok = signature.verify(message, &pubkey); // expands the key, then verifies
```

### Prepared key + workspace (on chain)

```rust
use solana_mayo::{Mayo2PreparedPubkey, Mayo2Signature, Mayo2Workspace};

// The prepared key lives in an account; borrow it zero-copy.
let prepared = Mayo2PreparedPubkey::try_from_slice(&key_account_data[32..])?;
// Scratch: the heap (no allocator in the program) or an account.
let ws = unsafe { Mayo2Workspace::from_ptr(0x3_0000_0000 as *mut u8) };
let ok = Mayo2Signature::try_from_slice(sig)?.verify_with_prepared(msg, prepared, ws);
```

### Resumable verify

```rust
use solana_mayo::{Mayo3Signature, Status};

sig.begin_verify(msg, ws);                       // instruction 1
let status = prepared.verify_step(ws, |unit| {   // instruction 1, 2, 3, …
    remaining_compute_units() > estimated_cost(unit)
});
// Status::Pending → call verify_step again in the next transaction.
```

### Expanding a key in steps

```rust
use solana_mayo::{Mayo1Pubkey, MAYO1_EXPAND_STEPS};

pk.prepare_p3_into(out)?;                                    // cheap
let done = Mayo1Pubkey::expand_steps_while(pk.pk_seed(), out, cursor, || budget_left())?;
cursor += done;                                              // until MAYO1_EXPAND_STEPS
```

`prepare_into` does everything at once (host, or off-chain upload).

## How it is fast

A verify evaluates `P*(s) + L(s)`: for every cell of the upper-triangular
`n × n` public matrix `P` (3 741–7 021 cells of `m` field elements) and
each of the `k` signature vectors, a GF(16) scalar × vector product, then a
`k × k` contraction and a polynomial reduction.

- **Bit-sliced GF(16).** The prepared key stores every m-vec as four 64-bit
  bit-planes (plus 16-bit-lane limbs beyond 64 coefficients). Multiplying
  by `x` / `x⁻¹` — the only scalings `multiply_bins` needs — becomes a
  register rename and one XOR instead of a ~40-op packed-nibble dance.
- **Bins instead of multiplications.** Each cell is XORed into bin
  `s_c[j]` of each column (via a precomputed bin-pointer table), and one
  14-step `multiply_bins` per row and column turns 16 bins into
  `Σ v·bin[v]`. The cell loop is ~16 SBF instructions per cell and column.
- **Symmetric slots, streamed.** `compute_rhs` only ever reads
  `SPS[a][c] + SPS[c][a]`, so the `k²` contraction collapses to `k(k+1)/2`
  slots sharing one bin set. Rows are counting-sorted into the order the
  `multiply_bins` chains consume bins, so each slot streams straight into
  a single register accumulator: no SPS bins are ever stored.
- **Budget-driven resumption.** Key expansion and verify are split into
  units with a caller budget check, so every instruction fills its 1.4M CU
  and no work is repeated.
- **SBF-specific details** that measured better: `sol_memset_` for bin
  resets, bump pointers in the cell walk, `#[inline(never)]` frame
  boundaries against register spills, the two `multiply_bins` chains run
  sequentially (they only meet in bin 1).

## Formal verification (Lean bridge)

`formal_verification/` (Lean 4.15, core only — no Mathlib) follows the same
split as the [`solana-falcon512`] crate: **Lean proves the math each
optimisation rests on; the loops are checked by differential tests against
a spec-mirror reference.**

- `GF16.lean` — the Rust multiply is GF(16) (field laws by `decide`).
- `BitSlice.lean` — the plane and lane formulas for `·x`, `·x⁻¹`; the SWAR
  bit gathers; zero padding is preserved (MAYO-3).
- `MultiplyBins.lean` — the 14-step schedule computes `Σ_v v·bins[v]` for
  all `16¹⁶` inputs, and so does the streamed chain accumulator
  (`chainAcc_eq_schedule`), on 4-, 5- and 7-limb m-vecs.
- `Sps.lean` — binning, its order independence (`fill_perm`), the
  symmetric-slot merge (`spsSlot_offdiag`), and λ folding.
- `Reduction.lean` — `mul_z_mod_f` multiplies by `z` mod `f(z)` for
  m = 64, 80, 108 and their tails.
- `Params.lean` — the three parameter sets, whip tables are bijections onto
  unordered pairs, sizes, and the transaction-size budget (every compact
  key fits a TXv1 transaction, none a legacy one).

The bridge back to Rust:

- `host-tests/tests/lean_bridge.rs` parses the Lean parameter and chain
  definitions and asserts they equal the Rust constants.
- `host-tests/src/reference.rs` is a naive transcription of the spec
  (independent AES and SHAKE crates); `host-tests/tests/differential.rs`
  requires the optimised engine to produce the same `y = P*(s) + L(s)` and
  `t` on KATs, MAYO-C signatures, random signatures and random keys.

```sh
cd formal_verification && lake build   # ~35 s, no sorry / native_decide
```

`bv_decide` proofs also trust `Lean.ofReduceBool` (the SAT certificate is
checked by compiled code); see the header of `Mayo.lean`.

[`solana-falcon512`]: https://github.com/blueshift-gg/solana-falcon512

## Testing

```sh
cargo test --release -p solana-mayo --lib        # GF(16) / layout unit tests
cargo test --release -p host-tests               # KAT, soak, differential, prepared, Lean pins
cargo build-sbf --manifest-path program/Cargo.toml
cargo test --release -p program --test tests -- --nocapture   # Mollusk, prints the CU tables
cargo clippy --workspace --all-targets -- -D warnings
```

`--features cu-trace` on the program logs remaining compute at every verify
phase boundary (the breakdown above). The soak corpus is regenerated from
MAYO-C with `host-tests/gen/` (see its README).

## Compatibility

- **NIST Round 3** MAYO-1 / MAYO-2 / MAYO-3 (MAYO-C `eb67d6a`, whipping
  schedules, hash-derived linear term λ). Round 2 keys and signatures are
  **not** compatible — the parameter sets and verification equation changed.
- MAYO-5 is not supported (its `m = 142` needs a wider bit-sliced layout).
- Verify only. Generate keys and sign with [MAYO-C] or any conforming
  implementation.
- The **prepared key** format (bit-sliced, 8-byte limbs) is specific to
  this crate; the compact key is the interoperability boundary.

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
- A verify session trusts its own state between transactions. It is
  program-owned, bound to its key account, only (re)started with the
  session account's signature, and records the message digest — a consumer
  must check state, key and digest, not just "accepted".

## License

MIT. See [LICENSE](LICENSE).
