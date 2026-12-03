# solana-mayo

Pure-Rust **MAYO-2 signature verification** (NIST Round 3, security level
L1), optimised for Solana SBF programs.

- `no_std`, allocation-free, bit-for-bit compatible with the official
  [MAYO-C] Round 3 reference (`eb67d6a`): every NIST KAT vector and 128
  reference-generated signatures verify, and the optimised engine agrees
  with a spec-mirror verifier on the **whole evaluated vector** for valid,
  random and tampered inputs.
- **~435k CU per verify, one transaction**, reading the key straight out
  of its account — **no heap, no scratch account**: the verify's ~21 KiB of
  state lives on the SBF stack.
- The 2 928-byte compact key goes on chain in **one TXv1 transaction**
  (SIMD-0385, 4 096 B) and is expanded into its **key account** by
  resumable, budget-filling instructions.
- A **Lean 4 bridge** (`formal_verification/`, 99 theorems, core Lean only)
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
| verify (`Verify`, one transaction, no heap)  | **426k–449k CU**                  |
| key registration (`Register`, TXv1)          | 3 298 B transaction, 1.37M CU     |
| key expansion (`Register` + 3 × `Expand`)    | 4 instructions, 5.31M CU total    |
| verify transaction                           | 488 B                             |
| key account                                  | 119 744 B, 0.834 SOL rent (refundable on close) |

Where verify's compute goes (KAT 0):

| phase                                                     |   CU |
|-----------------------------------------------------------|-----:|
| 2 × SHAKE256 (digest, `t ‖ λ-seed`)                        |  20k |
| `PS` by streamed groups: 18.7k cell visits + chain overhead | ~247k |
| λ: 172 AES-128 blocks (~645 CU each) + bit-slice           | ~111k |
| 15 symmetric slots by streamed row groups                 |  ~25k |
| AES key schedule, group sort, `compute_rhs`, glue          |  ~24k |

A bit-sliced AES measured ~2× slower than a T-table kernel on SBF: its
S-box circuit does not fit SBF's ten registers.

## On-chain flow

The demo program (`program/`, ~4.2 MB — 3 MiB of AES byte-pair tables
and the 86 per-row walk kernels) shows the intended shape.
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
program (~4.3 MB with the AES tables and per-row kernels), or it fails to load.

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
  a ~40-op packed-nibble dance. The packed → bit-sliced transpose is four
  delta swaps per limb plus a 4×4 lane transpose.
- **Column-major key.** The prepared key is the whole upper triangle of
  `P`, column-major: cell `(r, j)` sits `32·r` bytes past column `j`'s
  start, so the walk keeps one pointer per column and reaches any row with
  a constant offset.
- **Streamed groups instead of bins.** `PS[r][c] = Σ_v v·(Σ cells with
  s_c[j] = v)`. Per column, the key's columns are counting-sorted into the
  order the `multiply_bins` chains consume bin values, with a cursor per
  group that drops columns `< r` as the walk advances; each group's live
  cells stream straight into one register accumulator
  (`acc ← x⁻¹·acc + group`, then the `x` chain). No bins, no per-row
  `multiply_bins`, 11 instructions per cell visit.
- **Symmetric slots, streamed the same way.** `compute_rhs` only ever
  reads `SPS[a][c] + SPS[c][a]`, so the `k²` contraction collapses to 15
  slots, each one bin set (`PS[r][c]` at `s_a[r]`, `PS[r][a]` at
  `s_c[r]`). Grouping `PS`'s rows by `s_a[r]` is the permutation the walk
  already sorted the key's columns by, so the same counting sort fills both
  lists and every slot streams its row groups into one accumulator — no
  bins, no `multiply_bins` anywhere in verify. λ[r] (two AES blocks) is
  derived for its row; `SPS` and λ are never stored.
- **Stack, not heap.** `PS` (13.8 KiB, six frames of 16 rows) and the
  column and row lists (3.4 KiB each) are spread over nested
  `#[inline(never)]` frames, each under SBF's 4 KiB frame cap (checked by
  `cargo build-sbf`).
- **Budget-driven expansion.** Key expansion is split into AES runs with a
  caller budget check, so every instruction fills its 1.4M CU.
- **Hand-scheduled sBPF kernels** (`asm/`, generated by `asm/gen_*.py`,
  assembled by `build.rs` with the platform-tools `clang` on the Solana
  target only; host builds use the Rust versions they are generated from):
  - `ps_col` — the streamed-group accumulator, one loop per group with the
    accumulator registers renamed per group (LLVM rotated them with a `mov`
    per limb per cell), generated **once per row** (86 kernels, dispatched
    through a table): each does all 5 columns with the row offset `32·r`
    as a load immediate, steps the cursors column `r` leaves (offsets
    precomputed by the sort), and joins the `x⁻¹` and `x` chains in
    registers (the `x` chain starts from `x⁻⁷·A`, so nothing is parked in
    memory);
  - `aes128` — **byte-pair** T-tables: each column's byte pairs `0‖1` and
    `2‖3` are kept as 16-bit indices shifted left by 4 (a form linear over
    XOR), so one `ldxw` indexes a 65 536-entry table whose 16-byte entry
    holds both bytes' contributions, already in that form, for their two
    output columns: two bytes per `ldxw, add, ldxdw, xor, ldxdw, xor`. The
    3 MiB of tables are computed by `build.rs` and `.incbin`ed. ~600
    instructions per block (one-byte tables: ~800; LLVM: ~1 290);
  - `sps_slot` — one kernel per symmetric slot `{a, c}`, streaming `PS`
    row groups with the column offsets `32a` / `32c` as load immediates.

## Formal verification (Lean bridge)

`formal_verification/` (Lean 4.15, core only — no Mathlib) follows the same
split as the [`solana-falcon512`] crate: **Lean proves the math each
optimisation rests on; the loops are checked by differential tests against
a spec-mirror reference.**

- `GF16.lean` — the Rust multiply is GF(16) (field laws by `decide`).
- `BitSlice.lean` — the plane formulas for `·x`, `·x⁻¹`; the delta-swap
  transpose behind packed → bit-sliced.
- `MultiplyBins.lean` — the 14-step schedule computes `Σ_v v·bins[v]` for
  all `16¹⁶` inputs, and so does the streamed chain accumulator `ps_col`
  uses (`chainAcc_eq_schedule`).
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

The sBPF kernels in `asm/` (`aes128`, `ps_col`, `sps_slot`) are
outside the Lean bridge: it covers the schedule, the
streamed chain accumulator (`psCol_correct`) and the transpose
(`toBitsliced_getLsbD`) in the Rust forms the kernels are generated from,
not the assembly. They are checked on chain instead: registration must reproduce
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
