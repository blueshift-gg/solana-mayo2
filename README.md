# Solana MAYO-2

[![CI](https://github.com/blueshift-gg/solana-mayo2/actions/workflows/ci.yml/badge.svg)](https://github.com/blueshift-gg/solana-mayo2/actions/workflows/ci.yml)
[![Crates.io](https://img.shields.io/crates/v/solana-mayo2.svg)](https://crates.io/crates/solana-mayo2)
[![docs.rs](https://docs.rs/solana-mayo2/badge.svg)](https://docs.rs/solana-mayo2)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://github.com/blueshift-gg/solana-mayo2/blob/master/LICENSE)

A `no_std`, allocation-free, SVM-optimized **MAYO-2 post-quantum signature
verification** library (NIST Round 3, verify-only).

## Features

- **no_std, allocation-free, no heap**; only dependency is the shared
  [`solana-shake`](https://crates.io/crates/solana-shake) primitive.
  The verify's ~21 KiB of state lives on the SBF stack.
- **~421k–449k CU per verify, one transaction**, measured via Mollusk SVM,
  reading the expanded key **zero-copy** out of its account.
- **One-transaction key registration**: the 2 928-byte compact key fits a
  **TXv1** transaction (SIMD-0385, 4 096 B), and is expanded into its key
  account by resumable, budget-filling instructions (5 in total).
- **Zero-copy borrow APIs** (`from_ref`, `try_from_slice`): verify straight
  from instruction / account data, no memcpy.
- Bit-for-bit compatible with the official [MAYO-C] Round 3 reference:
  every **NIST KAT** vector and 128 MAYO-C signatures verify on chain, and
  the optimised engine matches a spec-mirror verifier on the whole
  evaluated vector.
- A **Lean 4 bridge** (99 theorems, core Lean only) proves the algebra and
  bit tricks every optimisation rests on.

[MAYO-C]: https://github.com/PQCMayo/MAYO-C

| n  | m  | o  | k | compact pk | signature | prepared pk |
|----|----|----|---|-----------:|----------:|------------:|
| 86 | 64 | 13 | 5 |    2 928 B |     239 B |   119 712 B |

## Usage

Add this to your `Cargo.toml`:

```toml
[dependencies]
solana-mayo2 = "0.0.1"
```

### Runtime pubkey (host)

```rust
use solana_mayo2::{Mayo2Pubkey, Mayo2Signature};

let pubkey = Mayo2Pubkey::try_from(&pk_bytes[..])?;
let signature = Mayo2Signature::try_from(&sig_bytes[..])?;
let ok = signature.verify(message, &pubkey); // expands the key, then verifies
```

`verify` expands the key on every call (≈ 7 300 AES blocks into a 120 KB
heap buffer), so it is host-only (compiled out on SBF). On chain, use a
prepared key.

### Prepared pubkey in an account (on chain)

The prepared key (119 712 bytes) is too big for an instruction, so it lives
in a **key account**, written once at registration and borrowed in place on
every verify:

```rust
use solana_mayo2::{Mayo2PreparedPubkey, Mayo2Signature};

// Borrow the prepared key straight out of account data — no copy, no heap.
// `try_from_slice` checks length and 8-byte alignment.
let prepared = Mayo2PreparedPubkey::try_from_slice(&key_account_data[32..])?;
let signature = Mayo2Signature::try_from_slice(sig_bytes)?;
let ok = signature.verify_with_prepared(message, prepared);
```

### Expanding a key in steps

Expansion (~5.5M CU) exceeds one transaction, so it is split into
independent steps (AES-CTR seeks) and can resume from any cursor:

```rust
use solana_mayo2::{Mayo2Pubkey, MAYO2_EXPAND_STEPS};

pk.prepare_p3_into(out)?;                       // cheap: bit-slice P3
let done = Mayo2Pubkey::expand_steps_while(pk.pk_seed(), out, cursor, || budget_left())?;
cursor += done;                                 // until MAYO2_EXPAND_STEPS
```

For an account that grows by what an instruction can allocate (10 KiB),
`prepare_prefix_into` fills exactly the bytes each step added, so the key is
complete when the account reaches full length and never before:

```rust
// `prefix` is the prepared key's first `prefix.len()` bytes; `from` is the
// length the previous step left (0 the first time).
pk.prepare_prefix_into(prefix, from)?;
```

When the key is assembled from pieces computed elsewhere (a verifier
program that returns 1,024 bytes at a time to the program that owns the
account), `prepare_range_into` fills a buffer of its own with any range of
whole cells:

```rust
// Bytes `from..from + piece.len()` of the prepared key; `piece` is 8-byte aligned.
pk.prepare_range_into(from, &mut piece)?;
```

A piece is part of a column, so each of its cells is its own seek in the
row-major keystream: about 57k CU per 1,024 bytes against 47k in keystream
order (6.69M CU for the whole key in 117 pieces, 5.49M in order).

`prepare_into` does everything at once (host, or an off-chain upload).

### On-chain flow

The demo program (`program/`) shows the intended shape. Instruction data is
`[tag][payload]`:

1. **Register — one TXv1 transaction.** `SystemProgram::CreateAccount` for
   the key account (owner = program) + `0 Register` with the compact key.
   The program stores the AES seed, bit-slices `P3`, then expands as much
   of `P1 ‖ P2` as the transaction's compute allows.
2. **Expand.** `1 Expand` (permissionless, no payload) continues from the
   stored cursor until compute runs out, and marks the key ready on the
   last step.
3. **Verify.** `2 Verify` with `signature ‖ message`, refused until the key
   is ready. Nothing touches the heap, so it coexists with any allocator.

## Compatibility

| Variant                                   | Supported |
| ----------------------------------------- | --------- |
| MAYO-2, NIST Round 3 (MAYO-C `eb67d6a`)   | ✅        |
| MAYO-1 / MAYO-3                           | ❌ (work, but need 2–3 transactions per verify; kept on the `mayo-1-2-3` branch) |
| MAYO Round 1 / 2                          | ❌ (parameters and verification equation changed) |
| Sign / keygen                             | ❌ (verify only — generate keys and sign with [MAYO-C]) |

### Prepared pubkey: a blockchain-specific optimisation

A standard MAYO verifier expands the compact key (an AES-128-CTR stream
for `P1 ‖ P2`) on every verify. On chain that is ~5.5M CU, far over the
1.4M transaction cap — so the expansion is done **once**, into the key
account, and every verify reads the result. The prepared form also:

1. **Bit-slices** every 64-coefficient m-vec into four 64-bit planes, so
   scaling by `x` / `x⁻¹` is a register rename and one XOR.
2. Stores the whole upper triangle of `P = [P1 P2; 0 P3]` **column-major**,
   so a row is a constant offset from each column's pointer.

The prepared format is **specific to this crate** (and to its version — see
[footguns](#common-footguns)); the 2 928-byte compact key is the
interoperability boundary.

## Benchmarks

Measured via Mollusk SVM on the demo program (`cargo-build-sbf` 4.5,
platform-tools v1.57, SBPF v0 and v3 identical):

| Path                                            | Cost                                   |
| ----------------------------------------------- | -------------------------------------- |
| `verify_with_prepared` (one transaction)        | **~421k–449k CU** (270 on-chain verifies) |
| Register (`Register`, TXv1)                     | 3 298 B transaction, ~1.38M CU         |
| Key expansion (`Register` + 3 × `Expand`)       | 4 instructions, 5.52M CU total         |
| Verify transaction                              | 488 B + message                        |
| Key account                                     | 119 744 B, ~0.834 SOL rent (refundable on close) |
| Program                                         | ~270 KB                                |

Verify cost depends on the message length only through `SHAKE256(message)`
(~10k CU per 136-byte block); everything else is fixed.
`set_compute_unit_limit(500_000)` covers messages up to 407 bytes.

Where verify's compute goes (KAT 0):

| Phase                                                        |    CU |
| ------------------------------------------------------------ | ----: |
| 2 × SHAKE256 (digest, `t ‖ λ-seed`)                           |   20k |
| `PS` by streamed groups: 18.7k cell visits + chain overhead  | ~242k |
| λ: 172 AES-128 blocks (~675 CU each) + bit-slice             | ~115k |
| 15 symmetric slots by streamed row groups                    |  ~25k |
| AES key schedule, group sort, `compute_rhs`, glue            |  ~24k |

### Optimisation journey

`verify_with_prepared` started as a faithful Round 3 port. Milestones:

| Stage                                                                   | Verify       | Expansion   |
| ----------------------------------------------------------------------- | ------------ | ----------- |
| Round 3 port, bit-sliced GF(16), heap workspace                         | 658k–678k    | 7 ixs       |
| No heap: state across nested stack frames, zero-copy key                | 674k–695k    | 7 ixs       |
| Hand-scheduled sBPF AES and `multiply_bins`                             | 639k–660k    | 7 ixs       |
| **Streamed groups** (no bins): key columns sorted by chain position     | 530k–553k    | 6 ixs       |
| AES state as pre-scaled 16-bit lanes (lookup = 4 instructions)          | 514k–537k    | 5 ixs       |
| SPS fan as an sBPF kernel                                               | 500k–523k    | 5 ixs       |
| Column-major key, **one kernel per row** (row offset as an immediate)   | 483k–505k    | 5 ixs       |
| **Streamed symmetric slots** (no bins, no `multiply_bins` in verify)    | 475k–498k    | 5 ixs       |
| Tighter sort, fused 5-column row kernels, chains joined in registers    | 461k–483k    | 5 ixs       |
| Row kernels loop over the 5 columns (program 1 MB → 350 KB)             | 464k–486k    | 5 ixs       |
| One Horner chain; the first cell loads the accumulator                  | 458k–480k    | 5 ixs       |
| 43 row-offset kernels, column pointers moved once (→ 270 KB)            | 461k–484k    | 5 ixs       |
| λ by counter-mode caching (rounds 0–2 shared by all 172 blocks)         | 426k–449k    | 5 ixs       |
| Expansion by the same cache, rebuilt every 256 keystream blocks         | **426k–449k** | **4 ixs**  |

Findings, all **measured** on SBF:

- **LLVM's BPF backend is the wall in accumulator loops.** XOR's
  two-address form ties the result to the loaded register, so LLVM emits a
  `mov` per limb per cell. The streamed-group walk written in Rust was
  **+136k**; the same loop as a generated sBPF kernel with renamed
  registers was **−70k**.
- **Program size buys CU.** Specialising kernels per row / per slot turns
  offsets into load immediates. Byte-*pair* AES tables (one `ldxw` per two
  state bytes) measured −34k verify and one fewer expansion instruction, but
  cost 3 MiB of program, so they are **not** used. Only the offset in the
  hot cell loop pays: unrolling `ps_col`'s 5 columns as well cost 670 KB
  of program for 2.8k CU, so each row kernel loops over them; and rows `r`
  and `r + 43` share a kernel, the column pointers moved once at row 43
  (−90 KB for ~3k CU).
- **Bit-sliced AES loses ~2×** to T-tables on SBF: the S-box circuit's live
  set does not fit ten registers.
- **One Horner chain, not two.** Every nonzero GF(16) value is a power of
  `x`, so `acc ← x·acc + group` over the groups by descending exponent
  gives `Σ_v v·group[v]` in 14 steps; the two `multiply_bins` chains took
  21 per column (−3k).
- **Counter-mode caching** (Bernstein–Schwabe, *New AES software speed
  records*, INDOCRYPT 2008). λ's 172 blocks differ only in input byte 15,
  so after round 1 only one column depends on it (one lookup) and in round
  2 one byte per column (four lookups). The rest of rounds 0–2 is computed
  once per verify (−35k). Expansion's ~6 300 keystream blocks change only
  byte 15 within each run of 256, so it rebuilds the cache once per run
  (6.77M → 5.52M CU; in Vector, registration 6.88M → 5.68M).

## How it is fast

A verify evaluates `P*(s) + L(s)`: for each of the 3 741 cells of the
upper-triangular `86 × 86` public matrix `P` (64 GF(16) elements each) and
each of the 5 signature vectors, a scalar × vector product, then a `5 × 5`
contraction and a polynomial reduction.

- **Bit-sliced GF(16).** Multiplying by `x` / `x⁻¹` — the only scalings
  the `multiply_bins` schedule needs — is a register rename and one XOR.
  The packed → bit-sliced transpose is four delta swaps per limb plus a
  4×4 lane transpose.
- **Streamed groups instead of bins.** `PS[r][c] = Σ_v v·(Σ cells with
  s_c[j] = v)`. Per column, the key's columns are counting-sorted into the
  order the `multiply_bins` chains consume bin values, with a cursor per
  group that drops columns `< r` as the walk advances; each group streams
  straight into one register accumulator. 11 instructions per cell visit.
- **Symmetric slots, streamed the same way.** `compute_rhs` only reads
  `SPS[a][c] + SPS[c][a]`, so the contraction collapses to 15 slots, each
  one bin set. Grouping `PS`'s rows by `s_a[r]` is the permutation the walk
  already sorted the key's columns by, so one counting sort fills both.
- **Stack, not heap.** `PS` (13.8 KiB, six frames of 16 rows) and the
  column and row lists (3.4 KiB each) are spread over nested
  `#[inline(never)]` frames, each under SBF's 4 KiB frame cap (enforced in
  CI for SBPF v0 and v3).
- **Hand-scheduled sBPF kernels** (`asm/`, generated by `asm/gen_*.py`,
  assembled by `build.rs` with the platform-tools `clang` for the Solana
  target only; host builds use the Rust forms they are generated from):
  - `ps_col` — 43 row-offset kernels (dispatched through a table), each a
    loop over the 5 columns with the row offset `32·(r mod 43)` as a load
    immediate;
  - `aes128` — T-table AES with the state as *pre-scaled 16-bit lanes*
    (byte × 8, linear over XOR): a lookup is `ldxh, add, ldxdw, xor`,
    ~800 instructions per block (LLVM: ~1 290), ~625 for λ's blocks from
    the counter-mode cache;
  - `sps_slot` — one kernel per symmetric slot `{a, c}`, column offsets as
    load immediates.
- **Budget-driven expansion.** Expansion runs AES in short bursts with a
  compute-budget check, so every instruction fills its 1.4M CU.

## Formal verification (Lean bridge)

`formal_verification/` (Lean 4.15, core only — no Mathlib) follows the same
split as [`solana-falcon512`]: **Lean proves the math each optimisation
rests on; the loops are checked by differential tests against a
spec-mirror reference.**

- `GF16.lean` — the Rust multiply is GF(16) (field laws by `decide`).
- `BitSlice.lean` — the plane formulas for `·x`, `·x⁻¹`; the delta-swap
  transpose behind packed → bit-sliced.
- `MultiplyBins.lean` — the 14-step schedule computes `Σ_v v·bins[v]` for
  all `16¹⁶` inputs, and so does the streamed chain accumulator
  (`chainAcc_eq_schedule`).
- `Sps.lean` — binning and its order independence (`fill_perm`), the
  symmetric-slot merge (`symBins_offdiag`, `symBins_diag`), λ folding
  (`lam_fold_slot`) and the streamed walk (`psCol_correct`).
- `Reduction.lean` — `mul_z_mod_f` multiplies by `z` mod `f(z)`.
- `Params.lean` — the parameter set, the whip table is a bijection onto
  unordered pairs, sizes, and the transaction budget (the compact key fits
  a TXv1 transaction but not a legacy one).

The bridge back to Rust: `host-tests/tests/lean_bridge.rs` parses the Lean
parameter and chain definitions and asserts they equal the Rust constants;
`host-tests/tests/differential.rs` requires the optimised engine to match
`host-tests/src/reference.rs` (a naive spec transcription on independent
AES and SHAKE crates) on KATs, MAYO-C signatures, and random signatures
and keys.

```sh
cd formal_verification && lake build   # ~30 s, no sorry / native_decide
```

`bv_decide` proofs also trust `Lean.ofReduceBool` (the SAT certificate is
checked by compiled code); see the header of `Mayo.lean`.

The sBPF kernels are outside the Lean bridge, which covers the Rust forms
they are generated from. They are checked on chain instead: registration
must reproduce the host-expanded key byte for byte (7 300 AES blocks), and
every NIST KAT and all 128 MAYO-C signatures must verify — with a single
flipped signature bit rejected each time.

[`solana-falcon512`]: https://github.com/blueshift-gg/solana-falcon512

## Project layout

- `src/` — verify library (`no_std`, rlib): `params` (the parameter set),
  `gf16` (bit-sliced field ops), `aes` (AES-128-CTR), `expand` (key
  expansion), `verify` (the engine), `codec` (nibbles, SHAKE wrappers).
- `asm/` — the sBPF kernels and the Python generators they come from;
  `build.rs` assembles them for the Solana target.
- `host-tests/` — integration tests (KAT, soak, differential, prepared
  round-trip, Lean pins) in a separate crate so the main crate stays lean;
  `host-tests/gen/` regenerates the soak corpus from MAYO-C.
- `program/` — demo Solana program (register / expand / verify), with
  Mollusk SBF tests measuring each path and the TXv1 transaction sizes.
- `formal_verification/` — the Lean 4 bridge.

## Testing

```sh
cargo test --release -p solana-mayo2 --lib   # GF(16) / layout unit tests
cargo test --release -p host-tests          # KAT, soak, differential, prepared, Lean pins
cargo build-sbf --manifest-path program/Cargo.toml
cargo test --release -p program --test tests -- --nocapture   # Mollusk, prints CU
cargo build-sbf --manifest-path sbf-diff/Cargo.toml
cargo test --release -p sbf-diff --test differential   # sBPF kernels vs host vs reference
cargo +nightly fuzz run -O verify_mutated               # also verify_differential, prepared_consistency, codec
cargo +nightly miri test -p host-tests --test miri      # the host path's unsafe code under Miri
```

`sbf-diff/` is a test-only program that returns the whole evaluated vector
`P*(s) + L(s)` and `t` from chain, so the sBPF kernels are compared with the
host fallbacks and the reference on every bit, not just on accept / reject
(`MAYO_SBF_DIFF_CASES` scales it).

`--features cu-trace` on the program logs remaining compute at every verify
phase boundary (the breakdown above).

### Regenerating fixtures and kernels

- The soak corpus (`host-tests/tests/fixtures/mayo2_soak.bin`) is generated
  from MAYO-C with `host-tests/gen/` (see its README).
- After editing a generator, regenerate its kernel, e.g.
  `python3 asm/gen_pscol.py > asm/ps_col.s`; CI checks every `.s` matches
  its generator.

## Security

Verification operates exclusively on public data (signature, pubkey,
message), so the implementation is deliberately **not** constant-time —
table-driven AES and data-dependent group addresses leak nothing secret.

For the underlying cryptography see [MAYO](https://pqmayo.org) and the
[MAYO-C] reference.

### Common footguns

1. **Never verify against a partially expanded key.** Unexpanded cells
   read as zero, and such a key is **forgeable by linear algebra** for any
   message through at least the first ~70% of the expansion steps
   (`host-tests/tests/partial_key.rs` does it). `verify_with_prepared`
   cannot tell; your program must track expansion state and refuse to
   verify before the last step: the demo keeps a `KEY_READY` state byte,
   and with `prepare_prefix_into` the key is complete exactly when the
   account reaches full length (as Vector checks).
2. **Wire-format validity ≠ a valid pubkey.** Any 2 928-byte buffer parses
   as a compact key. Bind keys to identities with a registration challenge
   if that matters.
3. **Signatures are randomised (salted) and non-unique.** Never
   deduplicate by signature value.
4. **No built-in domain separation.** `SHAKE256(message)` has no protocol
   prefix; add your own if a keypair is reused across protocols.
5. **Transaction size.** The compact key (2 928 B) exceeds the 1 232-byte
   legacy limit: register with a **TXv1** transaction. TXv1 gets **0**
   loaded-accounts-data budget unless it asks — set
   `loaded_accounts_data_size_limit` to cover the key account plus the
   program (~0.4 MB), or the transaction fails to load.
6. **The prepared format is version-specific.** It is an internal layout
   (bit-slicing, cell order) and has changed between versions. Keep the
   compact key (or its seed and `P3`) so a key can be re-expanded after an
   upgrade.
7. **Prepared-pubkey alignment.** `from_ref` / `try_from_slice` require
   **8-byte alignment**. Account data is 8-aligned; keep the prepared key
   at an 8-aligned offset (the demo uses a 32-byte header).
8. **Rent.** A key account holds ~0.834 SOL of rent (refundable on close).
9. **Security level.** NIST PQC level 1. MAYO is a newer design than
   Falcon or HAWK; rotate keys periodically.

## Status

**Not audited.** Cross-checked against the official NIST KAT vectors and
128 MAYO-C (`eb67d6a`) signatures, on the host and on chain; every
single-bit signature tampering is rejected, and the optimised engine
matches a spec-mirror verifier on the whole evaluated vector.

## Disclaimer

Provided strictly "AS IS", without warranty of any kind — including
correctness, security, or fitness for a particular purpose. The authors
accept no liability for any loss or damage. Audit it and test it against
your own threat model before deploying.

## License

[MIT](https://github.com/blueshift-gg/solana-mayo2/blob/master/LICENSE). Derived
from the MAYO-C reference implementation, Apache-2.0: see
[NOTICE](https://github.com/blueshift-gg/solana-mayo2/blob/master/NOTICE) and
[LICENSE-APACHE](https://github.com/blueshift-gg/solana-mayo2/blob/master/LICENSE-APACHE).
