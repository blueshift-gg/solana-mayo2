# Solana MAYO-2

A `no_std`, allocation-free, SVM-optimised **MAYO-2 (Round 2)
post-quantum signature verification** library (verify-only).

## Features

- **no_std, allocation-free**; only dependency is the shared
  [`solana-shake256`](https://crates.io/crates/solana-shake256) primitive
  (also used by `solana-hawk512` / `solana-falcon512`).
- Ports the official **[MAYO-C] Round 2** reference step-for-step —
  every verifier agrees bit-for-bit (essential for on-chain consensus).
- Cross-checked against the official NIST **PQCsignKAT_24_MAYO_2** vectors.
- **~400k CU** prepared verify, measured via Mollusk SVM (deterministic —
  no per-signature variance), well under the on-chain 1.4M-CU cap.
- **Zero-copy borrow APIs** (`from_ref`, `try_from_slice`): verify
  straight from instruction / account data, no memcpy.
- **Prepared-pubkey fast path**: a 106 272-byte EPK blob (the AES-128-CTR
  expansion of `pk_seed` into `P1 ‖ P2 ‖ P3` in m-vec form) skips the
  whole PRG step per verify — the dominant on-chain cost of MAYO.

[MAYO-C]: https://github.com/PQCMayo/MAYO-C

## Usage

Add this to your `Cargo.toml`:

```toml
[dependencies]
solana-mayo = "0.1.0"
```

### Runtime pubkey (off-chain only)

```rust
use solana_mayo::{Mayo2Pubkey, Mayo2Signature};

let pubkey = Mayo2Pubkey::try_from(&pk_bytes[..])?;        // 4 912 B compact pk
let signature = Mayo2Signature::try_from(&sig_bytes[..])?;  //   186 B sig
let ok = signature.verify(message, &pubkey);
```

`Mayo2Signature::verify` heap-allocates a 106 KiB EPK off-target. On the
SBF target it returns `false` — see the "MAYO-2 on SBF" note below.

### Compile-time prepared pubkey (recommended for Solana programs)

Bake a fixed pubkey's prepared blob into `.rodata` (8-byte-aligned) and
borrow it **zero-copy** — zero on-chain preparation cost, nothing
~106 KiB on the stack:

```rust
use solana_mayo::{MAYO2_PREPARED_PUBKEY_LEN, Mayo2PreparedPubkey, Mayo2Signature};

#[repr(C, align(8))]
struct Aligned([u8; MAYO2_PREPARED_PUBKEY_LEN]);
static PREPARED_BYTES: Aligned = Aligned(*include_bytes!("../keys/mayo.prepared"));

// SAFETY: `#[repr(C, align(8))]` ⇒ `.0` is 8-aligned, as `from_ref` requires.
let prepared = unsafe { Mayo2PreparedPubkey::from_ref(&PREPARED_BYTES.0) };
let ok = signature.verify_with_prepared(message, prepared);
```

(`from_bytes` returns the blob *by value* — fine in a `const`/host
context, but never call it at SBF runtime: 106 KiB is bigger than the
entire SBF stack. Borrow in place instead.) Produce the blob with
`prepare_into` + `as_bytes` (see
[Regenerating the prepared blob](#regenerating-the-prepared-blob)).

### Runtime prepared pubkey

For per-account / per-user keys not known at compile time, store the
**prepared** form in account data and borrow it on every verify:

```rust
use solana_mayo::{MAYO2_PREPARED_PUBKEY_LEN, Mayo2PreparedPubkey, Mayo2Signature};

let prepared = unsafe { Mayo2PreparedPubkey::try_from_slice(&account_data[..])? };
let signature = Mayo2Signature::try_from_slice(sig_bytes)?;
let ok = signature.verify_with_prepared(message, prepared);
```

The account must hold the 106 272-byte EPK blob, generated either on
the host or via the multi-tx registration path described below.

## Compatibility

| Variant                                                          | Supported |
| ---------------------------------------------------------------- | --------- |
| MAYO-2 (NIST level 1, n=81, m=64, o=17, k=4, q=16)               | ✅        |
| MAYO-1 / MAYO-3 / MAYO-5                                         | ❌        |
| Sign / keygen                                                    | ❌ (verify only — generate keys with the MAYO reference)        |

This crate targets the **MAYO Round 2** submission (the version that
advanced in the NIST PQC additional-signatures call).

### MAYO-2 on SBF: why registration is the architectural friction

The compact public key is 4 912 B (`pk_seed ‖ P3`), but the expanded
public key — the actual matrix block used by `Verify` — is **106 272
bytes**. The expansion is `AES-128-CTR(pk_seed)` filling the 101 376-byte
`P1 ‖ P2` block (6 336 AES blocks), then a copy of `P3`. On SBF that
single AES-CTR run alone overshoots the 1.4M per-instruction CU cap
(currently >10M CU with the byte-oriented S-box AES in this crate).

So **on-chain one-shot verify against a wire pubkey is not viable for
MAYO-2** (and a 4 912-byte wire pubkey would not fit a 1232-byte legacy
tx anyway). Three workable shapes:

1. **Compile-time-baked prepared pubkey** (mode 1 in the demo program):
   the EPK lives in `.rodata` and is borrowed zero-copy per verify.
2. **Off-chain prepared upload**: a trusted preparer (or the program
   owner) computes the EPK off-chain with this crate's `prepare_into`
   and uploads it directly into a program-owned account.
3. **Multi-tx on-chain registration**: split the AES-CTR expansion
   across several instructions (≈ 600 AES blocks per ~1M-CU
   instruction); each one writes its slice of the EPK into the account.
   (The current demo program does not implement this; the API is
   single-shot `prepare_into` for simplicity.)

For all three shapes, every later verify uses the cheap prepared path
(~779k CU, comfortably under 1.4M).

### Prepared pubkey: a blockchain-specific optimisation

A standard MAYO verifier sees each pubkey once and re-runs `AES-CTR` on
every verify. On-chain the same pubkey is verified many times and rent
storage is paid, so it pays to precompute once. `Mayo2PreparedPubkey`
bakes the AES-derived `P1 ‖ P2` block alongside `P3` in m-vec form —
exactly the input shape the `eval_public_map` routine consumes.

The 106 272-byte wire format is **specific to this crate** (not
interoperable — the 4 912-byte standard wire pubkey is the
interoperability boundary). Rent amortises over many verifications.

## Benchmarks

Measured via Mollusk SVM (default optimised build):

| Path                                            | CUs     |
| ----------------------------------------------- | ------- |
| `verify_with_prepared` (mode 1: baked-in)       | ~400k   |
| `verify_with_prepared` (mode 3: account-stored) | ~400k   |
| `prepare_into` (single-tx on-chain)             | >10M ❌ |

Cost is fixed (no per-signature variance). A safe on-chain budget is
`set_compute_unit_limit(420_000)` for the prepared path. `prepare_into`
exceeds the 1.4M cap and is intended for off-chain use (or as the basis
for a future multi-instruction on-chain registration scheme).

### Optimisation journey

`verify_with_prepared` started as a faithful spec port at ~2.1M CU.
Milestones so far:

| Stage                                                                | `verify_with_prepared` |
| -------------------------------------------------------------------- | ---------------------- |
| Naive port (`m_vec_mul_add` in the inner P-walk loop)                | ~2.1M                  |
| **Bin trick** (per-row 16-bin accumulator + `m_vec_multiply_bins`)   | ~779k                  |
| **Bump-pointer P-walk** + `assert_unchecked(s<16)` for bin bounds-check elision | ~650k          |
| **K-row fusion in `accumulate_sps_column`** (ps_col cells read 1× not K×) | ~640k             |
| **K-column fusion via nested SPS-bin frames** (P cells read 1× not K×, SPS bins split across 4 nested `#[inline(never)]` frames so the 8 KB stays under the 4 KB SBF frame cap) | ~547k |
| **Inline-XOR cell hoist** + u64-batched `constant_subset_eq`         | ~536k |
| **s-interleave** (re-layout the K=4 cols of `s` so per-cell loads use base+0/1/2/3 immediate offsets instead of K stride-N address computes) + **per-limb K-fold cross-bin interleave** (16 independent load/XOR/store chains per limb instead of 4 sequential per-bin runs) + `sol_memset_` syscall for the per-row 2 KB bin reset | ~530k |
| **Bit-sliced GF(16)** (m-vec = 4 u64 bit-planes instead of 4 packed-nibble u64s; XOR is format-agnostic so the bin walk is unchanged, but `mul_x` / `mul_x_inv` in `multiply_bins` collapse from ~40-op packed dances to ~5-op register-level XOR/move shapes — `acc[0..3] ^= input[3], input[0]^input[3], input[1], input[2]`. EPK wire-format change; `expand_pk` does the packed→bit-slice transpose once per registration) | **~400k** |

Findings, all **measured** on SBF and counter to CPU intuition:

- **Bump-pointer beats indexed addressing** for the inner cell walk:
  `p1_ptr.add(M_VEC_LIMBS)` per step is one SBF op vs the
  `idx * M_VEC_LIMBS` recomputation an index form emits per iteration.
  Worth ~130k CU on a ~13 000-iteration hot loop.
- **`assert_unchecked(s < 16)` matters** on the 16-element bin array
  in that same loop (LLVM cannot prove the wire-decoded nibble is
  always in-bounds). Small saving but free.
- **`* 3` / `* 9` beats `(t >> 2) ^ (t >> 3)` / `(t << 3) ^ t`** on
  SBF: integer multiply is one native op, beating two shifts + an XOR.
  My GF(2) rewrite measured ~70k *worse* and was reverted — same lesson
  the HAWK memory captured: "measure, don't trust op-count models on
  this backend."
- **`#[inline(always)]` on `m_vec_multiply_bins` makes things *worse*** —
  inlining the 14-call schedule into the bin-walk frame pressures
  registers across the now-massive loop body. `#[inline]` (LLVM's
  call) is the right setting.
- **K-column fusion DOES fit on SBF, but only with nested frames.**
  Initial analysis said it didn't fit (8 KB of SPS bins won't sit in
  one 4 KB frame). The fix: split the K SPS bin arrays across K
  nested `#[inline(never)]` frames (2 KB each), passed `&mut` down
  to the deepest frame. The deepest frame sees all K bin arrays
  simultaneously; on unwind, each frame distributes its own `a`-slot
  via `multiply_bins`. Worth ~90k CU vs the per-col walk — the cell
  reads were ~K-fold redundant.
- **A direct `m_vec_mul_add` SPS** (no bins, fits one frame easily)
  measured at 673k CU — only ~30k worse than current's binned SPS,
  not the ~150k I'd estimated analytically. Worth re-running the
  numbers next time anything claims direct beats binned on SBF.
- **Inline-XOR cell hoist works, but only when LLVM can't already
  optimise it.** Reading cell limbs into 4 `let cX = unsafe { *ptr.add(N) }`
  locals + inlining the fan-out's 4 XORs (no `m_vec_add(&cell, ...)`
  reference indirection) saved ~10k CU. An earlier `bin_add_cell`
  helper-function attempt was identical in shape but ran +1.3k CU
  worse — wrapping the same code in an `#[inline(always)] unsafe fn`
  hid the cell-limb reuse from LLVM. **The same pattern was useless
  for the SPS bin update** (where `ps_row` is already on-stack and
  LLVM was already caching).
- **Consume-and-zero in `multiply_bins`** (zero the src bin after
  each step to skip the per-row `bins = [...; 16]` reset) measured
  +23k CU worse. The bulk per-row memset codegens to one tight
  zero-store loop; 14 individual src-zero stores per call spread
  across multiple sites don't fuse the same way.
- **`multiply_bins` XOR-semantics variant** (XOR result into `out`
  instead of overwriting, so SPS distribute could skip its temp
  `out` + follow-up `m_vec_add`) was tried two ways: a wrapper
  using a temp buffer (no change, identical ops) and a separate
  function inlining the entire 14-step schedule with XOR
  finalisation (+12k worse — duplicated schedule bloats codegen).
- **Redirect the last 2 schedule steps directly to `out`** instead
  of cycling through `bins[1]` broke correctness in a way I didn't
  track down (subtle aliasing? compiler reorder?). Reverted.

### Where the verify CU actually goes (profile)

Mollusk + `sol_log_compute_units_` between phases on KAT 0 (with
bit-sliced GF(16) — total ~400k):

| Phase                                         | CU     |
| --------------------------------------------- | ------ |
| `decode_signature` (162-byte nibble unpack)   | ~2.2k  |
| `shake256_digest` (33-byte message)           | ~10.3k |
| `compute_target` (digest∥salt → tEnc)         | ~10.7k |
| **`eval_and_compare`** (the bin-fused walk)   | **~377k** |
|     — bin walk (13 284 cells × K-fold XORs)   | ~250k  |
|     — per-row bin reset (2 KB memset × 81)    | ~120k  |
|     — multiply_bins (340 calls, bit-sliced)   | ~30k   |
|     — SPS distribute + compute_rhs            | ~5k    |
| Total                                         | ~400k  |

The two SHAKE256 calls are mandated by the spec and already use the
published `solana-shake256` (one Keccak permute each on this message
size).

Remaining headroom (would need structural changes):

- AES-128 T-tables / bitslice for `prepare_into` (the only path that
  matters for on-chain registration; current S-box AES is ~12M CU,
  the per-tx cap is 1.4M — T-tables alone aren't enough).
- Const-generic shape-folding on `decode_nibbles` / per-cell zip loops
  (~1–3k CU total; not worth the surface-area cost in this first cut).

## Project layout

- `src/` — verify library (`no_std`, rlib). Only dependency:
  [`solana-shake256`](https://crates.io/crates/solana-shake256) (shared
  SHAKE256/Keccak primitive, also used by
  [`solana-hawk512`](https://github.com/blueshift-gg/solana-hawk512) and
  [`solana-falcon512`](https://github.com/blueshift-gg/solana-falcon512)).
- `host-tests/` — integration tests (KAT e2e × 5, prepared round-trip,
  AES-CTR smoke, fixture generator) in a separate crate so the main
  crate stays lean.
- `program/` — minimal Solana program (baked-in prepared / on-chain
  register / verify-against-stored-account), with Mollusk SBF tests
  measuring each path's compute cost.

## Testing

```sh
cargo test --workspace                 # lib unit + KAT × 5 + prepared × 4 + smoke
(cd program && cargo build-sbf) \
 && cargo test -p program -- --nocapture
```

`prepared.rs` confirms `verify_with_prepared` agrees with `verify`
end-to-end, rejects all tampering (message / signature / salt / wrong
pubkey), and round-trips the wire format. The Mollusk suite (`mode 1` /
`mode 3` paths) measures the CU cost of each on-chain path; the `mode 2`
registration test is `#[ignore]`-marked pending an AES optimisation pass
(see [MAYO-2 on SBF](#mayo-2-on-sbf-why-registration-is-the-architectural-friction)).

### Regenerating the prepared blob

The Solana program bakes the prepared form of one fixed pubkey
(`program/tests/fixtures/mayo.prepared`) for `mode = 1`. To regenerate
it from KAT vector 0:

```sh
cargo test -p host-tests --test regen_prepared -- --ignored
```

This calls `Mayo2Pubkey::prepare_into` and writes `mayo.prepared`,
`mayo.pk`, `mayo.sig`, `mayo.msg` into the program fixtures directory.

## Security notes

- **Not audited.** Use at your own risk for protecting anything of value.
- Verification operates on **public data only** (signature, pubkey,
  message). The implementation is deliberately **not** constant-time —
  it short-circuits on length/decode failures and the final equality
  check, none of which leak secret information.
- The crate ships only `Verify`. Key generation and signing must use the
  MAYO reference implementation (or any other Round 2 spec-conforming
  implementation).

## License

MIT. See [LICENSE](LICENSE).
