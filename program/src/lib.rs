#![cfg_attr(any(target_arch = "bpf", target_os = "solana"), no_std)]

//! Minimal Solana program demonstrating in-program MAYO-2 verification
//! and on-chain pubkey registration.
//!
//! Unlike `solana-hawk512` (whose 18 KiB prepared pubkey can be stack-
//! split frame-by-frame for a "raw" mode 0 verify), MAYO-2's expanded
//! pubkey is **106 272 bytes** — bigger than SBF's 32 KiB heap *and* its
//! 4 KiB stack frame cap (deep call-chains help, but the AES-CTR
//! expansion still needs a contiguous output region). The architecture
//! therefore *requires* the prepared-pubkey path on-chain: register
//! once with `mode = 2`, then every later signature verifies with
//! `mode = 1` (a compile-time blob) or against a stored account.
//!
//! Instruction data is `[mode: 1 byte][payload]`:
//!
//! - `mode = 1` — compile-time prepared pubkey, zero accounts:
//!   `payload = [signature: 186][message]`, verified against
//!   [`PREPARED_BYTES`] (an 8-aligned ~106 KiB blob baked into
//!   `.rodata`), borrowed zero-copy via
//!   [`Mayo2PreparedPubkey::from_ref`]. The fixed-signer shortcut: the
//!   ~106 KiB of pubkey-only AES-expanded factors live in `.rodata`, so
//!   only the 186-byte signature + message travel in the transaction.
//! - `mode = 2` — **registration**, one writable program-owned account:
//!   `payload = [pubkey: 4912]`. Runs [`Mayo2Pubkey::prepare_into`]
//!   on-chain and writes the [`MAYO2_PREPARED_PUBKEY_LEN`]-byte
//!   prepared form straight into the account. This is the general path
//!   for arbitrary, runtime-supplied keys: prepare once, then every
//!   later `mode = 3`-style verify reads the prepared blob back out.
//! - `mode = 3` — verify against a registered pubkey, one readonly
//!   account: `payload = [signature: 186][message]`, verified against
//!   the account's prepared-blob data.

use solana_mayo::{
    MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN, MAYO2_SIGNATURE_LEN, Mayo2PreparedPubkey,
    Mayo2Pubkey, Mayo2Signature,
};
use solana_program_error::ProgramError;

#[cfg(any(target_arch = "bpf", target_os = "solana"))]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    loop {}
}

// No allocator: `solana-mayo`'s verify path keeps its signature-side
// scratch on the stack (the ~2.6 KiB `ps_col` is the only medium-sized
// local, comfortably under SBF's 4 KiB cap). The 106 KiB EPK never lives
// on the stack — it's always borrowed from `.rodata` (mode 1) or account
// data (mode 2/3) — so this program needs neither a heap nor any
// writable globals.

/// 8-byte-aligned wrapper so the baked blob can be borrowed zero-copy via
/// [`Mayo2PreparedPubkey::from_ref`] (which requires 8-byte alignment).
#[repr(C, align(8))]
struct AlignedPrepared([u8; MAYO2_PREPARED_PUBKEY_LEN]);

/// The example pubkey for the fixed-signer shortcut (`mode = 1`),
/// prepared ahead of time and baked into `.rodata`. It is borrowed
/// **zero-copy** at use: the ~106 KiB never lands on the stack, and the
/// large by-value `from_bytes` constructor is never referenced from SBF.
/// Regenerate with
/// `cargo test -p host-tests --test regen_prepared -- --ignored`.
static PREPARED_BYTES: AlignedPrepared =
    AlignedPrepared(*include_bytes!("../tests/fixtures/mayo.prepared"));

const ERR_VERIFY_FAILED: u64 = 3;
const ERR_PREPARE_FAILED: u64 = 4;
const ERR_ACCOUNT_NOT_OWNED: u64 = 5;

/// `MAX_PERMITTED_DATA_INCREASE` — the realloc-headroom region the
/// runtime reserves after each account's data in the serialised input.
const MAX_PERMITTED_DATA_INCREASE: usize = 10 * 1024;
/// First byte of an account record: `0xFF` ⇒ not a duplicate of an
/// earlier account (`solana_program_entrypoint::NON_DUP_MARKER`).
const NON_DUP_MARKER: u8 = 0xff;

/// Solana SBF entrypoint. The serialised input is
/// `[u64 num_accounts][account…][u64 ix_data_len][ix_data][program_id]`.
/// This demo accepts 0 accounts (`mode = 1`), or exactly 1 account
/// (`mode = 2`/`3`); the account block is walked to locate the
/// instruction data, mirroring `solana_program_entrypoint`'s
/// deserialize for the standard (aligned) loader.
///
/// # Safety
///
/// The Solana runtime guarantees `input` points to a properly-laid-out,
/// aligned region serialised exactly as above.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    let num_accounts = unsafe { core::ptr::read(input as *const u64) } as usize;
    let mut off = 8usize;
    let mut acct: Option<(*mut u8, usize)> = None;

    if num_accounts == 1 {
        // Aligned-loader account record:
        //   +0  dup(1) signer(1) writable(1) exec(1) orig_data_len(4)
        //   +8  key(32) owner(32) lamports(8) data_len(8) data(data_len)
        // then `MAX_PERMITTED_DATA_INCREASE + rent_epoch(8) + align-to-8`.
        if unsafe { core::ptr::read(input.add(off)) } != NON_DUP_MARKER {
            return ProgramError::InvalidInstructionData.into();
        }
        let data_len =
            unsafe { core::ptr::read_unaligned(input.add(off + 80) as *const u64) } as usize;
        let data_ptr = unsafe { input.add(off + 88) };
        acct = Some((data_ptr, data_len));
        off += 88 + data_len + MAX_PERMITTED_DATA_INCREASE + 8 /* rent_epoch */;
        off += (off as *const u8).align_offset(8); // serializer padding
    } else if num_accounts != 0 {
        return ProgramError::InvalidInstructionData.into();
    }

    let ix_data_len = unsafe { core::ptr::read_unaligned(input.add(off) as *const u64) } as usize;
    if ix_data_len < 1 {
        return ProgramError::InvalidInstructionData.into();
    }
    let data = unsafe { core::slice::from_raw_parts(input.add(off + 8), ix_data_len) };
    let (&mode, payload) = data.split_first().unwrap();

    match mode {
        // Prepared (baked-in) pubkey: [signature][message].
        1 => {
            let Some((sig_bytes, message)) = payload.split_first_chunk::<MAYO2_SIGNATURE_LEN>()
            else {
                return ProgramError::InvalidInstructionData.into();
            };
            // SAFETY: `PREPARED_BYTES` is `#[repr(C, align(8))]`, so `.0`
            // is 8-aligned as `from_ref` requires.
            let prepared = unsafe { Mayo2PreparedPubkey::from_ref(&PREPARED_BYTES.0) };
            let ok = Mayo2Signature::from_ref(sig_bytes).verify_with_prepared(message, prepared);
            if ok { 0 } else { ERR_VERIFY_FAILED }
        }
        // Registration: [pubkey] → prepare on-chain straight into the
        // account's data (the 106 KiB result never touches the stack).
        2 => {
            let Some((data_ptr, data_len)) = acct else {
                return ProgramError::InvalidInstructionData.into();
            };
            if data_len < MAYO2_PREPARED_PUBKEY_LEN {
                return ProgramError::AccountDataTooSmall.into();
            }
            let Some((pk_bytes, _)) = payload.split_first_chunk::<MAYO2_PUBKEY_LEN>() else {
                return ProgramError::InvalidInstructionData.into();
            };
            // SAFETY: account data is writable, ≥ LEN bytes, and
            // 8-aligned (runtime serialises account data on 8); the
            // recast hands `prepare_into` the right shape, and that
            // function re-checks the alignment + fully writes every byte.
            let out = unsafe { &mut *(data_ptr as *mut [u8; MAYO2_PREPARED_PUBKEY_LEN]) };
            match Mayo2Pubkey::from_ref(pk_bytes).prepare_into(out) {
                Ok(()) => 0,
                Err(_) => ERR_PREPARE_FAILED,
            }
        }
        // Verify against a previously-registered prepared account:
        // [signature][message]; the account holds the prepared blob.
        3 => {
            let Some((data_ptr, data_len)) = acct else {
                return ProgramError::InvalidInstructionData.into();
            };
            if data_len < MAYO2_PREPARED_PUBKEY_LEN {
                return ERR_ACCOUNT_NOT_OWNED;
            }
            let Some((sig_bytes, message)) = payload.split_first_chunk::<MAYO2_SIGNATURE_LEN>()
            else {
                return ProgramError::InvalidInstructionData.into();
            };
            // SAFETY: account data is 8-aligned; we promise to read only
            // `MAYO2_PREPARED_PUBKEY_LEN` bytes and never mutate.
            let prepared_bytes = unsafe { &*(data_ptr as *const [u8; MAYO2_PREPARED_PUBKEY_LEN]) };
            let prepared = unsafe { Mayo2PreparedPubkey::from_ref(prepared_bytes) };
            let ok = Mayo2Signature::from_ref(sig_bytes).verify_with_prepared(message, prepared);
            if ok { 0 } else { ERR_VERIFY_FAILED }
        }
        _ => ProgramError::InvalidInstructionData.into(),
    }
}
