#![cfg_attr(any(target_arch = "bpf", target_os = "solana"), no_std)]

//! Minimal Solana program: MAYO-2 (NIST Round 3) key registration and
//! signature verification against a **key account**.
//!
//! # Key account
//!
//! ```text
//! [0]      state    0 = empty, 1 = expanding, 2 = ready
//! [4..8]   cursor   next P1‖P2 expansion step (u32 LE)
//! [8..24]  pk_seed  the compact key's AES seed
//! [32..]   prepared key (bit-sliced P1 ‖ P2 ‖ P3, 8-aligned)
//! ```
//!
//! `KEY_HEADER_LEN + MAYO2_PREPARED_PUBKEY_LEN` = 119 744 bytes, created by
//! the client and assigned to this program in the same transaction as
//! `Register`.
//!
//! # Instructions — `[tag: u8][payload]`
//!
//! - `0 Register` — key account (writable, **signer**): `payload = cpk`.
//!   The 2 928-byte compact key fits one TXv1 transaction (4 096 B), so it
//!   is never split. Stores the seed, bit-slices `P3`, then expands as many
//!   `P1 ‖ P2` steps as the instruction's compute allows.
//! - `1 Expand` — key account (writable): no payload. Continues the
//!   expansion as far as compute allows; marks the key ready on the last
//!   step. Permissionless (the expansion is a function of the stored seed).
//! - `2 Verify` — key account (readonly): `payload = signature ‖ message`.
//!   Fails unless the signature is valid. Scratch is the SBF heap (~26 KiB,
//!   within the default 32 KiB).

use solana_mayo::{
    MAYO2_EXPAND_STEPS, MAYO2_PREPARED_PUBKEY_LEN, MAYO2_SIGNATURE_LEN, MAYO2_WORKSPACE_LEN,
    Mayo2PreparedPubkey, Mayo2Pubkey, Mayo2Signature, Mayo2Workspace,
};
use solana_program_error::ProgramError;

#[cfg(any(target_arch = "bpf", target_os = "solana"))]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[cfg(any(target_arch = "bpf", target_os = "solana"))]
use solana_define_syscall::definitions::sol_remaining_compute_units;

/// Remaining compute units (host builds never run the entrypoint).
fn remaining_cu() -> u64 {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe { sol_remaining_compute_units() }
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    {
        u64::MAX
    }
}

pub const KEY_HEADER_LEN: usize = 32;
pub const TAG_REGISTER: u8 = 0;
pub const TAG_EXPAND: u8 = 1;
pub const TAG_VERIFY: u8 = 2;

pub const KEY_EMPTY: u8 = 0;
pub const KEY_EXPANDING: u8 = 1;
pub const KEY_READY: u8 = 2;

const ERR_VERIFY_FAILED: u64 = 3;
const ERR_NOT_READY: u64 = 4;
const ERR_ALREADY_REGISTERED: u64 = 5;

/// Compute kept back after the expansion loop for the epilogue.
const CU_RESERVE: u64 = 5_000;

/// SBF heap start (`MM_HEAP_START`); the verify workspace lives here.
#[cfg(any(target_arch = "bpf", target_os = "solana"))]
const HEAP_START: usize = 0x3_0000_0000;

const _: () = assert!(MAYO2_WORKSPACE_LEN <= 32 * 1024);

const MAX_PERMITTED_DATA_INCREASE: usize = 10 * 1024;
const NON_DUP_MARKER: u8 = 0xff;

struct KeyAccount<'a> {
    is_signer: bool,
    is_writable: bool,
    data: &'a mut [u8],
}

/// Solana SBF entrypoint. Input is
/// `[u64 n][account…][u64 ix_len][ix_data][program_id]`; exactly one
/// non-duplicate account, owned by this program.
///
/// # Safety
///
/// `input` is the runtime-serialised, 8-aligned parameter region.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    match unsafe { process(input) } {
        Ok(()) => 0,
        Err(e) => e,
    }
}

unsafe fn process(input: *mut u8) -> Result<(), u64> {
    let num_accounts = unsafe { *(input as *const u64) };
    if num_accounts != 1 || unsafe { *input.add(8) } != NON_DUP_MARKER {
        return Err(ProgramError::NotEnoughAccountKeys.into());
    }
    // Aligned-loader account record at +8:
    //   dup signer writable exec orig_len(4) key(32) owner(32) lamports(8)
    //   data_len(8) data[data_len] realloc_pad(10 KiB) rent_epoch(8), align 8
    let rec = unsafe { input.add(8) };
    let data_len = unsafe { *(rec.add(80) as *const u64) } as usize;
    let owner = unsafe { &*(rec.add(40) as *const [u8; 32]) };
    let acct = KeyAccount {
        is_signer: unsafe { *rec.add(1) } != 0,
        is_writable: unsafe { *rec.add(2) } != 0,
        data: unsafe { core::slice::from_raw_parts_mut(rec.add(88), data_len) },
    };
    let mut off = 8 + 88 + data_len + MAX_PERMITTED_DATA_INCREASE + 8;
    off = (off + 7) & !7;
    let ix_len = unsafe { *(input.add(off) as *const u64) } as usize;
    let ix = unsafe { core::slice::from_raw_parts(input.add(off + 8), ix_len) };
    let program_id = unsafe { &*(input.add(off + 8 + ix_len) as *const [u8; 32]) };

    if owner != program_id {
        return Err(ProgramError::IncorrectProgramId.into());
    }
    if acct.data.len() != KEY_HEADER_LEN + MAYO2_PREPARED_PUBKEY_LEN {
        return Err(ProgramError::InvalidAccountData.into());
    }
    match ix.split_first() {
        Some((&TAG_REGISTER, cpk)) => register(acct, cpk),
        Some((&TAG_EXPAND, [])) => expand(acct),
        Some((&TAG_VERIFY, payload)) => verify(acct, payload),
        _ => Err(ProgramError::InvalidInstructionData.into()),
    }
}

fn register(acct: KeyAccount, cpk: &[u8]) -> Result<(), u64> {
    if !acct.is_signer {
        return Err(ProgramError::MissingRequiredSignature.into());
    }
    if !acct.is_writable {
        return Err(ProgramError::InvalidAccountData.into());
    }
    let pk = Mayo2Pubkey::try_from_slice(cpk)?;
    let (header, epk) = acct.data.split_at_mut(KEY_HEADER_LEN);
    if header[0] != KEY_EMPTY {
        return Err(ERR_ALREADY_REGISTERED);
    }
    header[0] = KEY_EXPANDING;
    header[4..8].copy_from_slice(&0u32.to_le_bytes());
    header[8..24].copy_from_slice(pk.pk_seed());
    pk.prepare_p3_into(epk.try_into().unwrap())?;
    run_expansion(header, epk)
}

fn expand(acct: KeyAccount) -> Result<(), u64> {
    if !acct.is_writable {
        return Err(ProgramError::InvalidAccountData.into());
    }
    let (header, epk) = acct.data.split_at_mut(KEY_HEADER_LEN);
    match header[0] {
        KEY_EXPANDING => run_expansion(header, epk),
        KEY_READY => Ok(()),
        _ => Err(ERR_NOT_READY),
    }
}

/// Expand from the stored cursor while compute remains: before each run of
/// steps, continue only if the remaining budget covers the most expensive
/// run seen so far plus the epilogue reserve.
fn run_expansion(header: &mut [u8], epk: &mut [u8]) -> Result<(), u64> {
    let mut seed = [0u8; 16];
    seed.copy_from_slice(&header[8..24]);
    let cursor = u32::from_le_bytes(header[4..8].try_into().unwrap()) as usize;
    let mut last = remaining_cu();
    let mut run_cost = 0u64;
    let done = Mayo2Pubkey::expand_steps_while(&seed, epk.try_into().unwrap(), cursor, || {
        let now = remaining_cu();
        run_cost = run_cost.max(last.saturating_sub(now));
        last = now;
        now >= CU_RESERVE + run_cost
    })?;
    let cursor = cursor + done;
    header[4..8].copy_from_slice(&(cursor as u32).to_le_bytes());
    if cursor == MAYO2_EXPAND_STEPS {
        header[0] = KEY_READY;
    }
    Ok(())
}

fn verify(acct: KeyAccount, payload: &[u8]) -> Result<(), u64> {
    if acct.data[0] != KEY_READY {
        return Err(ERR_NOT_READY);
    }
    let prepared = Mayo2PreparedPubkey::try_from_slice(&acct.data[KEY_HEADER_LEN..])?;
    let (sig, msg) = payload
        .split_first_chunk::<MAYO2_SIGNATURE_LEN>()
        .ok_or(ProgramError::InvalidInstructionData)?;
    // SAFETY: this program has no allocator, so nothing else uses the heap,
    // and the workspace fits the default 32 KiB (asserted above).
    let ws = unsafe { heap_workspace() };
    if Mayo2Signature::from_ref(sig).verify_with_prepared(msg, prepared, ws) {
        Ok(())
    } else {
        Err(ERR_VERIFY_FAILED)
    }
}

/// The verify workspace at the start of the SBF heap.
///
/// # Safety
///
/// Nothing else may use the heap.
unsafe fn heap_workspace() -> &'static mut Mayo2Workspace {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe { &mut *(HEAP_START as *mut Mayo2Workspace) }
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    {
        unreachable!("host builds never execute the entrypoint")
    }
}
