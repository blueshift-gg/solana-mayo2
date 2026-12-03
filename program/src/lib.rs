#![cfg_attr(any(target_arch = "bpf", target_os = "solana"), no_std)]

//! Minimal Solana program: MAYO-1 / MAYO-2 / MAYO-3 (NIST Round 3) key
//! registration and signature verification against a **key account**.
//!
//! # Key account
//!
//! ```text
//! [0]      state    0 = empty, 1 = expanding, 2 = ready
//! [1]      variant  1 = MAYO-1, 2 = MAYO-2, 3 = MAYO-3
//! [4..8]   cursor   next P1‖P2 expansion step (u32 LE)
//! [8..24]  pk_seed  the compact key's AES seed
//! [32..]   prepared key (bit-sliced P1 ‖ P2 ‖ P3, 8-aligned)
//! ```
//!
//! `KEY_HEADER_LEN + MAYOx_PREPARED_PUBKEY_LEN` bytes (MAYO-1: 156 672,
//! MAYO-2: 119 744, MAYO-3: 393 208), created by the client and assigned to
//! this program in the same transaction as `Register`.
//!
//! # Session account (multi-transaction verify)
//!
//! ```text
//! [0]      state    0 = empty, 1 = pending, 2 = accepted, 3 = rejected
//! [1]      variant
//! [8..40]  key      address of the key account the session verifies against
//! [40..88] digest   SHAKE256(message) of the verify (MAYO-1/2: first 32 B)
//! [88..]   the crate's verify `Workspace` (8-aligned)
//! ```
//!
//! `SESSION_HEADER_LEN + MAYOx_WORKSPACE_LEN` bytes, program-owned, reusable.
//!
//! # Instructions — `[tag: u8][variant: u8][payload]`
//!
//! - `0 Register` — key account (writable, **signer**): `payload = cpk`.
//!   Every compact key (1 456 / 2 928 / 2 986 B) fits one TXv1 transaction
//!   (4 096 B), so it is never split. Stores the seed, bit-slices `P3`, then
//!   expands as many `P1 ‖ P2` steps as the instruction's compute allows.
//! - `1 Expand` — key account (writable): no payload. Continues the
//!   expansion as far as compute allows; marks the key ready on the last
//!   step. Permissionless (the expansion is a function of the stored seed).
//! - `2 Verify` — key account (readonly): `payload = signature ‖ message`.
//!   One-shot verify, scratch on the heap. Fits a transaction for MAYO-2.
//! - `3 VerifyBegin` — session (writable, **signer**), key account
//!   (readonly): `payload = signature ‖ message`. Starts a verify in the
//!   session and runs as much of it as compute allows. The session's
//!   signature keeps others from resetting it mid-verify.
//! - `4 VerifyContinue` — session (writable), key account (readonly): no
//!   payload. Runs more of the session's verify.
//!
//! `Verify` fails unless the signature is valid. `VerifyBegin` /
//! `VerifyContinue` succeed while the verify is pending or accepted and fail
//! once it is rejected. A program consuming a session must check its state
//! (`accepted`), its key account and its message digest.

use solana_mayo::{
    MAYO1_EXPAND_STEPS, MAYO1_PREPARED_PUBKEY_LEN, MAYO1_PUBKEY_LEN, MAYO1_SIGNATURE_LEN,
    MAYO1_WORKSPACE_LEN, MAYO2_EXPAND_STEPS, MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN,
    MAYO2_SIGNATURE_LEN, MAYO2_WORKSPACE_LEN, MAYO3_EXPAND_STEPS, MAYO3_PREPARED_PUBKEY_LEN,
    MAYO3_PUBKEY_LEN, MAYO3_SIGNATURE_LEN, MAYO3_WORKSPACE_LEN, Mayo1PreparedPubkey, Mayo1Pubkey,
    Mayo1Signature, Mayo1Workspace, Mayo2PreparedPubkey, Mayo2Pubkey, Mayo2Signature,
    Mayo2Workspace, Mayo3PreparedPubkey, Mayo3Pubkey, Mayo3Signature, Mayo3Workspace, Status, Unit,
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
pub const SESSION_HEADER_LEN: usize = 88;
pub const TAG_REGISTER: u8 = 0;
pub const TAG_EXPAND: u8 = 1;
pub const TAG_VERIFY: u8 = 2;
pub const TAG_VERIFY_BEGIN: u8 = 3;
pub const TAG_VERIFY_CONTINUE: u8 = 4;

pub const KEY_EMPTY: u8 = 0;
pub const KEY_EXPANDING: u8 = 1;
pub const KEY_READY: u8 = 2;
pub const SESSION_PENDING: u8 = 1;
pub const SESSION_ACCEPTED: u8 = 2;
pub const SESSION_REJECTED: u8 = 3;

const ERR_VERIFY_FAILED: u64 = 3;
const ERR_NOT_READY: u64 = 4;
const ERR_ALREADY_REGISTERED: u64 = 5;
const ERR_WRONG_VARIANT: u64 = 6;
const ERR_WRONG_KEY: u64 = 7;

/// Compute kept back after a resumable loop for the epilogue.
const CU_RESERVE: u64 = 5_000;
/// Cost of a budget check (`sol_remaining_compute_units`).
const CHECK_CU: u64 = 100;

/// SBF heap start (`MM_HEAP_START`); the one-shot verify workspace lives here.
#[cfg(any(target_arch = "bpf", target_os = "solana"))]
const HEAP_START: usize = 0x3_0000_0000;

const MAX_PERMITTED_DATA_INCREASE: usize = 10 * 1024;
const NON_DUP_MARKER: u8 = 0xff;

struct Acct<'a> {
    key: &'a [u8; 32],
    is_signer: bool,
    is_writable: bool,
    owner: &'a [u8; 32],
    data: &'a mut [u8],
}

/// Solana SBF entrypoint. Input is
/// `[u64 n][account…][u64 ix_len][ix_data][program_id]`; one or two
/// non-duplicate accounts, every one owned by this program.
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
    let num_accounts = unsafe { *(input as *const u64) } as usize;
    if !(1..=2).contains(&num_accounts) {
        return Err(ProgramError::NotEnoughAccountKeys.into());
    }
    // Aligned-loader account records from +8, each:
    //   dup signer writable exec orig_len(4) key(32) owner(32) lamports(8)
    //   data_len(8) data[data_len] realloc_pad(10 KiB) rent_epoch(8), align 8
    let mut off = 8usize;
    let mut accts: [Option<Acct>; 2] = [None, None];
    for slot in accts.iter_mut().take(num_accounts) {
        let rec = unsafe { input.add(off) };
        if unsafe { *rec } != NON_DUP_MARKER {
            return Err(ProgramError::InvalidArgument.into());
        }
        let data_len = unsafe { *(rec.add(80) as *const u64) } as usize;
        *slot = Some(Acct {
            key: unsafe { &*(rec.add(8) as *const [u8; 32]) },
            is_signer: unsafe { *rec.add(1) } != 0,
            is_writable: unsafe { *rec.add(2) } != 0,
            owner: unsafe { &*(rec.add(40) as *const [u8; 32]) },
            data: unsafe { core::slice::from_raw_parts_mut(rec.add(88), data_len) },
        });
        off += 88 + data_len + MAX_PERMITTED_DATA_INCREASE + 8;
        off = (off + 7) & !7;
    }
    let ix_len = unsafe { *(input.add(off) as *const u64) } as usize;
    let ix = unsafe { core::slice::from_raw_parts(input.add(off + 8), ix_len) };
    let program_id = unsafe { &*(input.add(off + 8 + ix_len) as *const [u8; 32]) };

    for a in accts.iter().flatten() {
        if a.owner != program_id {
            return Err(ProgramError::IncorrectProgramId.into());
        }
    }
    let [tag, variant, payload @ ..] = ix else {
        return Err(ProgramError::InvalidInstructionData.into());
    };
    let [first, second] = accts;
    let first = first.unwrap();
    match *variant {
        1 => dispatch::<Mayo1>(*tag, first, second, payload),
        2 => dispatch::<Mayo2>(*tag, first, second, payload),
        3 => dispatch::<Mayo3>(*tag, first, second, payload),
        _ => Err(ProgramError::InvalidInstructionData.into()),
    }
}

fn dispatch<T: Variant>(
    tag: u8,
    first: Acct,
    second: Option<Acct>,
    payload: &[u8],
) -> Result<(), u64> {
    match (tag, second) {
        (TAG_REGISTER, None) => register::<T>(first, payload),
        (TAG_EXPAND, None) => expand::<T>(first),
        (TAG_VERIFY, None) => T::verify(ready_epk::<T>(&first)?, payload),
        (TAG_VERIFY_BEGIN, Some(key)) => session::<T>(first, key, Some(payload)),
        (TAG_VERIFY_CONTINUE, Some(key)) => session::<T>(first, key, None),
        _ => Err(ProgramError::InvalidInstructionData.into()),
    }
}

/// The per-variant surface: registration, verify, and the measured compute
/// costs that size the resumable loops.
trait Variant {
    const ID: u8;
    const PUBKEY_LEN: usize;
    const PREPARED_LEN: usize;
    const WORKSPACE_LEN: usize;
    const STEPS: usize;
    /// Compute for the λ unit and the finish unit (measured, with margin).
    const LAMBDA_CU: u64;
    const FINISH_CU: u64;
    /// Initial estimate for one P row (the costliest, row 0).
    const ROW_CU: u64;
    fn prepare_p3(cpk: &[u8], out: &mut [u8]) -> Result<(), ProgramError>;
    fn expand_while(
        seed: &[u8; 16],
        out: &mut [u8],
        first: usize,
        keep_going: impl FnMut() -> bool,
    ) -> Result<usize, ProgramError>;
    fn verify(epk: &[u8], payload: &[u8]) -> Result<(), u64>;
    /// Start a verify; returns `SHAKE256(message)` (48 B).
    fn begin(ws: &mut [u8], payload: &[u8]) -> Result<[u8; 48], u64>;
    fn step(epk: &[u8], ws: &mut [u8], budget: impl FnMut(Unit) -> bool) -> Result<Status, u64>;
}

macro_rules! variant {
    ($T:ident, $id:literal, $Pk:ident, $Sig:ident, $Prep:ident, $Ws:ident,
     $PK:ident, $SIG:ident, $PREP:ident, $WS:ident, $STEPS:ident,
     lambda: $lam:expr, finish: $fin:expr, row: $row:expr) => {
        struct $T;
        impl Variant for $T {
            const ID: u8 = $id;
            const PUBKEY_LEN: usize = $PK;
            const PREPARED_LEN: usize = $PREP;
            const WORKSPACE_LEN: usize = $WS;
            const STEPS: usize = $STEPS;
            const LAMBDA_CU: u64 = $lam;
            const FINISH_CU: u64 = $fin;
            const ROW_CU: u64 = $row;
            fn prepare_p3(cpk: &[u8], out: &mut [u8]) -> Result<(), ProgramError> {
                $Pk::try_from_slice(cpk)?.prepare_p3_into(out.try_into().unwrap())
            }
            fn expand_while(
                seed: &[u8; 16],
                out: &mut [u8],
                first: usize,
                keep_going: impl FnMut() -> bool,
            ) -> Result<usize, ProgramError> {
                $Pk::expand_steps_while(seed, out.try_into().unwrap(), first, keep_going)
            }
            fn verify(epk: &[u8], payload: &[u8]) -> Result<(), u64> {
                let prepared = $Prep::try_from_slice(epk)?;
                let (sig, msg) = payload
                    .split_first_chunk::<$SIG>()
                    .ok_or(ProgramError::InvalidInstructionData)?;
                // SAFETY: this program has no allocator, so nothing else uses
                // the heap; the transaction must request enough of it.
                let ws = unsafe { heap::<$Ws>() };
                if $Sig::from_ref(sig).verify_with_prepared(msg, prepared, ws) {
                    Ok(())
                } else {
                    Err(ERR_VERIFY_FAILED)
                }
            }
            fn begin(ws: &mut [u8], payload: &[u8]) -> Result<[u8; 48], u64> {
                let (sig, msg) = payload
                    .split_first_chunk::<$SIG>()
                    .ok_or(ProgramError::InvalidInstructionData)?;
                // SAFETY: account data is 8-aligned and exactly the workspace
                // size (checked by the caller); any bytes are a valid workspace.
                let ws = unsafe { $Ws::from_ptr(ws.as_mut_ptr()) };
                $Sig::from_ref(sig).begin_verify(msg, ws);
                Ok(*ws.message_digest())
            }
            fn step(
                epk: &[u8],
                ws: &mut [u8],
                budget: impl FnMut(Unit) -> bool,
            ) -> Result<Status, u64> {
                let prepared = $Prep::try_from_slice(epk)?;
                // SAFETY: as in `begin`.
                let ws = unsafe { $Ws::from_ptr(ws.as_mut_ptr()) };
                Ok(prepared.verify_step(ws, budget))
            }
        }
    };
}

// Unit costs measured with Mollusk (cu-trace build), plus margin.
variant!(Mayo1, 1, Mayo1Pubkey, Mayo1Signature, Mayo1PreparedPubkey, Mayo1Workspace,
    MAYO1_PUBKEY_LEN, MAYO1_SIGNATURE_LEN, MAYO1_PREPARED_PUBKEY_LEN, MAYO1_WORKSPACE_LEN,
    MAYO1_EXPAND_STEPS, lambda: 310_000, finish: 220_000, row: 25_000);
variant!(Mayo2, 2, Mayo2Pubkey, Mayo2Signature, Mayo2PreparedPubkey, Mayo2Workspace,
    MAYO2_PUBKEY_LEN, MAYO2_SIGNATURE_LEN, MAYO2_PREPARED_PUBKEY_LEN, MAYO2_WORKSPACE_LEN,
    MAYO2_EXPAND_STEPS, lambda: 245_000, finish: 50_000, row: 12_000);
variant!(Mayo3, 3, Mayo3Pubkey, Mayo3Signature, Mayo3PreparedPubkey, Mayo3Workspace,
    MAYO3_PUBKEY_LEN, MAYO3_SIGNATURE_LEN, MAYO3_PREPARED_PUBKEY_LEN, MAYO3_WORKSPACE_LEN,
    MAYO3_EXPAND_STEPS, lambda: 600_000, finish: 500_000, row: 45_000);

fn register<T: Variant>(acct: Acct, cpk: &[u8]) -> Result<(), u64> {
    if !acct.is_signer {
        return Err(ProgramError::MissingRequiredSignature.into());
    }
    if !acct.is_writable {
        return Err(ProgramError::InvalidAccountData.into());
    }
    if acct.data.len() != KEY_HEADER_LEN + T::PREPARED_LEN || cpk.len() != T::PUBKEY_LEN {
        return Err(ProgramError::InvalidAccountData.into());
    }
    let (header, epk) = acct.data.split_at_mut(KEY_HEADER_LEN);
    if header[0] != KEY_EMPTY {
        return Err(ERR_ALREADY_REGISTERED);
    }
    header[0] = KEY_EXPANDING;
    header[1] = T::ID;
    header[4..8].copy_from_slice(&0u32.to_le_bytes());
    header[8..24].copy_from_slice(&cpk[..16]);
    T::prepare_p3(cpk, epk)?;
    run_expansion::<T>(header, epk)
}

fn expand<T: Variant>(acct: Acct) -> Result<(), u64> {
    if !acct.is_writable || acct.data.len() != KEY_HEADER_LEN + T::PREPARED_LEN {
        return Err(ProgramError::InvalidAccountData.into());
    }
    let (header, epk) = acct.data.split_at_mut(KEY_HEADER_LEN);
    if header[1] != T::ID {
        return Err(ERR_WRONG_VARIANT);
    }
    match header[0] {
        KEY_EXPANDING => run_expansion::<T>(header, epk),
        KEY_READY => Ok(()),
        _ => Err(ERR_NOT_READY),
    }
}

/// Expand from the stored cursor while compute remains: before each run of
/// steps, continue only if the remaining budget covers the most expensive
/// run seen so far plus the epilogue reserve.
fn run_expansion<T: Variant>(header: &mut [u8], epk: &mut [u8]) -> Result<(), u64> {
    let mut seed = [0u8; 16];
    seed.copy_from_slice(&header[8..24]);
    let cursor = u32::from_le_bytes(header[4..8].try_into().unwrap()) as usize;
    let mut last = remaining_cu();
    let mut run_cost = 0u64;
    let done = T::expand_while(&seed, epk, cursor, || {
        let now = remaining_cu();
        run_cost = run_cost.max(last.saturating_sub(now));
        last = now;
        now >= CU_RESERVE + run_cost
    })?;
    let cursor = cursor + done;
    header[4..8].copy_from_slice(&(cursor as u32).to_le_bytes());
    if cursor == T::STEPS {
        header[0] = KEY_READY;
    }
    Ok(())
}

/// The ready prepared key in a key account.
fn ready_epk<'a, T: Variant>(acct: &'a Acct) -> Result<&'a [u8], u64> {
    if acct.data.len() != KEY_HEADER_LEN + T::PREPARED_LEN {
        return Err(ProgramError::InvalidAccountData.into());
    }
    if acct.data[1] != T::ID {
        return Err(ERR_WRONG_VARIANT);
    }
    if acct.data[0] != KEY_READY {
        return Err(ERR_NOT_READY);
    }
    Ok(&acct.data[KEY_HEADER_LEN..])
}

/// `VerifyBegin` (with `payload`) or `VerifyContinue` (without).
fn session<T: Variant>(sess: Acct, key: Acct, payload: Option<&[u8]>) -> Result<(), u64> {
    if !sess.is_writable || sess.data.len() != SESSION_HEADER_LEN + T::WORKSPACE_LEN {
        return Err(ProgramError::InvalidAccountData.into());
    }
    let epk = ready_epk::<T>(&key)?;
    let (header, ws) = sess.data.split_at_mut(SESSION_HEADER_LEN);
    match payload {
        Some(payload) => {
            if !sess.is_signer {
                return Err(ProgramError::MissingRequiredSignature.into());
            }
            header.fill(0);
            header[1] = T::ID;
            header[8..40].copy_from_slice(key.key);
            let digest = T::begin(ws, payload)?;
            header[40..88].copy_from_slice(&digest);
            header[0] = SESSION_PENDING;
        }
        None => {
            if header[1] != T::ID {
                return Err(ERR_WRONG_VARIANT);
            }
            if &header[8..40] != key.key {
                return Err(ERR_WRONG_KEY);
            }
        }
    }
    match header[0] {
        SESSION_PENDING => {}
        SESSION_ACCEPTED => return Ok(()),
        SESSION_REJECTED => return Err(ERR_VERIFY_FAILED),
        _ => return Err(ERR_NOT_READY),
    }
    // Run units while the remaining compute covers the next one. Rows are
    // timed as they run; λ and finish use the measured per-variant costs.
    let mut last = remaining_cu();
    let mut row_cost = T::ROW_CU;
    let mut prev = None;
    let status = T::step(epk, ws, |unit| {
        let now = remaining_cu();
        if prev == Some(Unit::Row) {
            row_cost = row_cost.max(last.saturating_sub(now));
        }
        last = now;
        prev = Some(unit);
        let need = match unit {
            Unit::Lambda => T::LAMBDA_CU,
            Unit::Row => row_cost,
            Unit::Finish => T::FINISH_CU,
        };
        now >= need + CU_RESERVE + CHECK_CU
    })?;
    match status {
        Status::Pending => Ok(()),
        Status::Accepted => {
            header[0] = SESSION_ACCEPTED;
            Ok(())
        }
        Status::Rejected => {
            header[0] = SESSION_REJECTED;
            Err(ERR_VERIFY_FAILED)
        }
    }
}

/// The SBF heap as a `W`.
///
/// # Safety
///
/// Nothing else may use the heap, and it must be at least `size_of::<W>()`.
unsafe fn heap<W>() -> &'static mut W {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe { &mut *(HEAP_START as *mut W) }
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    {
        unreachable!("host builds never execute the entrypoint")
    }
}
