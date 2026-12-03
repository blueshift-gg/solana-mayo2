//! Pure-Rust **MAYO (NIST Round 3) signature verification** for
//! **MAYO-1**, **MAYO-2** and **MAYO-3**, optimised for Solana SBF.
//!
//! The crate is `no_std` and allocation-free on SBF, and ports Verify
//! step-for-step from the official [MAYO-C] Round 3 reference (`mayo.c`,
//! `generic_arithmetic.h`), so verifiers agree bit-for-bit with every other
//! conforming implementation — essential for on-chain consensus.
//!
//! [MAYO-C]: https://github.com/PQCMayo/MAYO-C
//!
//! | set    | NIST | compact pk | signature | prepared pk | verify workspace |
//! |--------|------|-----------:|----------:|------------:|-----------------:|
//! | MAYO-1 | L1   |    1 456 B |     464 B |   156 640 B |          ~61 KiB |
//! | MAYO-2 | L1   |    2 928 B |     239 B |   119 712 B |          ~26 KiB |
//! | MAYO-3 | L3   |    2 986 B |     681 B |   393 176 B |         ~113 KiB |
//!
//! # Quick start (host)
//!
//! ```ignore
//! use solana_mayo::{Mayo2Pubkey, Mayo2Signature};
//!
//! let pubkey = Mayo2Pubkey::try_from(&pk_bytes[..])?;
//! let signature = Mayo2Signature::try_from(&sig_bytes[..])?;
//! assert!(signature.verify(message, &pubkey));
//! ```
//!
//! # On chain
//!
//! A compact key expands (AES-128-CTR over 117–376 KB) into a **prepared**
//! key that lives in an account; every later verify borrows it zero-copy.
//! The expansion is too large for one instruction, so it is resumable in
//! steps — see [`Mayo2Pubkey::prepare_p3_into`] and
//! [`Mayo2Pubkey::expand_steps_while`].
//!
//! Verify needs a caller-owned [`Mayo2Workspace`]. For a one-shot verify
//! point it at the SBF heap ([`Mayo2Signature::verify_with_prepared`]; fits
//! one transaction for MAYO-2). MAYO-1 and MAYO-3 exceed the 1.4M CU
//! transaction cap, so keep the workspace in an account and resume it:
//! [`Mayo3Signature::begin_verify`], then [`Mayo3PreparedPubkey::verify_step`]
//! once per transaction until it stops returning [`Status::Pending`].
//!
//! # Security notes
//!
//! - **Not audited.** Use at your own risk.
//! - Verification touches public data only (signature, key, message) and
//!   is deliberately **not** constant-time.

#![cfg_attr(not(test), no_std)]

use solana_program_error::ProgramError;

mod aes;
mod codec;
mod expand;
mod gf16;
pub mod params;
mod verify;

pub use params::{LAMBDA_SEED_BYTES, PK_SEED_BYTES};
pub use verify::{Status, Unit, Workspace};

/// AES blocks per run in `expand_steps_while` (one AES-CTR call and one
/// budget check each): long enough to amortise the call, short enough that
/// a budget-limited instruction wastes little at its end.
pub const EXPAND_RUN_BLOCKS: usize = 24;

macro_rules! mayo_variant {
    (
        name: $name:literal,
        params: $p:ident,
        Pubkey: $Pubkey:ident,
        Signature: $Signature:ident,
        Prepared: $Prepared:ident,
        Workspace: $Ws:ident,
        PUBKEY_LEN: $PK_LEN:ident,
        SIGNATURE_LEN: $SIG_LEN:ident,
        PREPARED_LEN: $PREP_LEN:ident,
        WORKSPACE_LEN: $WS_LEN:ident,
        EXPAND_STEPS: $STEPS:ident $(,)?
    ) => {
        #[doc = concat!("Compact ", $name, " public key length (`pk_seed ‖ P3`).")]
        pub const $PK_LEN: usize = params::$p::PUBKEY_LEN;
        #[doc = concat!($name, " signature length (`encode(s) ‖ salt`).")]
        pub const $SIG_LEN: usize = params::$p::SIGNATURE_LEN;
        #[doc = concat!("Prepared (expanded, bit-sliced) ", $name, " public key length.")]
        pub const $PREP_LEN: usize = params::$p::PREPARED_LEN;
        #[doc = concat!("Bytes of scratch one ", $name, " verify needs (see [`", stringify!($Ws), "`]).")]
        pub const $WS_LEN: usize = <$Ws>::LEN;
        #[doc = concat!("Resumable expansion steps covering ", $name, "'s `P1 ‖ P2`.")]
        pub const $STEPS: usize = params::$p::EXPAND_STEPS;

        #[doc = concat!("Verify scratch for ", $name, ". Caller-owned: on SBF point it at the heap ")]
        #[doc = "with [`Workspace::from_ptr`]; on the host [`Box`](alloc::boxed::Box) it."]
        pub type $Ws = verify::Workspace<
            { params::$p::N },
            { params::$p::K },
            { params::$p::L },
            { params::$p::KS },
        >;

        #[doc = concat!("Wire-encoded ", $name, " compact public key.")]
        ///
        /// `#[repr(transparent)]`, so a byte array can be borrowed as a key
        /// without a copy via `from_ref`.
        #[derive(Clone, Eq, PartialEq)]
        #[repr(transparent)]
        pub struct $Pubkey([u8; $PK_LEN]);

        impl From<[u8; $PK_LEN]> for $Pubkey {
            fn from(value: [u8; $PK_LEN]) -> Self {
                Self(value)
            }
        }

        impl TryFrom<&[u8]> for $Pubkey {
            type Error = ProgramError;
            fn try_from(value: &[u8]) -> Result<Self, Self::Error> {
                value.try_into().map(Self).map_err(|_| ProgramError::InvalidArgument)
            }
        }

        impl $Pubkey {
            /// Borrow a fixed-size array as a key, no copy.
            pub const fn from_ref(bytes: &[u8; $PK_LEN]) -> &Self {
                // SAFETY: `#[repr(transparent)]` over the array.
                unsafe { &*(bytes as *const [u8; $PK_LEN] as *const Self) }
            }

            /// Borrow a slice as a key, length-checked, no copy.
            pub fn try_from_slice(bytes: &[u8]) -> Result<&Self, ProgramError> {
                let array: &[u8; $PK_LEN] =
                    bytes.try_into().map_err(|_| ProgramError::InvalidArgument)?;
                Ok(Self::from_ref(array))
            }

            /// Wrap a buffer without validation (every byte string is a key).
            pub const fn from_bytes(value: [u8; $PK_LEN]) -> Self {
                Self(value)
            }

            /// The raw wire encoding.
            pub const fn as_bytes(&self) -> &[u8; $PK_LEN] {
                &self.0
            }

            /// The 16-byte AES seed that `P1 ‖ P2` expand from.
            pub fn pk_seed(&self) -> &[u8; PK_SEED_BYTES] {
                self.0.first_chunk().unwrap()
            }

            /// Fully expand this key into `out` (P3 plus every `P1 ‖ P2`
            /// step). Equivalent to [`prepare_p3_into`](Self::prepare_p3_into)
            /// followed by [`expand_steps_into`](Self::expand_steps_into)
            /// over all steps. Too expensive for one SBF instruction; on chain,
            /// split it with those two.
            ///
            /// `Err(InvalidArgument)` if `out` is not 8-byte aligned.
            pub fn prepare_into(&self, out: &mut [u8; $PREP_LEN]) -> Result<(), ProgramError> {
                self.prepare_p3_into(out)?;
                Self::expand_steps_into(self.pk_seed(), out, 0, $STEPS)
            }

            /// Write the bit-sliced `P3` block of the prepared key (the tail
            /// `P3_VECS` m-vecs of `out`). Cheap; the first registration step.
            pub fn prepare_p3_into(&self, out: &mut [u8; $PREP_LEN]) -> Result<(), ProgramError> {
                use params::$p::*;
                let cells = cells_mut::<{ L }>(out)?;
                expand::expand_p3::<{ L }>(&self.0[PK_SEED_BYTES..], M_BYTES, &mut cells[P1_VECS + P2_VECS..]);
                Ok(())
            }

            /// Expand `count` `P1 ‖ P2` steps starting at step `first` (of
            #[doc = concat!("[`", stringify!($STEPS), "`]) into `out`. Steps are independent, so")]
            /// a registration can resume from any step in a later
            /// instruction. Each step is one AES-CTR seek plus
            /// `EXPAND_STEP_VECS` m-vec transposes.
            ///
            /// `Err(InvalidArgument)` on a range past the last step or an
            /// unaligned `out`.
            pub fn expand_steps_into(
                pk_seed: &[u8; PK_SEED_BYTES],
                out: &mut [u8; $PREP_LEN],
                first: usize,
                count: usize,
            ) -> Result<(), ProgramError> {
                use params::$p::*;
                let end = first.checked_add(count).ok_or(ProgramError::InvalidArgument)?;
                if end > EXPAND_STEPS {
                    return Err(ProgramError::InvalidArgument);
                }
                let cells = cells_mut::<{ L }>(out)?;
                let rk = aes::aes128_key_schedule(pk_seed);
                let a = first * EXPAND_STEP_VECS;
                let b = (end * EXPAND_STEP_VECS).min(P1_VECS + P2_VECS);
                expand::expand_p12::<{ L }>(&rk, a, M_BYTES, &mut cells[a..b]);
                Ok(())
            }
        }

        impl $Pubkey {
            /// Expand `P1 ‖ P2` steps from step `first` while `keep_going()`
            /// returns `true` (asked before every run of about
            /// [`EXPAND_RUN_BLOCKS`](crate::EXPAND_RUN_BLOCKS) AES blocks), up
            /// to the last step.
            /// Returns the number of steps expanded. One AES key schedule for
            /// the whole run, so an on-chain caller can check its remaining
            /// compute between steps and stop right at its budget.
            ///
            /// `Err(InvalidArgument)` if `first` is past the last step or
            /// `out` is unaligned.
            pub fn expand_steps_while(
                pk_seed: &[u8; PK_SEED_BYTES],
                out: &mut [u8; $PREP_LEN],
                first: usize,
                mut keep_going: impl FnMut() -> bool,
            ) -> Result<usize, ProgramError> {
                use params::$p::*;
                if first > EXPAND_STEPS {
                    return Err(ProgramError::InvalidArgument);
                }
                let cells = cells_mut::<{ L }>(out)?;
                let rk = aes::aes128_key_schedule(pk_seed);
                let mut step = first;
                while step < EXPAND_STEPS && keep_going() {
                    const RUN: usize = {
                        let r = EXPAND_RUN_BLOCKS * 16 / (EXPAND_STEP_VECS * M_BYTES);
                        if r == 0 { 1 } else { r }
                    };
                    let n = RUN.min(EXPAND_STEPS - step);
                    let a = step * EXPAND_STEP_VECS;
                    let b = ((step + n) * EXPAND_STEP_VECS).min(P1_VECS + P2_VECS);
                    expand::expand_p12::<{ L }>(&rk, a, M_BYTES, &mut cells[a..b]);
                    step += n;
                }
                Ok(step - first)
            }
        }

        #[doc = concat!("Wire-encoded ", $name, " signature.")]
        #[derive(Clone, Eq, PartialEq)]
        #[repr(transparent)]
        pub struct $Signature([u8; $SIG_LEN]);

        impl From<[u8; $SIG_LEN]> for $Signature {
            fn from(value: [u8; $SIG_LEN]) -> Self {
                Self(value)
            }
        }

        impl TryFrom<&[u8]> for $Signature {
            type Error = ProgramError;
            fn try_from(value: &[u8]) -> Result<Self, Self::Error> {
                value.try_into().map(Self).map_err(|_| ProgramError::InvalidArgument)
            }
        }

        impl $Signature {
            const SHAPE: verify::Shape = verify::Shape {
                f_tail: params::$p::F_TAIL,
                m: params::$p::M,
                s_bytes: params::$p::S_BYTES,
                m_bytes: params::$p::M_BYTES,
                digest_bytes: params::$p::DIGEST_BYTES,
                salt_bytes: params::$p::SALT_BYTES,
            };
            const SLOTS: [u8; params::$p::KS] =
                params::whip_slots::<{ params::$p::KS }>(&params::$p::WHIP_POS);

            /// Borrow a fixed-size array as a signature, no copy.
            pub const fn from_ref(bytes: &[u8; $SIG_LEN]) -> &Self {
                // SAFETY: `#[repr(transparent)]` over the array.
                unsafe { &*(bytes as *const [u8; $SIG_LEN] as *const Self) }
            }

            /// Borrow a slice as a signature, length-checked, no copy.
            pub fn try_from_slice(bytes: &[u8]) -> Result<&Self, ProgramError> {
                let array: &[u8; $SIG_LEN] =
                    bytes.try_into().map_err(|_| ProgramError::InvalidArgument)?;
                Ok(Self::from_ref(array))
            }

            /// Wrap a buffer without validation.
            pub const fn from_bytes(value: [u8; $SIG_LEN]) -> Self {
                Self(value)
            }

            /// The raw wire encoding.
            pub const fn as_bytes(&self) -> &[u8; $SIG_LEN] {
                &self.0
            }

            /// Verify against a prepared key, using `ws` as scratch.
            /// Returns `false` on any mismatch; never panics.
            #[inline(never)]
            pub fn verify_with_prepared(
                &self,
                message: &[u8],
                prepared: &$Prepared,
                ws: &mut $Ws,
            ) -> bool {
                use params::$p::*;
                verify::verify_prepared::<{ N }, { V }, { O }, { K }, { L }, { KS }>(
                    &Self::SHAPE,
                    &Self::SLOTS,
                    prepared.cells(),
                    message,
                    &self.0,
                    ws,
                )
            }

            /// Start a verify that is resumed across instructions (or
            /// transactions): hash, derive `t` and the λ seed, decode `s` into
            /// `ws`. Then call
            #[doc = concat!("[`", stringify!($Prepared), "::verify_step`] until it is no longer")]
            /// [`Status::Pending`]. `ws` must stay where the steps can reach it
            /// (e.g. an account); everything the remaining steps need is in it.
            pub fn begin_verify(&self, message: &[u8], ws: &mut $Ws) {
                verify::begin(&Self::SHAPE, message, &self.0, ws);
            }

            /// Test hook (not API): the packed bytes of `P*(s) + L(s)` and of
            /// `t`. The signature is valid iff they are equal.
            #[doc(hidden)]
            pub fn __public_map(
                &self,
                message: &[u8],
                prepared: &$Prepared,
                ws: &mut $Ws,
            ) -> ([u64; params::$p::L], [u64; params::$p::L]) {
                use params::$p::*;
                let (y, t) = verify::public_map::<{ N }, { V }, { O }, { K }, { L }, { KS }>(
                    &Self::SHAPE,
                    &Self::SLOTS,
                    prepared.cells(),
                    message,
                    &self.0,
                    ws,
                );
                (gf16::to_packed(&y), gf16::to_packed(&t))
            }

            /// Host-only convenience: expand `pubkey` and verify, allocating
            /// the prepared key and workspace on the heap. Always `false` on
            /// SBF — there, register the key once and use
            /// [`verify_with_prepared`](Self::verify_with_prepared).
            pub fn verify(&self, message: &[u8], pubkey: &$Pubkey) -> bool {
                #[cfg(any(target_arch = "bpf", target_os = "solana"))]
                {
                    let _ = (message, pubkey);
                    false
                }
                #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
                {
                    let prepared = $Prepared::new_boxed(pubkey);
                    let mut ws = alloc_workspace::<$Ws>();
                    self.verify_with_prepared(message, &prepared, &mut ws)
                }
            }
        }

        #[doc = concat!("Verification-ready (expanded, bit-sliced) ", $name, " public key.")]
        ///
        /// `P1 ‖ P2 ‖ P3` with every m-vec transposed into the bit-sliced
        /// layout the verifier works in. A **crate-specific** format: other
        /// MAYO implementations store the packed form (or re-derive `P1`,
        /// `P2` from the seed on every verify). The compact key stays the
        /// interoperability boundary.
        ///
        /// `#[repr(C, align(8))]` so the bytes can be read as u64 limbs in
        /// place. Never move one by value on SBF (it is far larger than a
        /// stack frame): borrow it from account data with
        /// [`try_from_slice`](Self::try_from_slice).
        #[repr(C, align(8))]
        pub struct $Prepared {
            epk: [u8; $PREP_LEN],
        }

        impl $Prepared {
            /// The canonical byte image (zero-copy).
            pub const fn as_bytes(&self) -> &[u8; $PREP_LEN] {
                &self.epk
            }

            /// Borrow an aligned byte blob as a prepared key (zero-copy).
            ///
            /// # Safety
            ///
            /// `bytes` must be 8-byte aligned (Solana account data is).
            pub const unsafe fn from_ref(bytes: &[u8; $PREP_LEN]) -> &Self {
                unsafe { &*(bytes as *const [u8; $PREP_LEN] as *const Self) }
            }

            /// Length- and alignment-checked [`from_ref`](Self::from_ref).
            pub fn try_from_slice(bytes: &[u8]) -> Result<&Self, ProgramError> {
                let array: &[u8; $PREP_LEN] =
                    bytes.try_into().map_err(|_| ProgramError::InvalidArgument)?;
                if !(array.as_ptr() as usize).is_multiple_of(8) {
                    return Err(ProgramError::InvalidArgument);
                }
                // SAFETY: alignment checked above.
                Ok(unsafe { Self::from_ref(array) })
            }

            fn cells(&self) -> &[[u64; params::$p::L]] {
                // SAFETY: 8-aligned (`repr(align(8))`), length is a whole
                // number of m-vecs.
                unsafe {
                    core::slice::from_raw_parts(
                        self.epk.as_ptr() as *const [u64; params::$p::L],
                        params::$p::EPK_VECS,
                    )
                }
            }

            /// Resume a verify started with
            #[doc = concat!("[`", stringify!($Signature), "::begin_verify`] against this key, running")]
            /// units of work while `budget(unit)` returns `true` (asked before
            /// each unit). Returns [`Status::Pending`] if it stopped early;
            /// call again — with the same `ws` and key — to continue. A
            /// finished `ws` keeps returning its result.
            ///
            /// The caller must use the same key for every step of one verify:
            /// the workspace does not record which key it was walking.
            pub fn verify_step(&self, ws: &mut $Ws, budget: impl FnMut(Unit) -> bool) -> Status {
                use params::$p::*;
                verify::step::<{ N }, { V }, { O }, { K }, { L }, { KS }>(
                    &$Signature::SHAPE,
                    &$Signature::SLOTS,
                    self.cells(),
                    ws,
                    budget,
                )
            }

            /// Test hook (not API): the bit-sliced m-vecs `P1 ‖ P2 ‖ P3`.
            #[doc(hidden)]
            pub fn __cells(&self) -> &[[u64; params::$p::L]] {
                self.cells()
            }

            /// Host-only: expand `pubkey` into a heap-allocated prepared key.
            #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
            pub fn new_boxed(pubkey: &$Pubkey) -> alloc::boxed::Box<Self> {
                let mut b = alloc_workspace::<Self>();
                pubkey.prepare_into(&mut b.epk).expect("boxed prepared key is aligned");
                b
            }
        }

        const _: () = assert!(core::mem::size_of::<$Prepared>() == $PREP_LEN);
    };
}

/// View an aligned prepared-key buffer as m-vecs.
fn cells_mut<const L: usize>(out: &mut [u8]) -> Result<&mut [[u64; L]], ProgramError> {
    if !(out.as_ptr() as usize).is_multiple_of(8) || !out.len().is_multiple_of(8 * L) {
        return Err(ProgramError::InvalidArgument);
    }
    // SAFETY: aligned and a whole number of `[u64; L]`.
    Ok(unsafe {
        core::slice::from_raw_parts_mut(out.as_mut_ptr() as *mut [u64; L], out.len() / (8 * L))
    })
}

#[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
extern crate alloc;

/// Heap-allocate a `T` that is valid for any bit pattern, without building
/// it on the stack first.
#[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
fn alloc_workspace<T>() -> alloc::boxed::Box<T> {
    // SAFETY: only instantiated with `Workspace` / prepared-key types,
    // which are plain integers / raw pointers (any bit pattern is valid).
    unsafe { alloc::boxed::Box::<T>::new_zeroed().assume_init() }
}

mayo_variant! {
    name: "MAYO-1",
    params: mayo1,
    Pubkey: Mayo1Pubkey,
    Signature: Mayo1Signature,
    Prepared: Mayo1PreparedPubkey,
    Workspace: Mayo1Workspace,
    PUBKEY_LEN: MAYO1_PUBKEY_LEN,
    SIGNATURE_LEN: MAYO1_SIGNATURE_LEN,
    PREPARED_LEN: MAYO1_PREPARED_PUBKEY_LEN,
    WORKSPACE_LEN: MAYO1_WORKSPACE_LEN,
    EXPAND_STEPS: MAYO1_EXPAND_STEPS,
}

mayo_variant! {
    name: "MAYO-2",
    params: mayo2,
    Pubkey: Mayo2Pubkey,
    Signature: Mayo2Signature,
    Prepared: Mayo2PreparedPubkey,
    Workspace: Mayo2Workspace,
    PUBKEY_LEN: MAYO2_PUBKEY_LEN,
    SIGNATURE_LEN: MAYO2_SIGNATURE_LEN,
    PREPARED_LEN: MAYO2_PREPARED_PUBKEY_LEN,
    WORKSPACE_LEN: MAYO2_WORKSPACE_LEN,
    EXPAND_STEPS: MAYO2_EXPAND_STEPS,
}

mayo_variant! {
    name: "MAYO-3",
    params: mayo3,
    Pubkey: Mayo3Pubkey,
    Signature: Mayo3Signature,
    Prepared: Mayo3PreparedPubkey,
    Workspace: Mayo3Workspace,
    PUBKEY_LEN: MAYO3_PUBKEY_LEN,
    SIGNATURE_LEN: MAYO3_SIGNATURE_LEN,
    PREPARED_LEN: MAYO3_PREPARED_PUBKEY_LEN,
    WORKSPACE_LEN: MAYO3_WORKSPACE_LEN,
    EXPAND_STEPS: MAYO3_EXPAND_STEPS,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_wrong_length_inputs() {
        assert!(Mayo1Pubkey::try_from(&[0u8; 10][..]).is_err());
        assert!(Mayo2Signature::try_from(&[0u8; 10][..]).is_err());
    }

    #[test]
    fn rejects_all_zero_inputs() {
        let pk = Mayo2Pubkey::from_bytes([0u8; MAYO2_PUBKEY_LEN]);
        let sig = Mayo2Signature::from_bytes([0u8; MAYO2_SIGNATURE_LEN]);
        assert!(!sig.verify(b"msg", &pk));
        let pk = Mayo1Pubkey::from_bytes([0u8; MAYO1_PUBKEY_LEN]);
        let sig = Mayo1Signature::from_bytes([0u8; MAYO1_SIGNATURE_LEN]);
        assert!(!sig.verify(b"msg", &pk));
    }

    // One-shot verify heap budgets: MAYO-2 fits the default 32 KiB heap,
    // MAYO-1 / MAYO-3 need a 64 / 128 KiB heap request.
    const _: () = assert!(MAYO2_WORKSPACE_LEN <= 32 * 1024);
    const _: () = assert!(MAYO1_WORKSPACE_LEN <= 64 * 1024);
    const _: () = assert!(MAYO3_WORKSPACE_LEN <= 128 * 1024);
}
