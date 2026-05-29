//! Pure-Rust **MAYO-2 (Round 2) signature verification**, optimised for
//! Solana SBF.
//!
//! Implements Verify for the MAYO multivariate signature scheme,
//! parameter set MAYO-2 (NIST L1). The crate is `no_std`,
//! allocation-free, and ports the algorithm step-for-step from the
//! official [MAYO-C] Round 2 reference (`src/mayo.c`,
//! `arithmetic_fixed.h`, `generic_arithmetic.h`) — so verifiers agree
//! bit-for-bit, which is essential for on-chain consensus.
//!
//! [MAYO-C]: https://github.com/PQCMayo/MAYO-C
//!
//! # Quick start
//!
//! ```ignore
//! use solana_mayo::{Mayo2Pubkey, Mayo2Signature};
//!
//! let pubkey = Mayo2Pubkey::try_from(&pk_bytes[..])?;
//! let signature = Mayo2Signature::try_from(&sig_bytes[..])?;
//! let ok = signature.verify(message, &pubkey);
//! ```
//!
//! # Compatibility
//!
//! - **MAYO-2 only.** MAYO-1 / MAYO-3 / MAYO-5 are not supported by this
//!   crate (each parameter set picks different matrix shapes; sibling
//!   crates can mirror this one).
//! - **Verify only.** Key generation and signing are out of scope;
//!   produce keys and signatures with the MAYO reference (or any
//!   Round-2 spec-conforming implementation).
//! - The MAYO Round 2 spec / KAT vectors are taken as the authoritative
//!   reference.
//!
//! # Security notes
//!
//! - This crate is **not audited**. Use at your own risk for protecting
//!   anything of value.
//! - Verification operates on **public data only** (signature, pubkey,
//!   message) and is deliberately **not** constant-time — it short-
//!   circuits on decode failures and the final equality check, none of
//!   which leak secret information.

#![cfg_attr(not(test), no_std)]

use solana_program_error::ProgramError;

mod aes;
mod codec;
mod expand;
mod gf16;
pub mod params;
mod verify;

pub use params::{EPK_BYTES as MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN, MAYO2_SIGNATURE_LEN};

// --- Public API ----------------------------------------------------------

/// Wire-encoded MAYO-2 compact public key (`MAYO2_PUBKEY_LEN = 4912`
/// bytes: `pk_seed ‖ P3`).
///
/// `#[repr(transparent)]` so a `&[u8; MAYO2_PUBKEY_LEN]` can be
/// re-borrowed as `&Mayo2Pubkey` without a copy via
/// [`Mayo2Pubkey::from_ref`].
#[derive(Clone, Eq, PartialEq)]
#[repr(transparent)]
pub struct Mayo2Pubkey([u8; MAYO2_PUBKEY_LEN]);

impl From<[u8; MAYO2_PUBKEY_LEN]> for Mayo2Pubkey {
    fn from(value: [u8; MAYO2_PUBKEY_LEN]) -> Self {
        Self(value)
    }
}

impl TryFrom<&[u8]> for Mayo2Pubkey {
    type Error = ProgramError;
    fn try_from(value: &[u8]) -> Result<Self, Self::Error> {
        let bytes: [u8; MAYO2_PUBKEY_LEN] = value
            .try_into()
            .map_err(|_| ProgramError::InvalidArgument)?;
        Ok(Self(bytes))
    }
}

impl Mayo2Pubkey {
    /// Borrow a fixed-size array as a `&Mayo2Pubkey` with no copy.
    pub const fn from_ref(bytes: &[u8; MAYO2_PUBKEY_LEN]) -> &Self {
        // SAFETY: `#[repr(transparent)]` over `[u8; MAYO2_PUBKEY_LEN]`.
        unsafe { &*(bytes as *const [u8; MAYO2_PUBKEY_LEN] as *const Self) }
    }

    /// Borrow an arbitrary slice as a `&Mayo2Pubkey`, length-checked.
    pub fn try_from_slice(bytes: &[u8]) -> Result<&Self, ProgramError> {
        let array: &[u8; MAYO2_PUBKEY_LEN] = bytes
            .try_into()
            .map_err(|_| ProgramError::InvalidArgument)?;
        Ok(Self::from_ref(array))
    }

    /// Wrap a 4912-byte buffer without validation.
    pub const fn from_bytes(value: [u8; MAYO2_PUBKEY_LEN]) -> Self {
        Self(value)
    }

    /// Borrow the raw 4912-byte wire encoding.
    pub const fn as_bytes(&self) -> &[u8; MAYO2_PUBKEY_LEN] {
        &self.0
    }
}

/// Wire-encoded MAYO-2 signature (`MAYO2_SIGNATURE_LEN = 186` bytes:
/// nibble-packed `s ∈ F_q^{k·n}` followed by a 24-byte salt).
#[derive(Clone, Eq, PartialEq)]
#[repr(transparent)]
pub struct Mayo2Signature([u8; MAYO2_SIGNATURE_LEN]);

impl From<[u8; MAYO2_SIGNATURE_LEN]> for Mayo2Signature {
    fn from(value: [u8; MAYO2_SIGNATURE_LEN]) -> Self {
        Self(value)
    }
}

impl TryFrom<&[u8]> for Mayo2Signature {
    type Error = ProgramError;
    fn try_from(value: &[u8]) -> Result<Self, Self::Error> {
        let bytes: [u8; MAYO2_SIGNATURE_LEN] = value
            .try_into()
            .map_err(|_| ProgramError::InvalidArgument)?;
        Ok(Self(bytes))
    }
}

impl Mayo2Signature {
    /// Borrow a fixed-size array as a `&Mayo2Signature` with no copy.
    pub const fn from_ref(bytes: &[u8; MAYO2_SIGNATURE_LEN]) -> &Self {
        unsafe { &*(bytes as *const [u8; MAYO2_SIGNATURE_LEN] as *const Self) }
    }

    /// Borrow an arbitrary slice as a `&Mayo2Signature`, length-checked.
    pub fn try_from_slice(bytes: &[u8]) -> Result<&Self, ProgramError> {
        let array: &[u8; MAYO2_SIGNATURE_LEN] = bytes
            .try_into()
            .map_err(|_| ProgramError::InvalidArgument)?;
        Ok(Self::from_ref(array))
    }

    /// Wrap a 186-byte buffer without validation.
    pub const fn from_bytes(value: [u8; MAYO2_SIGNATURE_LEN]) -> Self {
        Self(value)
    }

    /// Borrow the raw 186-byte wire encoding.
    pub const fn as_bytes(&self) -> &[u8; MAYO2_SIGNATURE_LEN] {
        &self.0
    }

    /// Verify this signature over `message` against `pubkey`.
    ///
    /// Returns `false` on any failure mode (target mismatch). Never
    /// panics. Internally expands the public key once (AES-128-CTR over
    /// the 16-byte `pk_seed`), then evaluates the public quadratic map.
    /// For a registered pubkey, prefer
    /// [`verify_with_prepared`](Self::verify_with_prepared) — that path
    /// skips the AES-CTR work entirely (it's the bulk of raw-verify CU).
    #[inline(never)]
    pub fn verify(&self, message: &[u8], pubkey: &Mayo2Pubkey) -> bool {
        verify_raw(&pubkey.0, message, &self.0)
    }

    /// Verify against a [`Mayo2PreparedPubkey`] — identical result to
    /// [`verify`](Self::verify) but skips `ExpandPK` (AES-128-CTR over
    /// ~101 KiB) by reading the already-expanded EPK from the prepared
    /// blob. Use this when the pubkey is registered on-chain.
    #[inline(never)]
    pub fn verify_with_prepared(&self, message: &[u8], prepared: &Mayo2PreparedPubkey) -> bool {
        verify_prepared(&prepared.epk, message, &self.0)
    }
}

/// Precomputed, verification-ready form of a MAYO-2 public key.
///
/// MAYO-2 has a small "compact" public key (`pk_seed ‖ P3` = 4912 B) and
/// a much larger "expanded" public key (`P1 ‖ P2 ‖ P3` = 106 272 B, i.e.
/// ~106 KiB). Every verify against a compact pubkey has to first
/// AES-128-CTR-derive the 101 376-byte `P1 ‖ P2` block from the seed —
/// that's ~6336 AES blocks, the bulk of raw-verify CU. On a blockchain
/// the same pubkey is verified many times over its lifetime and storage
/// is rent-paid, so it pays to do that expansion once and store the
/// result in an account.
///
/// Produce one with [`Mayo2Pubkey::prepare_into`] (on-chain at
/// registration, written straight into a 106 KiB account) or
/// [`Mayo2PreparedPubkey::from_bytes`] for a previously serialised /
/// compile-time-baked blob. The wire format
/// ([`MAYO2_PREPARED_PUBKEY_LEN`] bytes) is exactly the EPK byte image
/// (`P1 ‖ P2 ‖ P3` in m-vec form, little-endian limbs) and is **specific
/// to this crate** — not interoperable with other MAYO implementations
/// (which may keep P1/P2 derived on every verify).
///
/// `#[repr(C, align(8))]` so the byte image is 8-aligned and can be
/// reinterpreted as `&[u64]` without a copy in [`verify_with_prepared`].
// No `#[derive(Clone)]`: cloning the 106 KiB struct by value blows the
// 4 KiB SBF stack frame. The prepared pubkey is always borrowed in
// place (`from_ref`/`try_from_slice`) or written through `&mut`
// (`prepare_into`).
#[repr(C, align(8))]
pub struct Mayo2PreparedPubkey {
    epk: [u8; MAYO2_PREPARED_PUBKEY_LEN],
}

const _: () = assert!(
    core::mem::size_of::<Mayo2PreparedPubkey>() == MAYO2_PREPARED_PUBKEY_LEN,
    "prepared pubkey layout has unexpected padding",
);

impl Mayo2PreparedPubkey {
    /// Serialise to the canonical [`MAYO2_PREPARED_PUBKEY_LEN`]-byte
    /// little-endian blob (zero-copy: a borrow of the in-memory layout).
    pub const fn as_bytes(&self) -> &[u8; MAYO2_PREPARED_PUBKEY_LEN] {
        // SAFETY: `#[repr(C, align(8))]`, single byte-array field,
        // size statically asserted equal to `MAYO2_PREPARED_PUBKEY_LEN`.
        unsafe { &*(self as *const Self as *const [u8; MAYO2_PREPARED_PUBKEY_LEN]) }
    }

    /// Reconstruct an **owned** prepared pubkey from a serialised blob.
    /// Materialises the full 106 KiB struct by value — fine in a `const`
    /// context (evaluated at compile time, no stack frame) or off the
    /// SBF target (host has a large stack), **but must not be called at
    /// SBF runtime**: 106 KiB exceeds the 4 KiB SBF stack frame. For
    /// on-chain use, borrow the bytes in place via
    /// [`from_ref`](Self::from_ref) / [`try_from_slice`](Self::try_from_slice).
    ///
    /// `#[inline]` so this large-by-value function is codegen'd only at
    /// the host/const call sites that use it; the SBF linker never sees
    /// the symbol (it would otherwise trip the 4 KiB stack-offset check).
    #[inline]
    pub const fn from_bytes(bytes: [u8; MAYO2_PREPARED_PUBKEY_LEN]) -> Self {
        Self { epk: bytes }
    }

    /// Borrow a fixed-size byte blob as a `&Mayo2PreparedPubkey`
    /// (zero-copy).
    ///
    /// # Safety
    ///
    /// `bytes` must be **8-byte aligned**. Solana serialises both
    /// account data and instruction data on an 8-byte boundary, so a
    /// prepared blob stored at the start of either is aligned in
    /// practice; an arbitrary slice into an owned `Vec<u8>` may not be.
    pub const unsafe fn from_ref(bytes: &[u8; MAYO2_PREPARED_PUBKEY_LEN]) -> &Self {
        // SAFETY: caller asserts 8-byte alignment; layout is the
        // padding-free byte image of `Self` (static-asserted).
        unsafe { &*(bytes as *const [u8; MAYO2_PREPARED_PUBKEY_LEN] as *const Self) }
    }

    /// Length-checked [`from_ref`](Self::from_ref).
    ///
    /// # Safety
    ///
    /// Same 8-byte-alignment requirement as [`from_ref`].
    pub unsafe fn try_from_slice(bytes: &[u8]) -> Result<&Self, ProgramError> {
        let array: &[u8; MAYO2_PREPARED_PUBKEY_LEN] = bytes
            .try_into()
            .map_err(|_| ProgramError::InvalidArgument)?;
        Ok(unsafe { Self::from_ref(array) })
    }
}

impl Mayo2Pubkey {
    /// Decode this compact pubkey and write its expanded
    /// [`Mayo2PreparedPubkey`] form straight into `out`. Runs the
    /// AES-128-CTR `P1 ‖ P2` expansion and copies `P3` through. This is
    /// the intended on-chain registration path: run it **once** when a
    /// key is first seen, keep `out` in a 106 KiB account, and every
    /// later signature verifies via the cheap
    /// [`verify_with_prepared`](Mayo2Signature::verify_with_prepared).
    ///
    /// `out` must be **8-byte aligned** (Solana account data always is).
    /// `Err(InvalidArgument)` if not.
    pub fn prepare_into(
        &self,
        out: &mut [u8; MAYO2_PREPARED_PUBKEY_LEN],
    ) -> Result<(), ProgramError> {
        if !(out.as_ptr() as usize).is_multiple_of(8) {
            return Err(ProgramError::InvalidArgument);
        }
        expand::expand_pk(&self.0, out);
        Ok(())
    }
}

// --- Verify entrypoints --------------------------------------------------

/// Raw verify: expand the pubkey on the fly, then run `eval_public_map`.
///
/// The EPK is 106 KiB — far too large for the 4 KiB SBF stack. We write
/// it into the **caller's** buffer (an SBF-allocated arena passed in
/// from the entrypoint, e.g. the account-data tail or the input region
/// after the instruction data). To keep this crate self-contained at the
/// SBF call site, the entrypoint pattern is:
///
/// 1. Caller allocates a 106 KiB region (heap or account data).
/// 2. Caller calls `Mayo2Pubkey::prepare_into(region)` to expand.
/// 3. Caller calls `Mayo2Signature::verify_with_prepared(msg, region)`.
///
/// For host/test convenience, [`Mayo2Signature::verify`] does the
/// expansion on the **heap** (off SBF) — never call it from SBF code.
#[inline]
fn verify_raw(
    pk: &[u8; MAYO2_PUBKEY_LEN],
    message: &[u8],
    sig: &[u8; MAYO2_SIGNATURE_LEN],
) -> bool {
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        // On-chain users should call `prepare_into` + `verify_with_prepared`
        // explicitly so the 106 KiB EPK lives in an account they control,
        // not in a synthesised stack/heap buffer this crate has no way to
        // size against the caller's compute budget.
        let _ = (pk, message, sig);
        false
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    {
        extern crate alloc;
        use alloc::boxed::Box;
        // Heap-allocate a properly aligned 106 KiB EPK off SBF.
        #[repr(C, align(8))]
        struct AlignedEpk([u8; MAYO2_PREPARED_PUBKEY_LEN]);
        let mut epk = Box::new(AlignedEpk([0u8; MAYO2_PREPARED_PUBKEY_LEN]));
        expand::expand_pk(pk, &mut epk.0);
        verify_prepared(&epk.0, message, sig)
    }
}

/// Verify with the EPK already expanded into `epk` (must be 8-aligned).
/// All work after this is signature-dependent only.
///
/// CU breakdown of the ~537k Mollusk measurement (KAT vector 0, mode 1):
/// - `decode_signature` ............ ~2.2k CU
/// - `shake256_digest` (33-byte m) . ~10.3k CU
/// - `compute_target` .............. ~10.7k CU
/// - `eval_and_compare` ............ **~514k CU** (96% of verify)
///
/// Further wins would have to come out of `eval_and_compare`'s
/// fused bin walk (~13 000 cell × K bin-updates) or
/// `m_vec_multiply_bins`'s 14-step schedule (340 calls). Both have
/// been exhausted by direct optimisation — see
/// [SBF perf findings](../../README.md#findings-measured-on-sbf-and-counter-to-cpu-intuition)
/// in the README's optimisation journey for the reverted attempts.
#[inline]
fn verify_prepared(
    epk: &[u8; MAYO2_PREPARED_PUBKEY_LEN],
    message: &[u8],
    sig: &[u8; MAYO2_SIGNATURE_LEN],
) -> bool {
    let (s, salt) = codec::decode_signature(sig);
    let digest = codec::shake256_digest(message);
    let t = codec::compute_target(&digest, &salt);
    verify::eval_and_compare(epk, &s, &t)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_wrong_length_inputs() {
        assert!(Mayo2Pubkey::try_from(&[0u8; 10][..]).is_err());
        assert!(Mayo2Signature::try_from(&[0u8; 10][..]).is_err());
    }

    #[test]
    fn rejects_all_zero_inputs() {
        let pk = Mayo2Pubkey::from_bytes([0u8; MAYO2_PUBKEY_LEN]);
        let sig = Mayo2Signature::from_bytes([0u8; MAYO2_SIGNATURE_LEN]);
        assert!(!sig.verify(b"msg", &pk));
    }
}
