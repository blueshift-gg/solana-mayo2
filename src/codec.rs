//! Wire-format codec: nibble unpacking and the SHAKE256 wrappers used by
//! `Verify`.

use crate::params::{LAMBDA_SEED_BYTES, MAX_DIGEST_BYTES, MAX_SALT_BYTES};
use solana_shake256::Shake256;

/// `Decode_GF(16)` (spec): unpack a byte stream into nibbles, low nibble
/// first per byte. For MAYO-2 every call site has an even `out.len()`,
/// so we don't need the odd-tail branch from the C reference.
///
/// **SWAR-batched**: process 8 bytes (16 nibbles) at a time via two
/// "spread by 4" passes that expand each 4-bit nibble into a byte
/// (low nibble of byte = decoded nibble, high nibble = 0). Beats the
/// scalar per-byte form on the 162-byte signature decode by ~240 CU
/// (~30 % of decode cost). Scalar fallback handles 0–7 trailing bytes.
#[inline]
pub fn decode_nibbles(input: &[u8], out: &mut [u8]) {
    debug_assert_eq!(out.len(), input.len() * 2);
    let chunks = input.len() / 8;
    for ci in 0..chunks {
        // Load 8 bytes as a u64 (16 packed nibbles).
        let x = u64::from_le_bytes(unsafe { *(input.as_ptr().add(ci * 8) as *const [u8; 8]) });
        // Split into low and high 32-bit halves (8 nibbles each).
        let lo = x & 0x0000_0000_FFFF_FFFF;
        let hi = x >> 32;
        // Spread each 32-bit half (8 nibbles) into a 64-bit value
        // with one nibble per byte. The 3-stage "shuffle":
        //
        //   Start: nibbles at bits {0,4,8,12,16,20,24,28} of the
        //          32-bit input.
        //   Step 1: split into two 16-bit halves, top one shifted up
        //           by 16 so we get nibbles at {0..15, 32..47}.
        //   Step 2: split each 16-bit half into two 8-bit halves,
        //           top shifted up by 8. Gives nibbles at
        //           {0..7, 16..23, 32..39, 48..55}.
        //   Step 3: split each 8-bit half into two 4-bit halves,
        //           top shifted up by 4. Gives nibbles at
        //           {0..3, 8..11, 16..19, ..., 56..59} — one per byte.
        fn spread(v: u64) -> u64 {
            // v has nibbles at {0,4,8,...,28} of low 32 bits.
            let v = (v & 0x0000_FFFF) | ((v & 0xFFFF_0000) << 16);
            let v = (v & 0x0000_00FF_0000_00FF) | ((v & 0x0000_FF00_0000_FF00) << 8);
            (v & 0x000F_000F_000F_000F) | ((v & 0x00F0_00F0_00F0_00F0) << 4)
        }
        let lo_bytes = spread(lo);
        let hi_bytes = spread(hi);
        let dst = unsafe { out.as_mut_ptr().add(ci * 16) };
        unsafe {
            *(dst as *mut [u8; 8]) = lo_bytes.to_le_bytes();
            *(dst.add(8) as *mut [u8; 8]) = hi_bytes.to_le_bytes();
        }
    }
    // Scalar tail for the final 0-7 bytes (162 % 8 = 2 for decode_signature;
    // 32 % 8 = 0 for compute_target).
    for i in (chunks * 8)..input.len() {
        let b = input[i];
        out[2 * i] = b & 0x0F;
        out[2 * i + 1] = b >> 4;
    }
}

/// `digest = SHAKE256(m, 32)` — the single message-pre-hash MAYO performs
/// before deriving the target. Factored out so a prepared verifier can
/// re-use the value while a one-shot raw verify keeps it on the stack.
/// `#[inline(never)]` keeps the 200-byte `Shake256` state out of the
/// caller's frame (the SBF stack cap is 4 KiB and the verify frame is
/// already packed with `sps`, `s`, `t`, etc.).
#[inline(never)]
pub fn shake256_digest(message: &[u8]) -> [u8; MAX_DIGEST_BYTES] {
    let mut h = Shake256::new();
    h.absorb(message);
    h.finalize();
    // SHAKE is a stream: smaller parameter sets use a prefix of this.
    let mut out = [0u8; MAX_DIGEST_BYTES];
    h.squeeze(&mut out);
    out
}

/// Largest `m/2 + 32` over the supported parameter sets (MAYO-3: 54 + 32).
pub const MAX_T_ENC: usize = 54 + LAMBDA_SEED_BYTES;

/// `tEnc = SHAKE256(digest ‖ salt, m/2 + 32)` (Round 3). The first `m/2`
/// bytes are the nibble-packed target `t`; the next 32 seed λ (AES key
/// then IV). SHAKE is a stream, so this always squeezes [`MAX_T_ENC`]
/// bytes and smaller parameter sets read their `m/2 + 32` prefix. Same
/// frame-isolation rationale as [`shake256_digest`].
#[inline(never)]
pub fn target_and_lambda_seed(digest: &[u8], salt: &[u8], out: &mut [u8; MAX_T_ENC]) {
    debug_assert!(digest.len() <= MAX_DIGEST_BYTES && salt.len() <= MAX_SALT_BYTES);
    // Single-absorb form measured cheaper than two `absorb` calls.
    let mut tmp = [0u8; MAX_DIGEST_BYTES + MAX_SALT_BYTES];
    let (d, n) = (digest.len(), digest.len() + salt.len());
    tmp[..d].copy_from_slice(digest);
    tmp[d..n].copy_from_slice(salt);
    let mut h = Shake256::new();
    h.absorb(&tmp[..n]);
    h.finalize();
    h.squeeze(out);
}
