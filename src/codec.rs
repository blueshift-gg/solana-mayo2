//! Wire-format codec for MAYO-2: nibble (un)packing and SHAKE256
//! wrappers used by `Verify`.

use crate::params::{DIGEST_BYTES, K, M, MAYO2_SIGNATURE_LEN, N, S_BYTES, SALT_BYTES, T_ENC_BYTES};
use solana_shake256::Shake256;

/// `Decode_GF(16)` (spec): unpack a byte stream into nibbles, low nibble
/// first per byte. For MAYO-2 every call site has an even `out.len()`,
/// so we don't need the odd-tail branch from the C reference.
#[inline]
pub fn decode_nibbles(input: &[u8], out: &mut [u8]) {
    debug_assert_eq!(out.len(), input.len() * 2);
    for (i, &b) in input.iter().enumerate() {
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
pub fn shake256_digest(message: &[u8]) -> [u8; DIGEST_BYTES] {
    let mut h = Shake256::new();
    h.absorb(message);
    h.finalize();
    let mut out = [0u8; DIGEST_BYTES];
    h.squeeze(&mut out);
    out
}

/// `t = Decode(SHAKE256(digest ‖ salt, m_bytes), m)`. Returns the target
/// vector `t ∈ F_q^m` (length `M`, one nibble per byte). Matches the
/// `tEnc`/`t` derivation in `mayo_verify` (`mayo.c`). Same frame-
/// isolation rationale as [`shake256_digest`].
#[inline(never)]
pub fn compute_target(digest: &[u8; DIGEST_BYTES], salt: &[u8; SALT_BYTES]) -> [u8; M] {
    let mut tmp = [0u8; DIGEST_BYTES + SALT_BYTES];
    tmp[..DIGEST_BYTES].copy_from_slice(digest);
    tmp[DIGEST_BYTES..].copy_from_slice(salt);
    let mut h = Shake256::new();
    h.absorb(&tmp);
    h.finalize();
    let mut t_enc = [0u8; T_ENC_BYTES];
    h.squeeze(&mut t_enc);
    let mut t = [0u8; M];
    decode_nibbles(&t_enc, &mut t);
    t
}

/// `(s, salt) ← DecodeSignature(sig)`. `s ∈ F_q^{k·n}` is `k·n = 324`
/// nibbles (162 bytes on the wire); salt is the trailing 24 bytes.
#[inline]
pub fn decode_signature(sig: &[u8; MAYO2_SIGNATURE_LEN]) -> ([u8; K * N], [u8; SALT_BYTES]) {
    let mut s = [0u8; K * N];
    decode_nibbles(&sig[..S_BYTES], &mut s);
    let mut salt = [0u8; SALT_BYTES];
    salt.copy_from_slice(&sig[S_BYTES..]);
    (s, salt)
}
