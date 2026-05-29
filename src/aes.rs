//! Minimal AES-128 + AES-128-CTR (IV=0) PRG used by MAYO to expand the
//! 16-byte `pk_seed` into the 101 376-byte `P1 ‖ P2` matrix block.
//!
//! Standard FIPS-197 byte-oriented implementation — single forward
//! S-box, on-the-fly key schedule, ten encrypt rounds. We only need
//! encryption (CTR mode XORs the encrypted counter stream into the
//! output, so the decrypt path is unused). The PK seed is *public*, so
//! the implementation does not need to be constant-time.
//!
//! No T-tables: keeps the code small (~150 LOC + 256-byte S-box +
//! 11-byte Rcon), and on SBF every memory load is a real op anyway — a
//! 16-byte block costs the same with or without T-tables.

/// AES forward S-box (FIPS-197 §5.1.1, Figure 7). 256 bytes.
const SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

/// AES round constants (Rcon[i] = x^(i-1) in GF(2^8), FIPS-197 §5.2).
/// AES-128 needs Rcon[1..=10].
const RCON: [u8; 11] = [
    0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36,
];

/// `xtime(a) = a · x mod (x^8 + x^4 + x^3 + x + 1)` over GF(2^8).
#[inline]
fn xtime(a: u8) -> u8 {
    (a << 1) ^ ((((a as i8) >> 7) as u8) & 0x1b)
}

/// AES-128 expanded round-key schedule: 11 × 16 bytes = 176 bytes.
pub type Aes128RoundKeys = [u8; 176];

/// `KeyExpansion` (FIPS-197 §5.2) for AES-128.
pub fn aes128_key_schedule(key: &[u8; 16]) -> Aes128RoundKeys {
    let mut rk = [0u8; 176];
    rk[..16].copy_from_slice(key);
    let mut i = 16usize;
    while i < 176 {
        let mut t = [rk[i - 4], rk[i - 3], rk[i - 2], rk[i - 1]];
        if i.is_multiple_of(16) {
            // RotWord + SubWord + Rcon
            let tmp = t[0];
            t[0] = SBOX[t[1] as usize] ^ RCON[i / 16];
            t[1] = SBOX[t[2] as usize];
            t[2] = SBOX[t[3] as usize];
            t[3] = SBOX[tmp as usize];
        }
        rk[i] = rk[i - 16] ^ t[0];
        rk[i + 1] = rk[i - 15] ^ t[1];
        rk[i + 2] = rk[i - 14] ^ t[2];
        rk[i + 3] = rk[i - 13] ^ t[3];
        i += 4;
    }
    rk
}

#[inline]
fn add_round_key(state: &mut [u8; 16], rk: &[u8]) {
    for i in 0..16 {
        state[i] ^= rk[i];
    }
}

#[inline]
fn sub_bytes(state: &mut [u8; 16]) {
    for b in state.iter_mut() {
        *b = SBOX[*b as usize];
    }
}

/// AES `ShiftRows`: rotate row `r` left by `r` positions. State is in
/// column-major order (FIPS-197 §3.4): `state[r + 4·c]`.
#[inline]
fn shift_rows(s: &mut [u8; 16]) {
    // row 1: rotate by 1
    let t = s[1];
    s[1] = s[5];
    s[5] = s[9];
    s[9] = s[13];
    s[13] = t;
    // row 2: rotate by 2 (swap pairs)
    s.swap(2, 10);
    s.swap(6, 14);
    // row 3: rotate by 3 (= rotate right by 1)
    let t = s[15];
    s[15] = s[11];
    s[11] = s[7];
    s[7] = s[3];
    s[3] = t;
}

/// AES `MixColumns`: each column gets multiplied by the MDS matrix
/// (FIPS-197 §5.1.3). Uses the standard "xtime + XOR" formulation.
#[inline]
fn mix_columns(s: &mut [u8; 16]) {
    let mut c = 0;
    while c < 16 {
        let a0 = s[c];
        let a1 = s[c + 1];
        let a2 = s[c + 2];
        let a3 = s[c + 3];
        let t = a0 ^ a1 ^ a2 ^ a3;
        let x0 = xtime(a0 ^ a1);
        let x1 = xtime(a1 ^ a2);
        let x2 = xtime(a2 ^ a3);
        let x3 = xtime(a3 ^ a0);
        s[c] = a0 ^ x0 ^ t;
        s[c + 1] = a1 ^ x1 ^ t;
        s[c + 2] = a2 ^ x2 ^ t;
        s[c + 3] = a3 ^ x3 ^ t;
        c += 4;
    }
}

/// AES-128 encrypt one 16-byte block in place.
pub fn aes128_encrypt_block(block: &mut [u8; 16], rk: &Aes128RoundKeys) {
    add_round_key(block, &rk[0..16]);
    for round in 1..10 {
        sub_bytes(block);
        shift_rows(block);
        mix_columns(block);
        add_round_key(block, &rk[round * 16..(round + 1) * 16]);
    }
    sub_bytes(block);
    shift_rows(block);
    add_round_key(block, &rk[160..176]);
}

/// AES-128-CTR (IV = 0, big-endian 128-bit counter starting at 0) into
/// `out`. `out.len()` must be a multiple of 16 (matches MAYO's usage:
/// the only call site requests P1_BYTES + P2_BYTES = 101 376 bytes,
/// exactly 6336 blocks).
///
/// MAYO's `PK_PRF` uses the BearSSL/PQClean convention: the 128-bit IV is
/// laid out as 16 bytes in memory and incremented as a big-endian
/// integer treating the *whole* IV (not just a 32-bit suffix) as the
/// counter. Starting from all-zero IV, the first 6336 increments only
/// affect the trailing 4 bytes, so a 32-bit BE counter suffices for the
/// MAYO-2 expansion (and we assert against overflow).
pub fn aes128_ctr_zero_iv(rk: &Aes128RoundKeys, out: &mut [u8]) {
    debug_assert!(out.len().is_multiple_of(16));
    let blocks = out.len() / 16;
    debug_assert!(blocks <= u32::MAX as usize);
    for i in 0..blocks {
        let mut block = [0u8; 16];
        // 32-bit big-endian counter in the last 4 bytes; first 12 bytes
        // stay zero (the IV) — matches PQClean's `br_enc32be(iv + 12, ctr)`.
        let ctr = i as u32;
        block[12] = (ctr >> 24) as u8;
        block[13] = (ctr >> 16) as u8;
        block[14] = (ctr >> 8) as u8;
        block[15] = ctr as u8;
        aes128_encrypt_block(&mut block, rk);
        out[i * 16..(i + 1) * 16].copy_from_slice(&block);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// FIPS-197 Appendix A.1 worked example: key=00…0F → schedule[16..20]
    /// = D6 AA 74 FD.
    #[test]
    fn key_schedule_fips_appendix_a1() {
        let key = [
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f,
        ];
        let rk = aes128_key_schedule(&key);
        assert_eq!(&rk[16..20], &[0xd6, 0xaa, 0x74, 0xfd]);
    }

    /// FIPS-197 Appendix B / C.1 — AES-128 known answer.
    /// Plaintext 00112233445566778899aabbccddeeff,
    /// Key       000102030405060708090a0b0c0d0e0f
    /// Cipher    69c4e0d86a7b0430d8cdb78070b4c55a
    #[test]
    fn encrypt_fips_appendix_c1() {
        let key = [
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f,
        ];
        let mut blk = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd,
            0xee, 0xff,
        ];
        let rk = aes128_key_schedule(&key);
        aes128_encrypt_block(&mut blk, &rk);
        assert_eq!(
            &blk,
            &[
                0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4,
                0xc5, 0x5a
            ]
        );
    }
}
