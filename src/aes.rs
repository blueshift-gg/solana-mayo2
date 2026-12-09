//! Minimal AES-128 keystream generator used by MAYO twice: to expand the
//! 16-byte `pk_seed` into the `P1 ‖ P2` matrix block (`PK_PRF`, once per
//! key) and to derive the per-signature linear term λ (every verify).
//!
//! **T-table** ("fast") implementation: the FIPS-197 round
//! `MixColumns ∘ SubBytes ∘ ShiftRows` is precomputed into four
//! 256-entry u32 tables. Each round then needs just 16 table loads +
//! 16 XORs to update the 4-u32 state (vs ~130 byte-ops in the
//! S-box + xtime + scatter form). On SBF this drops per-block cost
//! from ~5 k ops to ~550, a ~10× speedup over the byte-oriented
//! reference.
//!
//! Both keys are **public** (the pk seed is part of the public key; the λ
//! seed is a hash of the message and salt), so the table-based form's
//! data-dependent memory access pattern leaks nothing.
//!
//! Table size: 4 × 256 × 4 = 4 KiB of `.rodata`. The final round uses
//! the S-box directly (no MixColumns) plus a single SBOX-only table to
//! keep the body symmetric.

/// AES forward S-box (FIPS-197 §5.1.1, Figure 7). Used for the key
/// schedule and the final encrypt round.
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
/// Used only for table construction (compile-time `const fn`).
const fn xtime(a: u8) -> u8 {
    (a << 1) ^ ((((a as i8) >> 7) as u8) & 0x1b)
}

/// Build the four T-tables at compile time. `Te0[x] = [02·S[x], S[x],
/// S[x], 03·S[x]]` as little-endian u32. `Te{k}` is the same table
/// with the LE byte sequence rotated **right** by `k` positions —
/// achieved on the u32 with `rotate_left(8 * k)` (since u32
/// `rotate_left(8)` shifts the high LE byte off the top and wraps it
/// to byte 0, which is a *right* rotation of the LE byte view). The
/// per-column XOR `Te0[a] ^ Te1[b] ^ Te2[c] ^ Te3[d]` then lines up
/// with the MixColumns coefficient pattern [2,1,1,3], [3,2,1,1],
/// [1,3,2,1], [1,1,3,2].
const fn build_te(rot: u32) -> [u32; 256] {
    let mut t = [0u32; 256];
    let mut x = 0usize;
    while x < 256 {
        let s = SBOX[x];
        let s2 = xtime(s);
        let s3 = s2 ^ s;
        // Te0[x] LE bytes = [02·s, s, s, 03·s].
        let te0: u32 = (s2 as u32) | ((s as u32) << 8) | ((s as u32) << 16) | ((s3 as u32) << 24);
        t[x] = te0.rotate_left(8 * rot);
        x += 1;
    }
    t
}

static TE0: [u32; 256] = build_te(0);
static TE1: [u32; 256] = build_te(1);
static TE2: [u32; 256] = build_te(2);
static TE3: [u32; 256] = build_te(3);

/// AES-128 expanded round-key schedule: 11 × 4 = 44 u32 words.
/// Stored as u32s (each = one column) so the encrypt path can XOR a
/// whole column with one op.
pub struct Aes128RoundKeys {
    /// The 44 schedule words, little-endian columns.
    pub w: [u32; 44],
    /// The same words in the sBPF kernel's form: byte `b` of word `i`,
    /// times 8, in the 16-bit field `b` of `x[i]` (see `asm/gen_aes.py`).
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    pub x: [u64; 44],
}

/// Byte `b` of `w`, times 8, into 16-bit field `b` (the kernel's state form).
#[cfg_attr(not(any(target_arch = "bpf", target_os = "solana")), allow(dead_code))]
#[inline(always)]
pub const fn spread8(w: u32) -> u64 {
    let mut y = w as u64;
    y = (y | (y << 16)) & 0x0000_FFFF_0000_FFFF;
    y = (y | (y << 8)) & 0x00FF_00FF_00FF_00FF;
    y << 3
}

/// `KeyExpansion` (FIPS-197 §5.2) for AES-128.
pub fn aes128_key_schedule(key: &[u8; 16]) -> Aes128RoundKeys {
    let rk = schedule_words(key);
    Aes128RoundKeys {
        w: rk,
        #[cfg(any(target_arch = "bpf", target_os = "solana"))]
        x: core::array::from_fn(|i| spread8(rk[i])),
    }
}

fn schedule_words(key: &[u8; 16]) -> [u32; 44] {
    let mut rk = [0u32; 44];
    // Initial 4 columns = the raw key, big-endian columns to match the
    // T-table layout (which expects column = u32 with byte 0 = row 0).
    for c in 0..4 {
        rk[c] = u32::from_le_bytes([key[c * 4], key[c * 4 + 1], key[c * 4 + 2], key[c * 4 + 3]]);
    }
    for i in 4..44 {
        let mut t = rk[i - 1];
        if i.is_multiple_of(4) {
            // RotWord (rotate bytes left by 1) + SubWord + XOR Rcon.
            // With little-endian u32 columns, "rotate bytes left by 1"
            // means byte_3 → byte_2 → byte_1 → byte_0 → byte_3, i.e.
            // shift the u32 right by 8 (and wrap top byte to bottom).
            t = t.rotate_right(8);
            let b0 = SBOX[(t & 0xFF) as usize];
            let b1 = SBOX[((t >> 8) & 0xFF) as usize];
            let b2 = SBOX[((t >> 16) & 0xFF) as usize];
            let b3 = SBOX[((t >> 24) & 0xFF) as usize];
            t = (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24);
            t ^= RCON[i / 4] as u32;
        }
        rk[i] = rk[i - 4] ^ t;
    }
    rk
}

/// AES-128 encrypt one 16-byte block in place, T-table accelerated.
///
/// Thin wrapper around [`aes128_encrypt_columns`] that handles the
/// byte-array packing for the unit tests / non-CTR callers. The hot
/// CTR path uses `aes128_encrypt_columns` directly to skip the
/// per-block byte-array round-trip.
#[allow(dead_code)]
#[inline]
pub fn aes128_encrypt_block(block: &mut [u8; 16], rk: &Aes128RoundKeys) {
    let s0 = u32::from_le_bytes([block[0], block[1], block[2], block[3]]);
    let s1 = u32::from_le_bytes([block[4], block[5], block[6], block[7]]);
    let s2 = u32::from_le_bytes([block[8], block[9], block[10], block[11]]);
    let s3 = u32::from_le_bytes([block[12], block[13], block[14], block[15]]);
    let [o0, o1, o2, o3] = aes128_encrypt_columns([s0, s1, s2, s3], rk);
    block[0..4].copy_from_slice(&o0.to_le_bytes());
    block[4..8].copy_from_slice(&o1.to_le_bytes());
    block[8..12].copy_from_slice(&o2.to_le_bytes());
    block[12..16].copy_from_slice(&o3.to_le_bytes());
}

/// Same as [`aes128_encrypt_block`] but operating on already-unpacked
/// u32 columns, returning columns. Lets `aes128_ctr_zero_iv` skip the
/// per-block 16-byte block scratch entirely (just build the counter
/// columns inline, encrypt, write 4 × u32 to output).
#[inline]
pub fn aes128_encrypt_columns(cols: [u32; 4], rk: &Aes128RoundKeys) -> [u32; 4] {
    // On SBF, the hand-scheduled kernel in `asm/aes128.s` (same T-tables,
    // ~800 instructions per block vs ~1290 from LLVM).
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    {
        unsafe extern "C" {
            fn mayo_aes128_block(rk: *const u32, rkx: *const u64, input: *const u32, out: *mut u32);
        }
        let mut out = [0u32; 4];
        // SAFETY: the kernel reads 44 + 44 + 4 words and writes 4.
        unsafe {
            mayo_aes128_block(
                rk.w.as_ptr(),
                rk.x.as_ptr(),
                cols.as_ptr(),
                out.as_mut_ptr(),
            )
        };
        out
    }
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    {
        encrypt_columns_rust(cols, rk)
    }
}

/// The portable T-table block (host builds, and the reference the sBPF
/// kernel is generated from).
#[inline]
#[cfg_attr(any(target_arch = "bpf", target_os = "solana"), allow(dead_code))]
fn encrypt_columns_rust(cols: [u32; 4], rk: &Aes128RoundKeys) -> [u32; 4] {
    let [mut s0, mut s1, mut s2, mut s3] = cols;

    // Initial AddRoundKey.
    s0 ^= rk.w[0];
    s1 ^= rk.w[1];
    s2 ^= rk.w[2];
    s3 ^= rk.w[3];

    // 9 main rounds with full T-table updates. The byte extracts
    // (`s & 0xFF`, `(s >> 8) & 0xFF`, ...) are 4 bytes per column ×
    // 4 columns × 9 rounds = 144 byte extracts; combined with the 36
    // T-table loads / RK XORs per round (×9 = 324 ops), the body
    // weighs ~1 k ops per block — vs ~5 k for the byte-oriented form.
    //
    // SAFETY: every byte index is `value & 0xFF` (0..256) and TE0..TE3
    // have exactly 256 entries; `rk` indices are compile-time literals
    // 0..43 (< 44 = rk.len()). All accesses are statically in bounds.
    macro_rules! te {
        ($t:ident, $b:expr) => {
            unsafe { *$t.get_unchecked(($b) as usize) }
        };
    }
    macro_rules! round {
        ($r:literal) => {{
            let t0 = te!(TE0, s0 & 0xFF)
                ^ te!(TE1, (s1 >> 8) & 0xFF)
                ^ te!(TE2, (s2 >> 16) & 0xFF)
                ^ te!(TE3, (s3 >> 24) & 0xFF)
                ^ unsafe { *rk.w.get_unchecked($r * 4) };
            let t1 = te!(TE0, s1 & 0xFF)
                ^ te!(TE1, (s2 >> 8) & 0xFF)
                ^ te!(TE2, (s3 >> 16) & 0xFF)
                ^ te!(TE3, (s0 >> 24) & 0xFF)
                ^ unsafe { *rk.w.get_unchecked($r * 4 + 1) };
            let t2 = te!(TE0, s2 & 0xFF)
                ^ te!(TE1, (s3 >> 8) & 0xFF)
                ^ te!(TE2, (s0 >> 16) & 0xFF)
                ^ te!(TE3, (s1 >> 24) & 0xFF)
                ^ unsafe { *rk.w.get_unchecked($r * 4 + 2) };
            let t3 = te!(TE0, s3 & 0xFF)
                ^ te!(TE1, (s0 >> 8) & 0xFF)
                ^ te!(TE2, (s1 >> 16) & 0xFF)
                ^ te!(TE3, (s2 >> 24) & 0xFF)
                ^ unsafe { *rk.w.get_unchecked($r * 4 + 3) };
            s0 = t0;
            s1 = t1;
            s2 = t2;
            s3 = t3;
        }};
    }
    round!(1);
    round!(2);
    round!(3);
    round!(4);
    round!(5);
    round!(6);
    round!(7);
    round!(8);
    round!(9);

    // Final round: SubBytes + ShiftRows + AddRoundKey (no MixColumns).
    // Same get_unchecked rationale as the main loop.
    macro_rules! sb {
        ($w:expr) => {
            unsafe { *SBOX.get_unchecked(($w & 0xFF) as usize) as u32 }
        };
        ($w:expr, $sh:literal) => {
            unsafe { *SBOX.get_unchecked((($w >> $sh) & 0xFF) as usize) as u32 }
        };
    }
    let f0 = sb!(s0) | (sb!(s1, 8) << 8) | (sb!(s2, 16) << 16) | (sb!(s3, 24) << 24);
    let f1 = sb!(s1) | (sb!(s2, 8) << 8) | (sb!(s3, 16) << 16) | (sb!(s0, 24) << 24);
    let f2 = sb!(s2) | (sb!(s3, 8) << 8) | (sb!(s0, 16) << 16) | (sb!(s1, 24) << 24);
    let f3 = sb!(s3) | (sb!(s0, 8) << 8) | (sb!(s1, 16) << 16) | (sb!(s2, 24) << 24);
    [
        f0 ^ unsafe { *rk.w.get_unchecked(40) },
        f1 ^ unsafe { *rk.w.get_unchecked(41) },
        f2 ^ unsafe { *rk.w.get_unchecked(42) },
        f3 ^ unsafe { *rk.w.get_unchecked(43) },
    ]
}

/// AES-128 keystream into `out` (a whole number of 16-byte blocks): block
/// `i` is `AES(key, iv ⊕ (0^96 ‖ be32(first_block + i)))`.
///
/// This one shape covers both of MAYO's AES uses:
/// - `PK_PRF` (`P1 ‖ P2` expansion) is AES-128-CTR with a zero IV and a
///   big-endian 32-bit counter in bytes 12..16; with `iv = 0` the XOR is
///   just that counter, and `first_block` lets the expansion resume at any
///   block boundary (registration is split across instructions);
/// - λ (`derive_lambda` in `mayo.c`) is AES-128-ECB over `iv` with the
///   block index XORed big-endian into bytes 12..16.
///
/// No per-block scratch: the four input columns are built inline and the
/// four output columns written straight to `out`. On SBF both uses go
/// through [`Aes128CtrByte`]'s kernels instead; this is the host path.
#[cfg_attr(any(target_arch = "bpf", target_os = "solana"), allow(dead_code))]
pub fn aes128_ctr(rk: &Aes128RoundKeys, iv: &[u8; 16], first_block: u32, out: &mut [u8]) {
    debug_assert!(out.len().is_multiple_of(16));
    let blocks = out.len() / 16;
    let c0 = u32::from_le_bytes([iv[0], iv[1], iv[2], iv[3]]);
    let c1 = u32::from_le_bytes([iv[4], iv[5], iv[6], iv[7]]);
    let c2 = u32::from_le_bytes([iv[8], iv[9], iv[10], iv[11]]);
    let c3 = u32::from_le_bytes([iv[12], iv[13], iv[14], iv[15]]);
    let out_ptr = out.as_mut_ptr();
    for i in 0..blocks {
        // Bytes 12..16 hold the counter big-endian; in the little-endian
        // column view that is the byte-swapped counter.
        let ctr = first_block.wrapping_add(i as u32);
        let [o0, o1, o2, o3] = aes128_encrypt_columns([c0, c1, c2, c3 ^ ctr.swap_bytes()], rk);
        // SAFETY: out.len() == blocks * 16, so the 16-byte slot at offset
        // i * 16 is in bounds; unaligned writes because `out` is bytes.
        unsafe {
            let dst = out_ptr.add(i * 16) as *mut u32;
            dst.write_unaligned(o0);
            dst.add(1).write_unaligned(o1);
            dst.add(2).write_unaligned(o2);
            dst.add(3).write_unaligned(o3);
        }
    }
}

/// [`aes128_ctr`] for block indices below 256, which change only input byte
/// 15 (λ is blocks 0..2n, 172 for MAYO-2). On SBF the part of rounds 0 to 2
/// that does not depend on the index is computed once
/// (`mayo_aes128_ctr_init` in `asm/aes128.s`) and each block starts from it.
pub struct Aes128CtrByte<'a> {
    rk: &'a Aes128RoundKeys,
    #[cfg(any(target_arch = "bpf", target_os = "solana"))]
    cache: [u64; 6],
    #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
    iv: &'a [u8; 16],
}

#[cfg(any(target_arch = "bpf", target_os = "solana"))]
unsafe extern "C" {
    fn mayo_aes128_ctr_init(rk: *const u32, rkx: *const u64, iv: *const u32, cache: *mut u64);
    fn mayo_aes128_ctr(rk: *const u32, rkx: *const u64, cache: *const u64, ctr: u64, out: *mut u32);
}

impl<'a> Aes128CtrByte<'a> {
    pub fn new(rk: &'a Aes128RoundKeys, iv: &'a [u8; 16]) -> Self {
        #[cfg(any(target_arch = "bpf", target_os = "solana"))]
        {
            let iv = [
                u32::from_le_bytes([iv[0], iv[1], iv[2], iv[3]]),
                u32::from_le_bytes([iv[4], iv[5], iv[6], iv[7]]),
                u32::from_le_bytes([iv[8], iv[9], iv[10], iv[11]]),
                u32::from_le_bytes([iv[12], iv[13], iv[14], iv[15]]),
            ];
            let mut cache = [0u64; 6];
            // SAFETY: the kernel reads `rkx[0..12]` and the 4 IV words and
            // writes the 6 cache words.
            unsafe {
                mayo_aes128_ctr_init(
                    rk.w.as_ptr(),
                    rk.x.as_ptr(),
                    iv.as_ptr(),
                    cache.as_mut_ptr(),
                )
            };
            Self { rk, cache }
        }
        #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
        Self { rk, iv }
    }

    /// As [`aes128_ctr`]. Panics unless every block index is below 256: the
    /// cache covers byte 15 alone.
    pub fn keystream(&self, first_block: u8, out: &mut [u8]) {
        assert!(out.len().is_multiple_of(16) && first_block as usize + out.len() / 16 <= 256);
        #[cfg(any(target_arch = "bpf", target_os = "solana"))]
        for (i, block) in out.chunks_exact_mut(16).enumerate() {
            // SAFETY: the kernel reads `rk[40..44]`, `rkx[12..40]` and the 6
            // cache words, and writes 16 bytes (sBPF stores need no
            // alignment).
            unsafe {
                mayo_aes128_ctr(
                    self.rk.w.as_ptr(),
                    self.rk.x.as_ptr(),
                    self.cache.as_ptr(),
                    first_block as u64 + i as u64,
                    block.as_mut_ptr() as *mut u32,
                )
            };
        }
        #[cfg(not(any(target_arch = "bpf", target_os = "solana")))]
        aes128_ctr(self.rk, self.iv, first_block as u32, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// FIPS-197 Appendix A.1 worked example: key=00…0F → schedule word[4]
    /// = D6 AA 74 FD (the first 4 bytes of column 4).
    #[test]
    fn key_schedule_fips_appendix_a1() {
        let key = [
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f,
        ];
        let rk = aes128_key_schedule(&key);
        // rk[4] holds bytes 16..20 of the byte-oriented schedule, as a
        // little-endian u32. So the low byte is byte 16 (= 0xd6), etc.
        let bytes = rk.w[4].to_le_bytes();
        assert_eq!(bytes, [0xd6, 0xaa, 0x74, 0xfd]);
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
