// Indexed loops on purpose: they read like the spec's matrix equations.
#![allow(clippy::needless_range_loop)]

//! Spec-mirror reference verifier (the Rust half of the Lean bridge).
//!
//! A deliberately naive transcription of MAYO Round 3 Verify, with one
//! field element per byte and the textbook matrix products — the same
//! definitions the Lean bridge states (below). No bins, no
//! bit-slicing, no symmetric-pair folding, no fused walk, and independent
//! AES / SHAKE crates. The Lean statements of the same definitions are in
//! `formal_verification/Mayo/`: `GF16.lean` (`refMul`, `dot16`), `Sps.lean`
//! (`sps`, `psLam`, `slot_eq_whip`), `Reduction.lean` (`mulZ*_coeff`) and
//! `Params.lean`. The optimized engine must agree with it on the
//! **whole evaluated vector** `P*(s) + L(s)` (not just accept / reject),
//! for valid and random signatures alike.

use aes::Aes128;
use aes::cipher::{BlockEncrypt, KeyInit, generic_array::GenericArray};
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update, XofReader};

/// A MAYO parameter set, as plain numbers.
pub struct Params {
    pub n: usize,
    pub m: usize,
    pub o: usize,
    pub k: usize,
    pub salt: usize,
    pub digest: usize,
    pub f_tail: [u8; 4],
    pub whip: &'static [u8],
}

impl Params {
    fn v(&self) -> usize {
        self.n - self.o
    }
    fn m_bytes(&self) -> usize {
        self.m / 2
    }
    pub fn sig_len(&self) -> usize {
        (self.k * self.n).div_ceil(2) + self.salt
    }
}

pub const MAYO2: Params = Params {
    n: 86,
    m: 64,
    o: 13,
    k: 5,
    salt: 24,
    digest: 32,
    // Transcribed from MAYO-C `include/mayo_constants.h` (`F_TAIL_64`,
    // `WHIP_POS_5`), not taken from the crate, so a wrong constant there
    // shows up as a differential failure.
    f_tail: [8, 0, 2, 8],
    whip: &[
        1, 1, 3, 2, 4, 1, 2, 0, 3, 0, 4, 2, 4, 0, 4, 4, 2, 2, 4, 3, 3, 1, 0, 0, 3, 3, 1, 0, 2, 1,
    ],
};

/// GF(16) multiply via the defining polynomial, bit by bit (Russian peasant).
pub fn gf_mul(mut a: u8, mut b: u8) -> u8 {
    let mut r = 0;
    for _ in 0..4 {
        if b & 1 == 1 {
            r ^= a;
        }
        b >>= 1;
        a <<= 1;
        if a & 0x10 != 0 {
            a ^= 0x13; // x⁴ + x + 1
        }
    }
    r
}

/// Nibble decode, low nibble first.
pub fn decode(bytes: &[u8], count: usize) -> Vec<u8> {
    (0..count)
        .map(|i| (bytes[i / 2] >> (4 * (i % 2))) & 0xf)
        .collect()
}

fn shake(input: &[u8], len: usize) -> Vec<u8> {
    let mut h = Shake256::default();
    h.update(input);
    let mut out = vec![0u8; len];
    h.finalize_xof().read(&mut out);
    out
}

/// AES-128, block `j` = `E_key(iv ⊕ (0^96 ‖ be32(j)))`.
fn aes_stream(key: &[u8], iv: &[u8; 16], len: usize) -> Vec<u8> {
    let cipher = Aes128::new(GenericArray::from_slice(key));
    let mut out = Vec::with_capacity(len);
    for j in 0..len.div_ceil(16) as u32 {
        let mut blk = *iv;
        for (b, c) in blk[12..].iter_mut().zip(j.to_be_bytes()) {
            *b ^= c;
        }
        let mut ga = GenericArray::clone_from_slice(&blk);
        cipher.encrypt_block(&mut ga);
        out.extend_from_slice(&ga);
    }
    out.truncate(len);
    out
}

/// One m-vec: `m` field elements, one per byte.
pub type MVec = Vec<u8>;

/// The expanded public matrix: `mat[r][j]` for `r ≤ j`, `None` below the
/// diagonal.
pub type Matrix = Vec<Vec<Option<MVec>>>;

fn add(acc: &mut MVec, x: &MVec) {
    for (a, b) in acc.iter_mut().zip(x) {
        *a ^= b;
    }
}

fn scale(a: u8, x: &MVec) -> MVec {
    x.iter().map(|&b| gf_mul(a, b)).collect()
}

/// `P` as an upper-triangular `n × n` matrix of m-vecs (`None` below the
/// diagonal), from a compact public key.
pub fn expand(p: &Params, cpk: &[u8]) -> Matrix {
    let (n, v, o, mb) = (p.n, p.v(), p.o, p.m_bytes());
    let p1p2 = aes_stream(&cpk[..16], &[0; 16], (v * (v + 1) / 2 + v * o) * mb);
    let mut mat = vec![vec![None; n]; n];
    let at = |src: &[u8], i: usize| decode(&src[i * mb..(i + 1) * mb], p.m);
    let mut idx = 0;
    for r in 0..v {
        for j in r..v {
            mat[r][j] = Some(at(&p1p2, idx));
            idx += 1;
        }
    }
    let p2_base = idx;
    for r in 0..v {
        for j in 0..o {
            mat[r][v + j] = Some(at(&p1p2, p2_base + r * o + j));
        }
    }
    set_p3(p, cpk, &mut mat);
    mat
}

/// Overwrite the `P3` block of `mat` from the compact key's packed `P3`, so
/// a caller that only changes `P3` need not redo the AES stream.
pub fn set_p3(p: &Params, cpk: &[u8], mat: &mut Matrix) {
    let (n, v, mb) = (p.n, p.v(), p.m_bytes());
    let p3 = &cpk[16..];
    let mut idx = 0;
    for r in v..n {
        for j in r..n {
            mat[r][j] = Some(decode(&p3[idx * mb..(idx + 1) * mb], p.m));
            idx += 1;
        }
    }
}

/// The target `t` alone: the first `m/2` bytes of
/// `SHAKE256(SHAKE256(msg) ‖ salt)`, decoded.
pub fn target(p: &Params, msg: &[u8], sig: &[u8]) -> MVec {
    let s_bytes = sig.len() - p.salt;
    let digest = shake(msg, p.digest);
    let t_enc = shake(&[&digest[..], &sig[s_bytes..]].concat(), p.m_bytes() + 32);
    decode(&t_enc, p.m)
}

/// `(y, t)`: the evaluated public map `P*(s) + L(s)` and the target, as
/// field-element vectors. The signature is valid iff `y == t`.
pub fn public_map(p: &Params, cpk: &[u8], msg: &[u8], sig: &[u8]) -> (MVec, MVec) {
    public_map_expanded(p, &expand(p, cpk), msg, sig)
}

/// [`public_map`] against an already [`expand`]ed matrix.
pub fn public_map_expanded(p: &Params, mat: &Matrix, msg: &[u8], sig: &[u8]) -> (MVec, MVec) {
    let (n, m, k, mb) = (p.n, p.m, p.k, p.m_bytes());
    let s_bytes = sig.len() - p.salt;
    let digest = shake(msg, p.digest);
    let t_enc = shake(&[&digest[..], &sig[s_bytes..]].concat(), mb + 32);
    let t = decode(&t_enc, m);
    let iv: [u8; 16] = t_enc[mb + 16..mb + 32].try_into().unwrap();
    let lam_bytes = aes_stream(&t_enc[mb..mb + 16], &iv, n * mb);
    let lambda: Vec<MVec> = (0..n).map(|r| decode(&lam_bytes[r * mb..], m)).collect();

    let s = decode(&sig[..s_bytes], k * n);
    let s = |c: usize, j: usize| s[c * n + j];

    // PS[r][c] = Σ_{j ≥ r} P[r][j]·s_c[j], plus λ[r] in column 0.
    let mut ps = vec![vec![vec![0u8; m]; k]; n];
    for r in 0..n {
        for c in 0..k {
            for j in r..n {
                add(&mut ps[r][c], &scale(s(c, j), mat[r][j].as_ref().unwrap()));
            }
        }
        add(&mut ps[r][0], &lambda[r]);
    }
    // SPS[a][c] = Σ_r s_a[r]·PS[r][c].
    let mut sps = vec![vec![vec![0u8; m]; k]; k];
    for a in 0..k {
        for c in 0..k {
            for r in 0..n {
                add(&mut sps[a][c], &scale(s(a, r), &ps[r][c]));
            }
        }
    }
    // y = Σ_l z^l·E_l mod f(z), Horner from the highest label.
    let mut y = vec![0u8; m];
    for l in (0..k * (k + 1) / 2).rev() {
        let top = y[m - 1];
        y.rotate_right(1);
        y[0] = 0;
        for jj in 0..4 {
            y[jj] ^= gf_mul(top, p.f_tail[jj]);
        }
        let (row, col) = (p.whip[2 * l] as usize, p.whip[2 * l + 1] as usize);
        add(&mut y, &sps[row][col]);
        if row != col {
            add(&mut y, &sps[col][row]);
        }
    }
    (y, t)
}

/// Pack field elements into little-endian u64 limbs (16 per limb, low
/// nibble first) — the layout the crate's test hook reports.
pub fn pack<const L: usize>(v: &[u8]) -> [u64; L] {
    let mut out = [0u64; L];
    for (i, &x) in v.iter().enumerate() {
        out[i / 16] |= (x as u64) << (4 * (i % 16));
    }
    out
}
