//! sBPF-kernel differential (Mollusk): the on-chain `P*(s) + L(s)` and `t`,
//! computed through `asm/` (AES, `ps_col`, `sps_slot`), must equal the host
//! Rust fallbacks (`__public_map` on the host) and the spec-mirror reference
//! **on the whole evaluated vector**, not only on accept / reject — for
//! genuine signatures, mutated near-valid ones, adversarial `s` shapes
//! (all-zero vectors, one bin value everywhere, every nibble value), random
//! compact keys and arbitrary prepared-key bytes.
//!
//! Needs `cargo build-sbf --manifest-path sbf-diff/Cargo.toml` first.
//! `MAYO_SBF_DIFF_CASES` scales the random part (default 64 per family).

use host_tests::reference::{self, MAYO2};
use host_tests::{mayo2_kats, mayo2_soak};
use mollusk_svm::Mollusk;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_mayo2::{
    MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN, MAYO2_SIGNATURE_LEN, Mayo2PreparedPubkey,
    Mayo2Pubkey, Mayo2Signature,
};

const S_BYTES: usize = 215;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn fill(&mut self, buf: &mut [u8]) {
        for b in buf {
            *b = self.next() as u8;
        }
    }
}

fn cases() -> usize {
    std::env::var("MAYO_SBF_DIFF_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(64)
}

struct Harness {
    m: Mollusk,
    program_id: Address,
    runs: usize,
    cu_max: u64,
}

impl Harness {
    fn new() -> Self {
        let program_id = Address::new_unique();
        let mut m = Mollusk::new(&program_id, "../target/deploy/sbf_diff");
        m.compute_budget.compute_unit_limit = 1_400_000;
        Harness {
            m,
            program_id,
            runs: 0,
            cu_max: 0,
        }
    }

    /// `(accept, y, t)` computed on chain.
    fn on_chain(&mut self, prepared: &[u8], sig: &[u8], msg: &[u8]) -> (bool, [u64; 4], [u64; 4]) {
        let key = Address::new_unique();
        let account = Account {
            lamports: 1_000_000_000,
            data: prepared.to_vec(),
            owner: Address::new_unique(),
            executable: false,
            rent_epoch: 0,
        };
        let ix = Instruction {
            program_id: self.program_id,
            accounts: vec![AccountMeta::new_readonly(key, false)],
            data: [sig, msg].concat(),
        };
        let r = self.m.process_instruction(&ix, &[(key, account)]);
        assert!(
            !r.program_result.is_err(),
            "sbf-diff failed: {:?}",
            r.program_result
        );
        self.runs += 1;
        self.cu_max = self.cu_max.max(r.compute_units_consumed);
        let d = &r.return_data;
        assert_eq!(d.len(), 65, "return data");
        let limb = |at: usize| u64::from_le_bytes(d[at..at + 8].try_into().unwrap());
        (
            d[0] == 1,
            core::array::from_fn(|i| limb(1 + 8 * i)),
            core::array::from_fn(|i| limb(33 + 8 * i)),
        )
    }

    /// On chain vs host fallbacks on the same prepared bytes (and vs the
    /// reference when the compact key's matrix is given). Returns accept.
    fn check(
        &mut self,
        prepared: &Mayo2PreparedPubkey,
        mat: Option<&reference::Matrix>,
        sig: &[u8],
        msg: &[u8],
        what: &str,
    ) -> bool {
        let (acc_sbf, y_sbf, t_sbf) = self.on_chain(prepared.as_bytes(), sig, msg);
        let s = Mayo2Signature::try_from(sig).unwrap();
        let (y_host, t_host) = s.__public_map(msg, prepared);
        let acc_host = s.verify_with_prepared(msg, prepared);
        assert_eq!(t_sbf, t_host, "{what}: t differs (SBF vs host)");
        assert_eq!(y_sbf, y_host, "{what}: y differs (SBF vs host)");
        assert_eq!(acc_sbf, acc_host, "{what}: accept differs (SBF vs host)");
        assert_eq!(acc_sbf, y_sbf == t_sbf, "{what}: accept is not y == t");
        if let Some(mat) = mat {
            let (y_ref, t_ref) = reference::public_map_expanded(&MAYO2, mat, msg, sig);
            assert_eq!(
                t_sbf,
                reference::pack::<4>(&t_ref),
                "{what}: t differs (ref)"
            );
            assert_eq!(
                y_sbf,
                reference::pack::<4>(&y_ref),
                "{what}: y differs (ref)"
            );
        }
        acc_sbf
    }
}

fn set_nibble(sig: &mut [u8], i: usize, v: u8) {
    let b = &mut sig[i / 2];
    if i % 2 == 0 {
        *b = (*b & 0xf0) | (v & 0xf);
    } else {
        *b = (*b & 0x0f) | (v << 4);
    }
}

/// `(pk, msg, sig)` of every KAT and soak record.
fn corpus() -> Vec<(Vec<u8>, Vec<u8>, Vec<u8>)> {
    let mut out: Vec<_> = mayo2_kats()
        .into_iter()
        .map(|k| (k.pk, k.msg, k.sig))
        .collect();
    out.extend(mayo2_soak().into_iter().map(|r| (r.pk, r.msg, r.sig)));
    out
}

/// Every genuine signature verifies on chain with the same `y` as the host
/// and the reference; mutations of each (bit flips in `s` and the salt,
/// single nibbles set to each value, the message) are rejected with the
/// same `y` everywhere.
#[test]
fn genuine_and_mutated_signatures() {
    let mut h = Harness::new();
    let mut rng = Rng(0x5eed_0f5b_fd1f_f123);
    let corpus = corpus();
    let mut last_pk = Vec::new();
    let mut prep = None;
    let mut mat = None;
    let per_record = (cases() / 16).max(1);
    for (i, (pk, msg, sig)) in corpus.iter().enumerate() {
        if *pk != last_pk {
            prep = Some(Mayo2PreparedPubkey::new_boxed(
                &Mayo2Pubkey::try_from(&pk[..]).unwrap(),
            ));
            mat = Some(reference::expand(&MAYO2, pk));
            last_pk = pk.clone();
        }
        let (prep, mat) = (prep.as_deref().unwrap(), mat.as_ref());
        assert!(
            h.check(prep, mat, sig, msg, &format!("record {i}")),
            "record {i} must verify"
        );
        // Subsample the mutations (the reference and Mollusk are slow-ish).
        if i % 8 != 0 {
            continue;
        }
        for j in 0..per_record {
            let (mut sig, mut msg) = (sig.clone(), msg.clone());
            let what = match j % 5 {
                0 => {
                    let bit = rng.below(8 * MAYO2_SIGNATURE_LEN);
                    sig[bit / 8] ^= 1 << (bit % 8);
                    format!("record {i}: sig bit {bit}")
                }
                1 => {
                    let at = rng.below(2 * S_BYTES);
                    // Any *other* value (a no-op would rightly verify).
                    let old = (sig[at / 2] >> (4 * (at % 2))) & 0xf;
                    let v = old ^ (1 + rng.below(15) as u8);
                    set_nibble(&mut sig, at, v);
                    format!("record {i}: s nibble {at} := {v}")
                }
                2 => {
                    // The last byte of encode(s): both nibbles are live
                    // (k·n = 430 is even), so the high one must matter.
                    sig[S_BYTES - 1] ^= 0x10 << rng.below(4);
                    format!("record {i}: high nibble of last s byte")
                }
                3 => {
                    if msg.is_empty() {
                        msg.push(rng.next() as u8);
                    } else {
                        let at = rng.below(msg.len());
                        msg[at] ^= 1 << rng.below(8);
                    }
                    format!("record {i}: message bit")
                }
                _ => {
                    // Distinct positions (37 is coprime to 239), so the
                    // changes cannot cancel.
                    let base = rng.below(MAYO2_SIGNATURE_LEN);
                    for k in 0..1 + rng.below(6) {
                        let at = (base + 37 * k) % MAYO2_SIGNATURE_LEN;
                        sig[at] ^= 1 + rng.below(255) as u8;
                    }
                    format!("record {i}: random bytes")
                }
            };
            assert!(!h.check(prep, mat, &sig, &msg, &what), "{what} accepted");
        }
    }
    println!(
        "genuine_and_mutated_signatures: {} on-chain runs, max {} CU",
        h.runs, h.cu_max
    );
}

/// Adversarial `s` shapes that stress the group sort and the cursor walk:
/// every vector zero (all columns in the dummy `s = 0` group), one value
/// everywhere (one group of 86), one vector set and the rest zero, the
/// first / last column only, and every value in turn.
#[test]
fn adversarial_s_shapes() {
    let mut h = Harness::new();
    let kat = &mayo2_kats()[0];
    let prep = Mayo2PreparedPubkey::new_boxed(&Mayo2Pubkey::try_from(&kat.pk[..]).unwrap());
    let mat = reference::expand(&MAYO2, &kat.pk);
    let salt = &kat.sig[S_BYTES..];
    let mut shapes: Vec<(String, [[u8; 86]; 5])> = Vec::new();
    shapes.push(("all zero".into(), [[0; 86]; 5]));
    for v in 0..16u8 {
        shapes.push((format!("all {v}"), [[v; 86]; 5]));
        let mut one = [[0u8; 86]; 5];
        one[(v as usize) % 5] = [v; 86];
        shapes.push((format!("vector {} all {v}, rest zero", v % 5), one));
        let mut first = [[0u8; 86]; 5];
        let mut last = [[0u8; 86]; 5];
        for c in 0..5 {
            first[c][0] = v;
            last[c][85] = v;
        }
        shapes.push((format!("column 0 = {v}"), first));
        shapes.push((format!("column 85 = {v}"), last));
    }
    let mut ramp = [[0u8; 86]; 5];
    let mut alt = [[0u8; 86]; 5];
    for c in 0..5 {
        for j in 0..86 {
            ramp[c][j] = ((j + c) % 16) as u8;
            alt[c][j] = if j % 2 == 0 { 15 } else { 1 };
        }
    }
    shapes.push(("ramp".into(), ramp));
    shapes.push(("alternating".into(), alt));
    for (what, s) in &shapes {
        let mut sig = vec![0u8; MAYO2_SIGNATURE_LEN];
        for (c, vector) in s.iter().enumerate() {
            for (j, &v) in vector.iter().enumerate() {
                set_nibble(&mut sig, c * 86 + j, v);
            }
        }
        sig[S_BYTES..].copy_from_slice(salt);
        h.check(&prep, Some(&mat), &sig, &kat.msg, what);
    }
    println!(
        "adversarial_s_shapes: {} on-chain runs, max {} CU",
        h.runs, h.cu_max
    );
}

/// Random compact keys (prepared on the host) and random signatures and
/// messages: on chain = host = reference.
#[test]
fn random_keys_and_signatures() {
    let mut h = Harness::new();
    let mut rng = Rng(0x0dd_ba11_cafe_f00d);
    for i in 0..(cases() / 8).max(1) {
        let mut pk = vec![0u8; MAYO2_PUBKEY_LEN];
        rng.fill(&mut pk);
        let prep = Mayo2PreparedPubkey::new_boxed(&Mayo2Pubkey::try_from(&pk[..]).unwrap());
        let mat = reference::expand(&MAYO2, &pk);
        for _ in 0..4 {
            let mut sig = vec![0u8; MAYO2_SIGNATURE_LEN];
            rng.fill(&mut sig);
            let mut msg = vec![0u8; rng.below(300)];
            rng.fill(&mut msg);
            assert!(!h.check(&prep, Some(&mat), &sig, &msg, &format!("random key {i}")));
        }
    }
    println!(
        "random_keys_and_signatures: {} on-chain runs, max {} CU",
        h.runs, h.cu_max
    );
}

/// Arbitrary prepared-key bytes (not the image of any compact key, so
/// every cell of P is unconstrained): on chain = host fallbacks.
#[test]
fn arbitrary_prepared_bytes() {
    #[repr(C, align(8))]
    struct Buf([u8; MAYO2_PREPARED_PUBKEY_LEN]);
    let mut h = Harness::new();
    let mut rng = Rng(0xfeed_beef_1234_5678);
    let mut buf: Box<Buf> = unsafe { Box::new_zeroed().assume_init() };
    for i in 0..(cases() / 4).max(1) {
        match i % 4 {
            0 => rng.fill(&mut buf.0),
            1 => buf.0.fill(0xff),
            2 => buf.0.fill(0),
            _ => {
                for _ in 0..64 {
                    let at = rng.below(MAYO2_PREPARED_PUBKEY_LEN);
                    buf.0[at] ^= rng.next() as u8;
                }
            }
        }
        let prep = Mayo2PreparedPubkey::try_from_slice(&buf.0).unwrap();
        let mut sig = vec![0u8; MAYO2_SIGNATURE_LEN];
        rng.fill(&mut sig);
        h.check(
            prep,
            None,
            &sig,
            b"arbitrary prepared",
            &format!("prepared {i}"),
        );
    }
    println!(
        "arbitrary_prepared_bytes: {} on-chain runs, max {} CU",
        h.runs, h.cu_max
    );
}
