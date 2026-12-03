//! Shared helpers for the `solana-mayo` integration tests: the NIST KAT
//! vectors (first 10 entries of each Round 3 `.rsp` from MAYO-C) parsed
//! into `(pk, msg, sig)` triples.

pub struct Kat {
    pub pk: Vec<u8>,
    pub msg: Vec<u8>,
    pub sig: Vec<u8>,
}

const MAYO1_RSP: &str = include_str!("../tests/fixtures/mayo1_kat.rsp");
const MAYO2_RSP: &str = include_str!("../tests/fixtures/mayo2_kat.rsp");
const MAYO3_RSP: &str = include_str!("../tests/fixtures/mayo3_kat.rsp");

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

/// Parse a `PQCsignKAT_*.rsp` body. `sm = sig ‖ msg`, so the detached
/// signature is the first `sig_len` bytes.
fn parse(rsp: &str, sig_len: usize) -> Vec<Kat> {
    let mut out = Vec::new();
    let (mut pk, mut msg) = (None, None);
    for line in rsp.lines() {
        let Some((k, v)) = line.split_once(" = ") else {
            continue;
        };
        match k {
            "msg" => msg = Some(hex(v)),
            "pk" => pk = Some(hex(v)),
            "sm" => {
                let sm = hex(v);
                let msg = msg.take().expect("msg before sm");
                assert_eq!(sm.len(), sig_len + msg.len());
                assert_eq!(&sm[sig_len..], &msg[..]);
                out.push(Kat {
                    pk: pk.take().expect("pk before sm"),
                    sig: sm[..sig_len].to_vec(),
                    msg,
                });
            }
            _ => {}
        }
    }
    out
}

pub fn mayo1_kats() -> Vec<Kat> {
    parse(MAYO1_RSP, solana_mayo::MAYO1_SIGNATURE_LEN)
}

pub fn mayo2_kats() -> Vec<Kat> {
    parse(MAYO2_RSP, solana_mayo::MAYO2_SIGNATURE_LEN)
}

pub fn mayo3_kats() -> Vec<Kat> {
    parse(MAYO3_RSP, solana_mayo::MAYO3_SIGNATURE_LEN)
}

pub mod reference;

/// One `(pk, msg, sig)` record of a soak corpus.
pub struct Soak {
    pub pk: Vec<u8>,
    pub msg: Vec<u8>,
    pub sig: Vec<u8>,
}

/// Parse a `gen/gen_soak.c` corpus: `KEYS × (cpk ‖ MSGS × (mlen:u8 ‖ msg ‖ sig))`.
fn parse_soak(bytes: &[u8], cpk: usize, sig: usize) -> Vec<Soak> {
    const KEYS: usize = 4;
    const MSGS: usize = 32;
    let mut out = Vec::new();
    let mut at = 0;
    for _ in 0..KEYS {
        let pk = bytes[at..at + cpk].to_vec();
        at += cpk;
        for _ in 0..MSGS {
            let mlen = bytes[at] as usize;
            let msg = bytes[at + 1..at + 1 + mlen].to_vec();
            at += 1 + mlen;
            out.push(Soak {
                pk: pk.clone(),
                msg,
                sig: bytes[at..at + sig].to_vec(),
            });
            at += sig;
        }
    }
    assert_eq!(at, bytes.len());
    out
}

pub fn mayo1_soak() -> Vec<Soak> {
    parse_soak(
        include_bytes!("../tests/fixtures/mayo1_soak.bin"),
        solana_mayo::MAYO1_PUBKEY_LEN,
        solana_mayo::MAYO1_SIGNATURE_LEN,
    )
}

pub fn mayo2_soak() -> Vec<Soak> {
    parse_soak(
        include_bytes!("../tests/fixtures/mayo2_soak.bin"),
        solana_mayo::MAYO2_PUBKEY_LEN,
        solana_mayo::MAYO2_SIGNATURE_LEN,
    )
}

pub fn mayo3_soak() -> Vec<Soak> {
    parse_soak(
        include_bytes!("../tests/fixtures/mayo3_soak.bin"),
        solana_mayo::MAYO3_PUBKEY_LEN,
        solana_mayo::MAYO3_SIGNATURE_LEN,
    )
}
