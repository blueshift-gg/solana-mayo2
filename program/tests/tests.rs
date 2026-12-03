//! Mollusk SBF tests for the MAYO-1 / MAYO-2 / MAYO-3 (Round 3) demo
//! program, run against the built `.so`
//! (`cargo build-sbf --manifest-path program/Cargo.toml`).
//!
//! Every instruction runs under the mainnet per-transaction cap of 1.4M CU
//! — registration and session verify are *designed* to fill that budget and
//! resume — and the printed compute units are the README benchmark numbers.

use host_tests::{Kat, mayo1_kats, mayo2_kats, mayo3_kats};
use mollusk_svm::Mollusk;
use mollusk_svm::result::InstructionResult;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::v1::{self, TransactionConfig};

const KEY_HEADER_LEN: usize = 32;
const SESSION_HEADER_LEN: usize = 88;
const CU_CAP: u64 = 1_400_000;
const KEY_READY: u8 = 2;
const SESSION_ACCEPTED: u8 = 2;
const SESSION_REJECTED: u8 = 3;
/// SIMD-0385 / SIMD-0296 TXv1 size limit, and the legacy limit.
const TXV1_MAX: usize = v1::MAX_TRANSACTION_SIZE;
const LEGACY_MAX: usize = 1232;

struct Set {
    name: &'static str,
    id: u8,
    pk_len: usize,
    prepared_len: usize,
    workspace_len: usize,
    /// Whether a one-shot `Verify` fits the 1.4M cap.
    one_shot: bool,
    kats: fn() -> Vec<Kat>,
    prepare: fn(&[u8]) -> Vec<u8>,
}

fn prepare1(pk: &[u8]) -> Vec<u8> {
    solana_mayo::Mayo1PreparedPubkey::new_boxed(&pk.try_into().unwrap())
        .as_bytes()
        .to_vec()
}
fn prepare2(pk: &[u8]) -> Vec<u8> {
    solana_mayo::Mayo2PreparedPubkey::new_boxed(&pk.try_into().unwrap())
        .as_bytes()
        .to_vec()
}
fn prepare3(pk: &[u8]) -> Vec<u8> {
    solana_mayo::Mayo3PreparedPubkey::new_boxed(&pk.try_into().unwrap())
        .as_bytes()
        .to_vec()
}

const MAYO1: Set = Set {
    name: "MAYO-1",
    id: 1,
    pk_len: solana_mayo::MAYO1_PUBKEY_LEN,
    prepared_len: solana_mayo::MAYO1_PREPARED_PUBKEY_LEN,
    workspace_len: solana_mayo::MAYO1_WORKSPACE_LEN,
    one_shot: false,
    kats: mayo1_kats,
    prepare: prepare1,
};
const MAYO2: Set = Set {
    name: "MAYO-2",
    id: 2,
    pk_len: solana_mayo::MAYO2_PUBKEY_LEN,
    prepared_len: solana_mayo::MAYO2_PREPARED_PUBKEY_LEN,
    workspace_len: solana_mayo::MAYO2_WORKSPACE_LEN,
    one_shot: true,
    kats: mayo2_kats,
    prepare: prepare2,
};
const MAYO3: Set = Set {
    name: "MAYO-3",
    id: 3,
    pk_len: solana_mayo::MAYO3_PUBKEY_LEN,
    prepared_len: solana_mayo::MAYO3_PREPARED_PUBKEY_LEN,
    workspace_len: solana_mayo::MAYO3_WORKSPACE_LEN,
    one_shot: false,
    kats: mayo3_kats,
    prepare: prepare3,
};

/// Per-instruction compute cap: the 1.4M mainnet transaction cap, unless
/// `MAYO_CU_CAP` overrides it.
fn cu_cap() -> u64 {
    std::env::var("MAYO_CU_CAP")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(CU_CAP)
}

/// The heap a one-shot verify needs: the workspace, rounded up to 32 KiB.
fn heap_for(set: &Set) -> u32 {
    (set.workspace_len.div_ceil(32 * 1024) * 32 * 1024) as u32
}

fn mollusk(heap: u32) -> (Mollusk, Address) {
    let program_id = Address::new_unique();
    let mut m = Mollusk::new(&program_id, "../target/deploy/program");
    m.compute_budget.compute_unit_limit = cu_cap();
    m.compute_budget.heap_size = heap;
    (m, program_id)
}

fn program_account(space: usize, owner: &Address) -> Account {
    Account {
        lamports: 1_000_000_000,
        data: vec![0; space],
        owner: *owner,
        executable: false,
        rent_epoch: 0,
    }
}

fn ix(program_id: Address, metas: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
    Instruction {
        program_id,
        accounts: metas,
        data,
    }
}

fn register_data(set: &Set, pk: &[u8]) -> Vec<u8> {
    [&[0, set.id][..], pk].concat()
}
fn verify_data(set: &Set, sig: &[u8], msg: &[u8]) -> Vec<u8> {
    [&[2, set.id][..], sig, msg].concat()
}
fn begin_data(set: &Set, sig: &[u8], msg: &[u8]) -> Vec<u8> {
    [&[3, set.id][..], sig, msg].concat()
}
fn continue_data(set: &Set) -> Vec<u8> {
    vec![4, set.id]
}

/// `SHAKE256(msg)`, 48 bytes (an independent implementation).
fn shake256_48(msg: &[u8]) -> [u8; 48] {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    let mut h = sha3::Shake256::default();
    h.update(msg);
    let mut out = [0u8; 48];
    h.finalize_xof().read(&mut out);
    out
}

fn ok(r: &InstructionResult, what: &str) {
    assert!(!r.program_result.is_err(), "{what}: {:?}", r.program_result);
}

/// A key account holding an already-prepared key (as if registered earlier).
fn ready_account(set: &Set, program_id: &Address, pk: &[u8]) -> Account {
    let mut a = program_account(KEY_HEADER_LEN + set.prepared_len, program_id);
    a.data[0] = KEY_READY;
    a.data[1] = set.id;
    a.data[KEY_HEADER_LEN..].copy_from_slice(&(set.prepare)(pk));
    a
}

/// Register a key on chain, crank `Expand` until ready, and check the
/// account matches the host-prepared key bit-for-bit. Returns the account
/// and the CU of every instruction.
fn register_flow(m: &Mollusk, program_id: Address, set: &Set, pk: &[u8]) -> (Account, Vec<u64>) {
    let key = Address::new_unique();
    let mut account = program_account(KEY_HEADER_LEN + set.prepared_len, &program_id);
    let mut cus = Vec::new();
    let r = m.process_instruction(
        &ix(
            program_id,
            vec![AccountMeta::new(key, true)],
            register_data(set, pk),
        ),
        &[(key, account.clone())],
    );
    ok(&r, "register");
    cus.push(r.compute_units_consumed);
    account = r.get_account(&key).unwrap().clone();
    while account.data[0] != KEY_READY {
        assert!(cus.len() < 64, "expansion does not converge");
        let r = m.process_instruction(
            &ix(
                program_id,
                vec![AccountMeta::new(key, false)],
                vec![1, set.id],
            ),
            &[(key, account.clone())],
        );
        ok(&r, "expand");
        cus.push(r.compute_units_consumed);
        account = r.get_account(&key).unwrap().clone();
    }
    assert_eq!(
        &account.data[KEY_HEADER_LEN..],
        &(set.prepare)(pk)[..],
        "on-chain expansion differs from host"
    );
    assert_eq!(account.data[1], set.id);
    assert_eq!(&account.data[8..24], &pk[..16]);
    // A second Register is refused.
    let r = m.process_instruction(
        &ix(
            program_id,
            vec![AccountMeta::new(key, true)],
            register_data(set, pk),
        ),
        &[(key, account.clone())],
    );
    assert!(r.program_result.is_err(), "second Register must fail");
    (account, cus)
}

/// Verify through a session: `VerifyBegin`, then `VerifyContinue` until the
/// session settles. Returns (accepted, CU per instruction).
fn session_verify(
    m: &Mollusk,
    program_id: Address,
    set: &Set,
    key_acct: &Account,
    sig: &[u8],
    msg: &[u8],
) -> (bool, Vec<u64>) {
    let (sess, key) = (Address::new_unique(), Address::new_unique());
    let mut sess_acct = program_account(SESSION_HEADER_LEN + set.workspace_len, &program_id);
    let metas = |begin: bool| {
        vec![
            AccountMeta::new(sess, begin),
            AccountMeta::new_readonly(key, false),
        ]
    };
    let mut cus = Vec::new();
    let mut data = begin_data(set, sig, msg);
    let mut begin = true;
    loop {
        let r = m.process_instruction(
            &ix(program_id, metas(begin), data),
            &[(sess, sess_acct.clone()), (key, key_acct.clone())],
        );
        cus.push(r.compute_units_consumed);
        assert!(r.compute_units_consumed <= CU_CAP, "session ix over cap");
        if r.program_result.is_err() {
            return (false, cus);
        }
        begin = false;
        sess_acct = r.get_account(&sess).unwrap().clone();
        // The session records the key and the message it verifies.
        assert_eq!(&sess_acct.data[8..40], key.as_ref());
        assert_eq!(&sess_acct.data[40..88], &shake256_48(msg)[..]);
        match sess_acct.data[0] {
            SESSION_ACCEPTED => return (true, cus),
            SESSION_REJECTED => return (false, cus),
            _ => {}
        }
        assert!(cus.len() < 16, "session does not converge");
        data = continue_data(set);
    }
}

/// One-shot `Verify` CU for KAT `i`, measured without the cap.
fn one_shot_cu(set: &Set, kat: &Kat) -> InstructionResult {
    let (mut m, program_id) = mollusk(heap_for(set));
    m.compute_budget.compute_unit_limit = 20_000_000;
    let key = Address::new_unique();
    m.process_instruction(
        &ix(
            program_id,
            vec![AccountMeta::new_readonly(key, false)],
            verify_data(set, &kat.sig, &kat.msg),
        ),
        &[(key, ready_account(set, &program_id, &kat.pk))],
    )
}

fn rejections(set: &Set) {
    let kats = (set.kats)();
    let kat = &kats[0];
    let (m, program_id) = mollusk(heap_for(set));
    let ready = ready_account(set, &program_id, &kat.pk);

    let mut msg = kat.msg.clone();
    msg[0] ^= 1;
    assert!(
        !session_verify(&m, program_id, set, &ready, &kat.sig, &msg).0,
        "tampered message"
    );
    let mut sig = kat.sig.clone();
    sig[7] ^= 0x40;
    assert!(
        !session_verify(&m, program_id, set, &ready, &sig, &kat.msg).0,
        "tampered s"
    );
    let other = ready_account(set, &program_id, &kats[1].pk);
    assert!(
        !session_verify(&m, program_id, set, &other, &kat.sig, &kat.msg).0,
        "wrong key"
    );

    let key = Address::new_unique();
    let run = |data: Vec<u8>, account: Account, signer: bool, writable: bool| {
        let meta = if writable {
            AccountMeta::new(key, signer)
        } else {
            AccountMeta::new_readonly(key, signer)
        };
        m.process_instruction(&ix(program_id, vec![meta], data), &[(key, account)])
            .program_result
    };
    // Variant mismatch, not-ready and foreign keys are refused.
    let mut data = verify_data(set, &kat.sig, &kat.msg);
    data[1] = if set.id == 1 { 2 } else { 1 };
    assert!(
        run(data, ready.clone(), false, false).is_err(),
        "variant mismatch"
    );
    let mut expanding = ready.clone();
    expanding.data[0] = 1;
    assert!(
        !session_verify(&m, program_id, set, &expanding, &kat.sig, &kat.msg).0,
        "not ready"
    );
    let mut foreign = ready.clone();
    foreign.owner = Address::new_unique();
    assert!(
        !session_verify(&m, program_id, set, &foreign, &kat.sig, &kat.msg).0,
        "foreign key owner"
    );
    // Register needs the key account's signature, an exact size and a full cpk.
    let empty = program_account(KEY_HEADER_LEN + set.prepared_len, &program_id);
    assert!(
        run(register_data(set, &kat.pk), empty.clone(), false, true).is_err(),
        "unsigned register"
    );
    let short = program_account(KEY_HEADER_LEN + set.prepared_len - 8, &program_id);
    assert!(
        run(register_data(set, &kat.pk), short, true, true).is_err(),
        "undersized account"
    );
    assert!(
        run(
            register_data(set, &kat.pk[..set.pk_len - 1]),
            empty,
            true,
            true
        )
        .is_err(),
        "short cpk"
    );

    // A session cannot be continued against a different key.
    let (sess, k1, k2) = (
        Address::new_unique(),
        Address::new_unique(),
        Address::new_unique(),
    );
    let sess_acct = program_account(SESSION_HEADER_LEN + set.workspace_len, &program_id);
    // A small budget so `VerifyBegin` leaves the session pending.
    let mut m_small = Mollusk::new(&program_id, "../target/deploy/program");
    m_small.compute_budget.compute_unit_limit = 300_000;
    let begin_ix = |signer: bool| {
        ix(
            program_id,
            vec![
                AccountMeta::new(sess, signer),
                AccountMeta::new_readonly(k1, false),
            ],
            begin_data(set, &kat.sig, &kat.msg),
        )
    };
    let r = m_small.process_instruction(
        &begin_ix(false),
        &[(sess, sess_acct.clone()), (k1, ready.clone())],
    );
    assert!(
        r.program_result.is_err(),
        "VerifyBegin without the session's signature"
    );
    let r = m_small.process_instruction(&begin_ix(true), &[(sess, sess_acct), (k1, ready.clone())]);
    ok(&r, "begin");
    let pending = r.get_account(&sess).unwrap().clone();
    assert_eq!(pending.data[0], 1, "session should still be pending");
    let r = m_small.process_instruction(
        &ix(
            program_id,
            vec![
                AccountMeta::new(sess, false),
                AccountMeta::new_readonly(k2, false),
            ],
            continue_data(set),
        ),
        &[(sess, pending), (k2, ready)],
    );
    assert!(
        r.program_result.is_err(),
        "continue against another key account"
    );
}

/// Serialized TXv1 size: version byte + message + one signature per signer.
///
/// Compiles `ixs` the way a client would (payer first, then signers, then
/// the rest, each address once) into a `solana-message` v1 message and
/// asks it for its wire size. Compiled by hand because the message crate
/// and Mollusk sit on different `solana-instruction` majors.
fn txv1_size(payer: &Address, ixs: &[Instruction], config: TransactionConfig) -> usize {
    use solana_message::{MessageHeader, compiled_instruction::CompiledInstruction};
    let mut keys = vec![*payer];
    let mut signers = 1u8;
    for ix in ixs {
        for m in &ix.accounts {
            if m.is_signer && !keys.contains(&m.pubkey) {
                keys.push(m.pubkey);
                signers += 1;
            }
        }
    }
    for ix in ixs {
        for k in ix.accounts.iter().map(|m| m.pubkey).chain([ix.program_id]) {
            if !keys.contains(&k) {
                keys.push(k);
            }
        }
    }
    let at = |k: &Address| keys.iter().position(|x| x == k).unwrap() as u8;
    let compiled = ixs
        .iter()
        .map(|ix| CompiledInstruction {
            program_id_index: at(&ix.program_id),
            accounts: ix.accounts.iter().map(|m| at(&m.pubkey)).collect(),
            data: ix.data.clone(),
        })
        .collect();
    let header = MessageHeader {
        num_required_signatures: signers,
        num_readonly_signed_accounts: 0,
        num_readonly_unsigned_accounts: 0,
    };
    let msg = v1::Message::new(header, config, Default::default(), keys, compiled);
    1 + msg.size() + v1::SIGNATURE_SIZE * signers as usize
}

/// `SystemProgram::CreateAccount` (built by hand to avoid another crate).
fn create_account(payer: Address, new: Address, space: u64, owner: Address) -> Instruction {
    let mut data = vec![0u8; 4];
    data.extend_from_slice(&1_000_000_000u64.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Instruction {
        program_id: Address::default(),
        accounts: vec![AccountMeta::new(payer, true), AccountMeta::new(new, true)],
        data,
    }
}

/// (registration tx, largest verify tx) sizes in TXv1 bytes.
fn tx_sizes(set: &Set) -> (usize, usize) {
    let kat = &(set.kats)()[0];
    let (payer, key, sess, program_id) = (
        Address::new_unique(),
        Address::new_unique(),
        Address::new_unique(),
        Address::new_unique(),
    );
    let config = TransactionConfig {
        compute_unit_limit: Some(CU_CAP as u32),
        // TXv1 defaults this to 0: it must cover the key account + program.
        loaded_accounts_data_size_limit: Some(1024 * 1024),
        heap_size: Some(heap_for(set)),
        ..Default::default()
    };
    let register = vec![
        create_account(
            payer,
            key,
            (KEY_HEADER_LEN + set.prepared_len) as u64,
            program_id,
        ),
        ix(
            program_id,
            vec![AccountMeta::new(key, true)],
            register_data(set, &kat.pk),
        ),
    ];
    let reg = txv1_size(&payer, &register, config);
    let one_shot = vec![ix(
        program_id,
        vec![AccountMeta::new_readonly(key, false)],
        verify_data(set, &kat.sig, &kat.msg),
    )];
    let begin = vec![ix(
        program_id,
        vec![
            AccountMeta::new(sess, true),
            AccountMeta::new_readonly(key, false),
        ],
        begin_data(set, &kat.sig, &kat.msg),
    )];
    let ver = txv1_size(&payer, &one_shot, config).max(txv1_size(&payer, &begin, config));
    (reg, ver)
}

macro_rules! suite {
    ($m:ident, $set:expr) => {
        mod $m {
            use super::*;

            #[test]
            fn register_expand_verify_on_chain() {
                let set = &$set;
                let kat = &(set.kats)()[0];
                let (m, program_id) = mollusk(heap_for(set));
                let (account, cus) = register_flow(&m, program_id, set, &kat.pk);
                println!(
                    "{} register+expand: {} instructions, CU {:?} (total {})",
                    set.name,
                    cus.len(),
                    cus,
                    cus.iter().sum::<u64>()
                );
                assert!(cus.iter().all(|&c| c <= CU_CAP));
                let (accepted, _) =
                    session_verify(&m, program_id, set, &account, &kat.sig, &kat.msg);
                assert!(accepted, "verify against the on-chain-registered key");
            }

            #[test]
            fn session_verify_all_kats() {
                let set = &$set;
                let (m, program_id) = mollusk(heap_for(set));
                let mut all = Vec::new();
                for (i, kat) in (set.kats)().iter().enumerate() {
                    let account = ready_account(set, &program_id, &kat.pk);
                    let (accepted, cus) =
                        session_verify(&m, program_id, set, &account, &kat.sig, &kat.msg);
                    assert!(accepted, "session verify KAT {i}");
                    all.push(cus);
                }
                let totals: Vec<u64> = all.iter().map(|c| c.iter().sum()).collect();
                println!(
                    "{} session verify (10 KATs): {} transactions, CU {:?} (KAT0), total {}..{}",
                    set.name,
                    all[0].len(),
                    all[0],
                    totals.iter().min().unwrap(),
                    totals.iter().max().unwrap()
                );
            }

            #[test]
            fn one_shot_verify() {
                let set = &$set;
                let cus: Vec<u64> = (set.kats)()
                    .iter()
                    .map(|kat| {
                        let r = one_shot_cu(set, kat);
                        ok(&r, "one-shot verify");
                        r.compute_units_consumed
                    })
                    .collect();
                println!(
                    "{} one-shot verify (10 KATs, heap {} KiB): min {} / max {} CU",
                    set.name,
                    heap_for(set) / 1024,
                    cus.iter().min().unwrap(),
                    cus.iter().max().unwrap()
                );
                assert_eq!(
                    cus.iter().all(|&c| c <= CU_CAP),
                    set.one_shot,
                    "one-shot fit changed"
                );
            }

            #[test]
            fn rejects() {
                rejections(&$set);
            }

            #[test]
            fn transactions_fit_txv1() {
                let (reg, ver) = tx_sizes(&$set);
                println!(
                    "{} TXv1 sizes: register {reg} B, verify {ver} B (limit {TXV1_MAX})",
                    $set.name
                );
                assert!(reg <= TXV1_MAX, "registration tx is {reg} B");
                assert!(ver <= TXV1_MAX, "verify tx is {ver} B");
            }
        }
    };
}

suite!(mayo1, MAYO1);
suite!(mayo2, MAYO2);
suite!(mayo3, MAYO3);

/// The point of TXv1 here: every compact key but MAYO-1's alone overflows a
/// legacy transaction, and MAYO-1's registration transaction does too, so
/// without TXv1 every upload would have to be split.
#[test]
fn keys_need_txv1() {
    for set in [&MAYO1, &MAYO2, &MAYO3] {
        let (reg, _) = tx_sizes(set);
        assert!(reg > LEGACY_MAX && reg <= TXV1_MAX, "{}: {reg}", set.name);
    }
}
