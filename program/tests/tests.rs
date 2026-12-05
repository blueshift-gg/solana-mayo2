//! Mollusk SBF tests for the MAYO-2 (Round 3) demo program, run against the
//! built `.so` (`cargo build-sbf --manifest-path program/Cargo.toml`).
//!
//! Every instruction runs under the mainnet per-transaction cap of 1.4M CU
//! — registration is *designed* to fill that budget and resume — and the
//! printed compute units are the README benchmark numbers.

use host_tests::{Kat, mayo2_kats, mayo2_soak};
use mollusk_svm::Mollusk;
use mollusk_svm::result::InstructionResult;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_mayo2::{MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN, Mayo2PreparedPubkey};
use solana_message::v1::{self, TransactionConfig};

const KEY_HEADER_LEN: usize = 32;
const KEY_LEN: usize = KEY_HEADER_LEN + MAYO2_PREPARED_PUBKEY_LEN;
const CU_CAP: u64 = 1_400_000;
const KEY_READY: u8 = 2;
/// SIMD-0385 / SIMD-0296 TXv1 size limit, and the legacy limit.
const TXV1_MAX: usize = v1::MAX_TRANSACTION_SIZE;
const LEGACY_MAX: usize = 1232;

fn prepare(pk: &[u8]) -> Vec<u8> {
    Mayo2PreparedPubkey::new_boxed(&pk.try_into().unwrap())
        .as_bytes()
        .to_vec()
}

fn mollusk() -> (Mollusk, Address) {
    let program_id = Address::new_unique();
    let mut m = Mollusk::new(&program_id, "../target/deploy/program");
    m.compute_budget.compute_unit_limit = CU_CAP;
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

fn ix(program_id: Address, meta: AccountMeta, data: Vec<u8>) -> Instruction {
    Instruction {
        program_id,
        accounts: vec![meta],
        data,
    }
}

fn register_data(pk: &[u8]) -> Vec<u8> {
    [&[0][..], pk].concat()
}
fn verify_data(sig: &[u8], msg: &[u8]) -> Vec<u8> {
    [&[2][..], sig, msg].concat()
}

fn ok(r: &InstructionResult, what: &str) {
    assert!(!r.program_result.is_err(), "{what}: {:?}", r.program_result);
}

/// A key account holding an already-prepared key (as if registered earlier).
fn ready_account(program_id: &Address, pk: &[u8]) -> Account {
    let mut a = program_account(KEY_LEN, program_id);
    a.data[0] = KEY_READY;
    a.data[KEY_HEADER_LEN..].copy_from_slice(&prepare(pk));
    a
}

fn verify(
    m: &Mollusk,
    program_id: Address,
    account: Account,
    sig: &[u8],
    msg: &[u8],
) -> InstructionResult {
    let key = Address::new_unique();
    m.process_instruction(
        &ix(
            program_id,
            AccountMeta::new_readonly(key, false),
            verify_data(sig, msg),
        ),
        &[(key, account)],
    )
}

/// Register a key on chain, crank `Expand` until ready, check the account
/// matches the host-prepared key bit-for-bit, and verify against it.
#[test]
fn register_expand_verify_on_chain() {
    let kat = &mayo2_kats()[0];
    let (m, program_id) = mollusk();
    let key = Address::new_unique();
    let mut account = program_account(KEY_LEN, &program_id);
    let mut cus = Vec::new();
    let r = m.process_instruction(
        &ix(
            program_id,
            AccountMeta::new(key, true),
            register_data(&kat.pk),
        ),
        &[(key, account.clone())],
    );
    ok(&r, "register");
    cus.push(r.compute_units_consumed);
    account = r.get_account(&key).unwrap().clone();
    while account.data[0] != KEY_READY {
        assert!(cus.len() < 32, "expansion does not converge");
        let r = m.process_instruction(
            &ix(program_id, AccountMeta::new(key, false), vec![1]),
            &[(key, account.clone())],
        );
        ok(&r, "expand");
        cus.push(r.compute_units_consumed);
        account = r.get_account(&key).unwrap().clone();
    }
    println!(
        "MAYO-2 register+expand: {} instructions, CU {:?} (total {})",
        cus.len(),
        cus,
        cus.iter().sum::<u64>()
    );
    assert!(cus.iter().all(|&c| c <= CU_CAP));
    assert_eq!(
        &account.data[KEY_HEADER_LEN..],
        &prepare(&kat.pk)[..],
        "on-chain expansion differs from host"
    );
    assert_eq!(&account.data[8..24], &kat.pk[..16]);

    ok(
        &verify(&m, program_id, account.clone(), &kat.sig, &kat.msg),
        "verify against the registered key",
    );
    // A second Register is refused.
    let r = m.process_instruction(
        &ix(
            program_id,
            AccountMeta::new(key, true),
            register_data(&kat.pk),
        ),
        &[(key, account)],
    );
    assert!(r.program_result.is_err(), "second Register must fail");
}

#[test]
fn verify_all_kats() {
    let (m, program_id) = mollusk();
    let cus: Vec<u64> = mayo2_kats()
        .iter()
        .enumerate()
        .map(|(i, kat)| {
            let r = verify(
                &m,
                program_id,
                ready_account(&program_id, &kat.pk),
                &kat.sig,
                &kat.msg,
            );
            ok(&r, &format!("verify KAT {i}"));
            r.compute_units_consumed
        })
        .collect();
    println!(
        "MAYO-2 verify (10 KATs): min {} / max {} CU",
        cus.iter().min().unwrap(),
        cus.iter().max().unwrap()
    );
    assert!(cus.iter().all(|&c| c <= CU_CAP));
}

#[test]
fn rejects() {
    let kats = mayo2_kats();
    let kat: &Kat = &kats[0];
    let (m, program_id) = mollusk();
    let ready = ready_account(&program_id, &kat.pk);

    let mut msg = kat.msg.clone();
    msg[0] ^= 1;
    assert!(
        verify(&m, program_id, ready.clone(), &kat.sig, &msg)
            .program_result
            .is_err(),
        "tampered message"
    );
    let mut sig = kat.sig.clone();
    sig[7] ^= 0x40;
    assert!(
        verify(&m, program_id, ready.clone(), &sig, &kat.msg)
            .program_result
            .is_err(),
        "tampered s"
    );
    let other = ready_account(&program_id, &kats[1].pk);
    assert!(
        verify(&m, program_id, other, &kat.sig, &kat.msg)
            .program_result
            .is_err(),
        "wrong key"
    );

    let mut expanding = ready.clone();
    expanding.data[0] = 1;
    assert!(
        verify(&m, program_id, expanding, &kat.sig, &kat.msg)
            .program_result
            .is_err(),
        "not ready"
    );
    let mut foreign = ready.clone();
    foreign.owner = Address::new_unique();
    assert!(
        verify(&m, program_id, foreign, &kat.sig, &kat.msg)
            .program_result
            .is_err(),
        "foreign owner"
    );

    let key = Address::new_unique();
    let run = |data: Vec<u8>, account: Account, signer: bool| {
        m.process_instruction(
            &ix(program_id, AccountMeta::new(key, signer), data),
            &[(key, account)],
        )
        .program_result
    };
    let empty = program_account(KEY_LEN, &program_id);
    assert!(
        run(register_data(&kat.pk), empty.clone(), false).is_err(),
        "unsigned register"
    );
    let short = program_account(KEY_LEN - 8, &program_id);
    assert!(
        run(register_data(&kat.pk), short, true).is_err(),
        "undersized account"
    );
    assert!(
        run(register_data(&kat.pk[..MAYO2_PUBKEY_LEN - 1]), empty, true).is_err(),
        "short cpk"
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

/// The point of TXv1 here: the registration transaction (account creation +
/// the 2 928-byte compact key) overflows a legacy transaction but fits one
/// TXv1 transaction, so the key upload is never split.
#[test]
fn transactions_fit_txv1() {
    let kat = &mayo2_kats()[0];
    let (payer, key, program_id) = (
        Address::new_unique(),
        Address::new_unique(),
        Address::new_unique(),
    );
    let config = TransactionConfig {
        compute_unit_limit: Some(CU_CAP as u32),
        // TXv1 defaults this to 0: it must cover the key account + program.
        loaded_accounts_data_size_limit: Some(512 * 1024),
        ..Default::default()
    };
    let register = [
        create_account(payer, key, KEY_LEN as u64, program_id),
        ix(
            program_id,
            AccountMeta::new(key, true),
            register_data(&kat.pk),
        ),
    ];
    let reg = txv1_size(&payer, &register, config);
    let ver = txv1_size(
        &payer,
        &[ix(
            program_id,
            AccountMeta::new_readonly(key, false),
            verify_data(&kat.sig, &kat.msg),
        )],
        config,
    );
    println!("MAYO-2 TXv1 sizes: register {reg} B, verify {ver} B (limit {TXV1_MAX})");
    assert!(
        reg > LEGACY_MAX && reg <= TXV1_MAX,
        "registration tx is {reg} B"
    );
    assert!(ver <= LEGACY_MAX, "verify tx is {ver} B");
}

/// The sBPF kernels (`asm/`) only run on chain, so check them there on the
/// whole MAYO-C soak corpus (4 keys × 32 signatures): every signature
/// verifies, and a single flipped bit in each is rejected.
#[test]
fn soak_corpus_on_chain() {
    let (m, program_id) = mollusk();
    let soak = mayo2_soak();
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut account = None;
    let mut last_pk = Vec::new();
    for (i, r) in soak.iter().enumerate() {
        if r.pk != last_pk {
            account = Some(ready_account(&program_id, &r.pk));
            last_pk = r.pk.clone();
        }
        let acct = account.clone().unwrap();
        ok(
            &verify(&m, program_id, acct.clone(), &r.sig, &r.msg),
            &format!("soak record {i}"),
        );
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let mut sig = r.sig.clone();
        let bit = (seed % (8 * sig.len() as u64)) as usize;
        sig[bit / 8] ^= 1 << (bit % 8);
        assert!(
            verify(&m, program_id, acct, &sig, &r.msg)
                .program_result
                .is_err(),
            "soak record {i}: flipped signature bit {bit} accepted"
        );
    }
}

/// The demo program's accept / reject must equal the host verifier's on a
/// batch of near-valid signatures: for every soak record, mutations of
/// `s` nibbles (to every other value), salt bytes, the last `s` byte's high
/// nibble, the message, and a no-op "mutation" (which must still verify).
/// `sbf-diff/` compares the whole evaluated vector; this checks the real
/// program end to end.
#[test]
fn mutated_batch_matches_host() {
    use solana_mayo2::{Mayo2Pubkey, Mayo2Signature};
    let (m, program_id) = mollusk();
    let soak = mayo2_soak();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let (mut account, mut prep, mut last_pk) = (None, None, Vec::new());
    let (mut runs, mut accepted) = (0, 0);
    for (i, r) in soak.iter().enumerate().step_by(4) {
        if r.pk != last_pk {
            account = Some(ready_account(&program_id, &r.pk));
            prep = Some(Mayo2PreparedPubkey::new_boxed(
                &Mayo2Pubkey::try_from(&r.pk[..]).unwrap(),
            ));
            last_pk = r.pk.clone();
        }
        let (acct, prep) = (account.as_ref().unwrap(), prep.as_deref().unwrap());
        for j in 0..6 {
            let (mut sig, mut msg) = (r.sig.clone(), r.msg.clone());
            match j {
                0 => {} // unchanged: must verify
                1 => {
                    let at = (next() % 430) as usize;
                    sig[at / 2] ^= ((1 + next() % 15) as u8) << (4 * (at % 2));
                }
                2 => sig[214] ^= 0x80,
                3 => sig[215 + (next() % 24) as usize] ^= 1 << (next() % 8),
                4 => msg.push(0),
                _ => {
                    let at = (next() % 239) as usize;
                    sig[at] ^= 1 + (next() % 255) as u8;
                }
            }
            let host = Mayo2Signature::try_from(&sig[..])
                .unwrap()
                .verify_with_prepared(&msg, prep);
            let chain = !verify(&m, program_id, acct.clone(), &sig, &msg)
                .program_result
                .is_err();
            assert_eq!(chain, host, "soak record {i}, mutation {j}");
            assert_eq!(host, j == 0, "soak record {i}, mutation {j}");
            runs += 1;
            accepted += chain as usize;
        }
    }
    println!("mutated batch: {runs} on-chain verifies, {accepted} accepted");
}
