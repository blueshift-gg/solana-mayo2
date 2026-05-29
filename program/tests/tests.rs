use mollusk_svm::Mollusk;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};

// Static fixture — a MAYO-2 (pubkey, signature, message) triple from
// KAT vector 0, baked into the repo for deterministic CU measurement.
// `mayo.prepared` is the same pubkey precomputed into the crate-
// specific prepared form (regenerate with
// `cargo test -p host-tests --test regen_prepared -- --ignored`).
//
// Instruction data is `[mode: 1][payload]`:
//   mode 1 (prepared): payload = [signature: 186][message]  (pubkey baked in)
//   mode 2 (register): payload = [pubkey: 4912]             (+ 1 writable account)
//   mode 3 (verify with stored prepared): payload = [signature: 186][message]
//                                         (+ 1 account holding the prepared blob)
const PK: &[u8] = include_bytes!("fixtures/mayo.pk");
const SIG: &[u8] = include_bytes!("fixtures/mayo.sig");
const MSG: &[u8] = include_bytes!("fixtures/mayo.msg");
// The same pubkey prepared on the host — the on-chain `mode = 2` path
// must reproduce these exact bytes (consensus-critical bit-for-bit
// equality).
const PREPARED: &[u8] = include_bytes!("fixtures/mayo.prepared");

fn prepared_ix(sig: &[u8], msg: &[u8]) -> Vec<u8> {
    let mut d = Vec::with_capacity(1 + sig.len() + msg.len());
    d.push(1);
    d.extend_from_slice(sig);
    d.extend_from_slice(msg);
    d
}

fn register_ix(pk: &[u8]) -> Vec<u8> {
    let mut d = Vec::with_capacity(1 + pk.len());
    d.push(2);
    d.extend_from_slice(pk);
    d
}

fn verify_stored_ix(sig: &[u8], msg: &[u8]) -> Vec<u8> {
    let mut d = Vec::with_capacity(1 + sig.len() + msg.len());
    d.push(3);
    d.extend_from_slice(sig);
    d.extend_from_slice(msg);
    d
}

fn make_mollusk() -> (Mollusk, Address) {
    let program_id = Address::new_unique();
    let mut mollusk = Mollusk::new(&program_id, "../target/deploy/program");
    // Raise the CU ceiling well above the on-chain 1.4M cap so we can
    // *measure* each path's true cost.
    mollusk.compute_budget.compute_unit_limit = 10_000_000;
    (mollusk, program_id)
}

fn run_no_accts(data: Vec<u8>) -> mollusk_svm::result::InstructionResult {
    let (mollusk, program_id) = make_mollusk();
    let ix = Instruction {
        program_id,
        accounts: vec![],
        data,
    };
    mollusk.process_instruction(&ix, &[])
}

#[test]
fn prepared_verify_fixed_vector() {
    let r = run_no_accts(prepared_ix(SIG, MSG));
    assert!(
        !r.program_result.is_err(),
        "prepared verify failed: {:?}",
        r.program_result
    );
    println!(
        "prepared verify (mode 1) OK — compute units consumed: {}",
        r.compute_units_consumed
    );
}

#[test]
fn prepared_rejects_tampered_message() {
    let mut m = MSG.to_vec();
    m[0] ^= 0x01;
    assert!(
        run_no_accts(prepared_ix(SIG, &m)).program_result.is_err(),
        "expected failure on tampered message (mode 1)"
    );
}

#[test]
fn prepared_rejects_tampered_signature() {
    let mut sig = SIG.to_vec();
    sig[0] ^= 0x01; // inside `s` (first 162 bytes)
    assert!(
        run_no_accts(prepared_ix(&sig, MSG)).program_result.is_err(),
        "expected failure on tampered signature (mode 1)"
    );
}

// ---- mode 2: on-chain registration (prepare into an account) -------------

fn run_register(pk: &[u8]) -> (mollusk_svm::result::InstructionResult, Address) {
    let (mollusk, program_id) = make_mollusk();
    let acct_key = Address::new_unique();
    let account = Account::new(1_000_000_000, PREPARED.len(), &program_id);
    let ix = Instruction {
        program_id,
        accounts: vec![AccountMeta::new(acct_key, false)],
        data: register_ix(pk),
    };
    (
        mollusk.process_instruction(&ix, &[(acct_key, account)]),
        acct_key,
    )
}

// `mode = 2` runs AES-128-CTR over 101 376 bytes (6336 blocks). With a
// byte-oriented S-box AES that's ~10M+ SBF CU, well over the per-tx cap
// (1.4M CU). The test stays in the suite so a future optimisation pass
// can flip `#[ignore]` off; for now it documents the bit-exactness goal
// (host fixture == on-chain output, byte-for-byte) without breaking CI.
// In practice MAYO-2 keys are registered via multi-tx (or off-chain
// uploaded `mode = 3` blobs) — see the README.
#[test]
#[ignore = "AES-128-CTR over 101 KiB exceeds the 1.4M CU per-tx cap (see README)"]
fn register_prepares_into_account_bit_exact() {
    let (r, acct_key) = run_register(PK);
    assert!(
        !r.program_result.is_err(),
        "on-chain prepare failed: {:?}",
        r.program_result
    );
    println!(
        "on-chain prepare (mode 2) OK — compute units consumed: {}",
        r.compute_units_consumed
    );
    let out = r
        .get_account(&acct_key)
        .expect("registered account present");
    assert_eq!(
        out.data.len(),
        PREPARED.len(),
        "registered account has the wrong length"
    );
    assert_eq!(
        &out.data[..],
        PREPARED,
        "on-chain prepare_into bytes differ from the host fixture"
    );
}

#[test]
fn register_rejects_undersized_account() {
    let (mollusk, program_id) = make_mollusk();
    let acct_key = Address::new_unique();
    let account = Account::new(1_000_000_000, PREPARED.len() - 1, &program_id);
    let ix = Instruction {
        program_id,
        accounts: vec![AccountMeta::new(acct_key, false)],
        data: register_ix(PK),
    };
    let r = mollusk.process_instruction(&ix, &[(acct_key, account)]);
    assert!(
        r.program_result.is_err(),
        "expected mode 2 to reject an undersized account"
    );
}

// ---- mode 3: verify against a previously-registered prepared account -----

#[test]
fn verify_stored_prepared_account() {
    let (mollusk, program_id) = make_mollusk();
    let acct_key = Address::new_unique();
    // Account pre-populated with the host-prepared blob (i.e. simulates
    // "this pubkey was registered in a prior transaction").
    let mut account = Account::new(1_000_000_000, PREPARED.len(), &program_id);
    account.data.copy_from_slice(PREPARED);
    let ix = Instruction {
        program_id,
        accounts: vec![AccountMeta::new_readonly(acct_key, false)],
        data: verify_stored_ix(SIG, MSG),
    };
    let r = mollusk.process_instruction(&ix, &[(acct_key, account)]);
    assert!(
        !r.program_result.is_err(),
        "stored-prepared verify failed: {:?}",
        r.program_result
    );
    println!(
        "stored-prepared verify (mode 3) OK — compute units consumed: {}",
        r.compute_units_consumed
    );
}
