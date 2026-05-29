//! Regenerate the prepared-pubkey blob baked into the demo program.
//! Run with:
//!
//! ```sh
//! cargo test -p host-tests --test regen_prepared -- --ignored
//! ```
//!
//! Writes `program/tests/fixtures/mayo.prepared` (106 272 bytes,
//! little-endian limbs, 8-aligned by construction) — the EPK expanded
//! from KAT vector 0's compact public key. The fixture is included as
//! `static PREPARED_BYTES` in the demo program for the `mode = 1`
//! (compile-time prepared pubkey) path. We also drop `mayo.pk`,
//! `mayo.sig`, and `mayo.msg` next to it so the Mollusk tests don't
//! need to re-parse the KAT.

use std::fs;
use std::path::PathBuf;

use solana_mayo::{MAYO2_PREPARED_PUBKEY_LEN, Mayo2Pubkey};

mod fixtures;
use fixtures::VECTORS;

#[repr(C, align(8))]
struct AlignedEpk([u8; MAYO2_PREPARED_PUBKEY_LEN]);

fn program_fixture_dir() -> PathBuf {
    // host-tests/Cargo.toml ── parent → workspace root, then descend.
    let manifest = env!("CARGO_MANIFEST_DIR");
    let mut p = PathBuf::from(manifest);
    p.pop(); // pop host-tests
    p.push("program");
    p.push("tests");
    p.push("fixtures");
    p
}

#[test]
#[ignore]
fn regenerate_program_fixtures() {
    let v0 = &VECTORS[0];
    let pk = Mayo2Pubkey::try_from(v0.pk).expect("KAT pk decode");
    let mut prepared = Box::new(AlignedEpk([0u8; MAYO2_PREPARED_PUBKEY_LEN]));
    pk.prepare_into(&mut prepared.0).expect("prepare_into");

    let dir = program_fixture_dir();
    fs::create_dir_all(&dir).expect("create fixtures dir");
    fs::write(dir.join("mayo.prepared"), prepared.0).expect("write mayo.prepared");
    fs::write(dir.join("mayo.pk"), v0.pk).expect("write mayo.pk");
    fs::write(dir.join("mayo.sig"), v0.sig).expect("write mayo.sig");
    fs::write(dir.join("mayo.msg"), v0.msg).expect("write mayo.msg");

    println!("wrote {}/mayo.{{prepared,pk,sig,msg}}", dir.display());
}
