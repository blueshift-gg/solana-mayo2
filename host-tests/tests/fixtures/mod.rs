//! MAYO-2 (Round 2) NIST KAT vectors — the first 5 entries of
//! `KAT/PQCsignKAT_24_MAYO_2.rsp` from the official MAYO-C repo, baked
//! in as separate binary files (matches the layout used in the
//! `solana-hawk512` sibling crate).
//!
//! Each vector is a triple: compact public key (4912 B), message, and
//! detached signature (186 B).

// Fields read by some tests but not all; the unused-warning fires per
// integration-test crate rather than per workspace, so we silence it.
#[allow(dead_code)]
pub struct KatVector {
    pub pk: &'static [u8],
    pub msg: &'static [u8],
    pub sig: &'static [u8],
}

pub const VECTORS: &[KatVector] = &[
    KatVector {
        pk: include_bytes!("mayo2_kat0.pk"),
        msg: include_bytes!("mayo2_kat0.msg"),
        sig: include_bytes!("mayo2_kat0.sig"),
    },
    KatVector {
        pk: include_bytes!("mayo2_kat1.pk"),
        msg: include_bytes!("mayo2_kat1.msg"),
        sig: include_bytes!("mayo2_kat1.sig"),
    },
    KatVector {
        pk: include_bytes!("mayo2_kat2.pk"),
        msg: include_bytes!("mayo2_kat2.msg"),
        sig: include_bytes!("mayo2_kat2.sig"),
    },
    KatVector {
        pk: include_bytes!("mayo2_kat3.pk"),
        msg: include_bytes!("mayo2_kat3.msg"),
        sig: include_bytes!("mayo2_kat3.sig"),
    },
    KatVector {
        pk: include_bytes!("mayo2_kat4.pk"),
        msg: include_bytes!("mayo2_kat4.msg"),
        sig: include_bytes!("mayo2_kat4.sig"),
    },
];
