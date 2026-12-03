//! On the Solana target, assemble the hand-scheduled sBPF kernels in
//! `asm/` and link them. Host builds use the Rust implementations.
//!
//! The assembler is the platform-tools `clang` that ships next to the
//! platform-tools `rustc` (`cargo build-sbf` sets `RUSTC` to it);
//! `MAYO_SBF_CLANG` / `MAYO_SBF_AR` override. The AES kernel's 3 MiB of
//! byte-pair tables are computed here (see `asm/gen_aes.py`) and pulled in
//! with `.incbin`.

use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=asm/aes128.s");
    println!("cargo:rerun-if-changed=asm/ps_col.s");
    println!("cargo:rerun-if-changed=asm/sps_slot.s");
    println!("cargo:rerun-if-env-changed=MAYO_SBF_CLANG");
    println!("cargo:rerun-if-env-changed=MAYO_SBF_AR");
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("solana") {
        return;
    }
    let llvm_bin = || {
        // Resolve rustup's `solana` toolchain symlink to platform-tools.
        let rustc = PathBuf::from(std::env::var("RUSTC").expect("RUSTC"));
        let rustc = std::fs::canonicalize(&rustc).unwrap_or(rustc);
        // <platform-tools>/rust/bin/rustc → <platform-tools>/llvm/bin
        let pt = rustc
            .parent()
            .and_then(|p| p.parent())
            .and_then(|p| p.parent())
            .expect("platform-tools");
        pt.join("llvm").join("bin")
    };
    let clang = std::env::var("MAYO_SBF_CLANG")
        .map(PathBuf::from)
        .unwrap_or_else(|_| llvm_bin().join("clang"));
    let ar = std::env::var("MAYO_SBF_AR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| llvm_bin().join("llvm-ar"));
    let target = std::env::var("TARGET").expect("TARGET");
    let out = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR"));
    write_aes_tables(&out);
    let mut objs = Vec::new();
    for name in ["aes128", "ps_col", "sps_slot"] {
        let obj = out.join(format!("{name}.o"));
        let st = Command::new(&clang)
            .arg(format!("--target={target}"))
            .arg("-I")
            .arg(&out)
            .arg("-c")
            .arg(format!("asm/{name}.s"))
            .arg("-o")
            .arg(&obj)
            .status()
            .unwrap_or_else(|e| panic!("running {}: {e}", clang.display()));
        assert!(st.success(), "assembling asm/{name}.s failed");
        objs.push(obj);
    }
    let lib = out.join("libmayo_asm.a");
    let _ = std::fs::remove_file(&lib);
    let st = Command::new(&ar)
        .arg("crs")
        .arg(&lib)
        .args(&objs)
        .status()
        .expect("llvm-ar");
    assert!(st.success(), "archiving the sBPF kernels failed");
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=mayo_asm");
}

/// The AES kernel's tables (layout in `asm/gen_aes.py`).
fn write_aes_tables(out: &std::path::Path) {
    fn mul(mut a: u8, mut b: u8) -> u8 {
        let mut r = 0;
        while b != 0 {
            if b & 1 != 0 {
                r ^= a;
            }
            a = (a << 1) ^ if a & 0x80 != 0 { 0x1b } else { 0 };
            b >>= 1;
        }
        r
    }
    // FIPS-197 S-box: GF(2^8) inverse, then the affine map.
    let mut sbox = [0u8; 256];
    for (x, s) in sbox.iter_mut().enumerate() {
        let inv = (1..=255u8).find(|&y| mul(x as u8, y) == 1).unwrap_or(0);
        let mut v = inv;
        for i in 1..5 {
            v ^= inv.rotate_left(i);
        }
        *s = v ^ 0x63;
    }
    assert_eq!((sbox[0], sbox[1], sbox[0x53]), (0x63, 0x7c, 0xed));
    let te = |k: u32, x: usize| -> u32 {
        let s = sbox[x] as u32;
        let s2 = mul(sbox[x], 2) as u32;
        (s2 | (s << 8) | (s << 16) | ((s2 ^ s) << 24)).rotate_left(8 * k)
    };
    let pair_form = |w: u32| -> u64 { ((w as u64 & 0xffff) << 4) | ((w as u64 >> 16) << 36) };
    let mut pair = [Vec::with_capacity(1 << 20), Vec::with_capacity(1 << 20)];
    let mut fin = Vec::with_capacity(1 << 20);
    for idx in 0..1usize << 16 {
        let (lo, hi) = (idx & 0xff, idx >> 8);
        for (h, t) in pair.iter_mut().enumerate() {
            let h = h as u32;
            t.extend_from_slice(&pair_form(te(2 * h, lo)).to_le_bytes());
            t.extend_from_slice(&pair_form(te(2 * h + 1, hi)).to_le_bytes());
        }
        let (sl, sh) = (sbox[lo] as u32, sbox[hi] as u32);
        for w in [sl, sh << 8, sl << 16, sh << 24] {
            fin.extend_from_slice(&w.to_le_bytes());
        }
    }
    std::fs::write(out.join("aes_pair0.bin"), &pair[0]).expect("aes_pair0.bin");
    std::fs::write(out.join("aes_pair1.bin"), &pair[1]).expect("aes_pair1.bin");
    std::fs::write(out.join("aes_final.bin"), &fin).expect("aes_final.bin");
}
