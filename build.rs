//! On the Solana target, assemble the hand-scheduled sBPF kernels in
//! `asm/` and link them. Host builds use the Rust implementations.
//!
//! The assembler is the platform-tools `clang` that ships next to the
//! platform-tools `rustc` (`cargo build-sbf` sets `RUSTC` to it);
//! `MAYO_SBF_CLANG` / `MAYO_SBF_AR` override.

use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=asm/aes128.s");
    println!("cargo:rerun-if-changed=asm/multiply_bins.s");
    println!("cargo:rerun-if-changed=asm/ps_col.s");
    println!("cargo:rerun-if-changed=asm/sps_fan.s");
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
    let mut objs = Vec::new();
    for name in ["aes128", "multiply_bins", "ps_col", "sps_fan"] {
        let obj = out.join(format!("{name}.o"));
        let st = Command::new(&clang)
            .arg(format!("--target={target}"))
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
