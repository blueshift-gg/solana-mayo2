//! Rust ↔ Lean bridge, part 1: the constants the Lean proofs are about are
//! the constants the Rust code runs with.
//!
//! The Lean development (`formal_verification/`) restates every parameter
//! set and the `multiply_bins` chain order; its theorems (whip tables are
//! bijections onto unordered pairs, the sizes, the reduction taps, the
//! schedule computing Σ v·bins[v], …) are only about the code if those
//! restatements match. This test parses the Lean `def`s and compares them
//! with `src/params.rs` / `src/gf16.rs`, so a drift on either side fails
//! CI. Part 2 is the spec-mirror differential (`tests/differential.rs`).

use solana_mayo::params::{mayo1, mayo2, mayo3};

const PARAMS: &str = include_str!("../../formal_verification/Mayo/Params.lean");
const BINS: &str = include_str!("../../formal_verification/Mayo/MultiplyBins.lean");

/// The numbers in `def <name> ... := <expr>` (a single number or a
/// `[ ... ]` list, possibly over several lines).
fn lean_def(src: &str, name: &str) -> Vec<usize> {
    let start = src
        .lines()
        .position(|l| {
            let l = l.trim_start();
            l.starts_with(&format!("def {name} ")) || l.starts_with(&format!("def {name}:"))
        })
        .unwrap_or_else(|| panic!("no `def {name}` in the Lean sources"));
    let mut body = String::new();
    for line in src.lines().skip(start) {
        let line = line.split("--").next().unwrap();
        body.push_str(line);
        body.push('\n');
        let rhs = body.split_once(":=").map(|(_, r)| r.trim()).unwrap_or("");
        if !rhs.is_empty() && (!rhs.starts_with('[') || rhs.contains(']')) {
            break;
        }
    }
    let rhs = body.split_once(":=").unwrap().1;
    let rhs = rhs.split(']').next().unwrap();
    rhs.split(|c: char| !c.is_ascii_digit())
        .filter(|t| !t.is_empty())
        .map(|t| t.parse().unwrap())
        .collect()
}

fn scalar(src: &str, name: &str) -> usize {
    let v = lean_def(src, name);
    assert_eq!(v.len(), 1, "`{name}` is not a single number: {v:?}");
    v[0]
}

macro_rules! pin_set {
    ($test:ident, $p:ident, $lean:literal) => {
        #[test]
        fn $test() {
            let d = |field: &str| format!("{}{}", $lean, field);
            assert_eq!(scalar(PARAMS, &d("N")), $p::N);
            assert_eq!(scalar(PARAMS, &d("M")), $p::M);
            assert_eq!(scalar(PARAMS, &d("O")), $p::O);
            assert_eq!(scalar(PARAMS, &d("K")), $p::K);
            assert_eq!(scalar(PARAMS, &d("Salt")), $p::SALT_BYTES);
            assert_eq!(scalar(PARAMS, &d("Digest")), $p::DIGEST_BYTES);
            let f: Vec<usize> = $p::F_TAIL.iter().map(|&x| x as usize).collect();
            assert_eq!(lean_def(PARAMS, &d("FTail")), f);
            let w: Vec<usize> = $p::WHIP_POS.iter().map(|&x| x as usize).collect();
            assert_eq!(lean_def(PARAMS, &d("WhipPos")), w);
        }
    };
}

pin_set!(mayo1_params_match_lean, mayo1, "mayo1");
pin_set!(mayo2_params_match_lean, mayo2, "mayo2");
pin_set!(mayo3_params_match_lean, mayo3, "mayo3");

#[test]
fn chain_order_matches_lean() {
    assert_eq!(lean_def(BINS, "chainXInv"), [5, 10, 7, 14, 15, 13, 9, 1]);
    assert_eq!(lean_def(BINS, "chainX"), [11, 12, 6, 3, 8, 4, 2]);
}
