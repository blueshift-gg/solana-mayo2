//! Stepped expansion — `prepare_p3_into` then `expand_steps_into` /
//! `expand_steps_while` over arbitrary step splits, in any order, into a
//! buffer pre-filled with garbage — must be byte-identical to one-shot
//! `prepare_into`. Out-of-range ranges must be `Err` and write nothing;
//! misaligned buffers must be `Err`.
//!
//! Input: `seed (16) ‖ p3_seed (8) ‖ garbage:u8 ‖ order:u8 ‖ plan…` where
//! each plan entry is 3 bytes `how, len_lo, len_hi`.

#![no_main]

use libfuzzer_sys::fuzz_target;
use solana_mayo2::{MAYO2_EXPAND_STEPS, MAYO2_PREPARED_PUBKEY_LEN, MAYO2_PUBKEY_LEN, Mayo2Pubkey};

const LEN: usize = MAYO2_PREPARED_PUBKEY_LEN;
const STEPS: usize = MAYO2_EXPAND_STEPS;

#[repr(C, align(8))]
struct Buf([u8; LEN + 8]);

fn boxed(fill: u8) -> Box<Buf> {
    let mut b: Box<Buf> = unsafe { Box::new_zeroed().assume_init() };
    b.0.fill(fill);
    b
}

fn arr(b: &mut Buf, off: usize) -> &mut [u8; LEN] {
    (&mut b.0[off..off + LEN]).try_into().unwrap()
}

fuzz_target!(|data: &[u8]| {
    if data.len() < 26 {
        return;
    }
    let mut pk = [0u8; MAYO2_PUBKEY_LEN];
    pk[..16].copy_from_slice(&data[..16]);
    let mut x = u64::from_le_bytes(data[16..24].try_into().unwrap()) | 1;
    for b in pk[16..].iter_mut() {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *b = x as u8;
    }
    let (garbage, order, plan) = (data[24], data[25], &data[26..]);
    let pk = Mayo2Pubkey::from_bytes(pk);
    let seed = pk.pk_seed();

    let mut whole = boxed(0);
    pk.prepare_into(arr(&mut whole, 0)).unwrap();

    // Misaligned views are refused, before anything is written.
    let mut odd = boxed(garbage);
    let off = 1 + (order as usize % 7);
    assert!(pk.prepare_into(arr(&mut odd, off)).is_err());
    assert!(pk.prepare_p3_into(arr(&mut odd, off)).is_err());
    assert!(Mayo2Pubkey::expand_steps_into(seed, arr(&mut odd, off), 0, 1).is_err());
    assert!(Mayo2Pubkey::expand_steps_while(seed, arr(&mut odd, off), 0, || true).is_err());
    assert!(odd.0.iter().all(|&b| b == garbage), "misaligned call wrote");

    // Split 0..STEPS into the plan's chunks (the remainder is one chunk).
    let mut chunks: Vec<(usize, usize, u8)> = Vec::new();
    let mut at = 0;
    for e in plan.chunks_exact(3) {
        if at == STEPS {
            break;
        }
        let len = (u16::from_le_bytes([e[1], e[2]]) as usize) % (STEPS - at + 1);
        chunks.push((at, len, e[0]));
        at += len;
    }
    if at < STEPS {
        chunks.push((at, STEPS - at, 0));
    }
    // Steps are independent: apply the chunks in a plan-chosen order.
    match order % 3 {
        0 => {}
        1 => chunks.reverse(),
        _ => {
            let mut s = order as usize | 1;
            for i in (1..chunks.len()).rev() {
                s = s
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                chunks.swap(i, (s >> 33) % (i + 1));
            }
        }
    }

    let mut parts = boxed(garbage);
    let out = arr(&mut parts, 0);
    pk.prepare_p3_into(out).unwrap();
    for &(first, len, how) in &chunks {
        if how & 1 == 0 {
            Mayo2Pubkey::expand_steps_into(seed, out, first, len).unwrap();
        } else {
            // expand_steps_while runs to the end unless stopped: let it stop
            // after `how >> 1` runs, then finish this chunk with
            // expand_steps_into (re-expanding overlap is idempotent).
            let mut runs = how >> 1;
            let done = Mayo2Pubkey::expand_steps_while(seed, out, first, || {
                let go = runs > 0;
                runs = runs.saturating_sub(1);
                go
            })
            .unwrap();
            assert!(first + done <= STEPS);
            assert_eq!(done == 0, how >> 1 == 0 || first == STEPS);
            if first + done < first + len {
                Mayo2Pubkey::expand_steps_into(seed, out, first + done, len - done).unwrap();
            }
        }
    }
    assert!(
        whole.0[..LEN] == out[..],
        "stepped expansion differs from prepare_into"
    );

    // Out-of-range requests are Err and leave the buffer alone.
    for e in plan.chunks_exact(3).take(4) {
        let first = STEPS - 8 + (e[0] as usize % 16);
        let count = u16::from_le_bytes([e[1], e[2]]) as usize;
        let r = Mayo2Pubkey::expand_steps_into(seed, out, first, count);
        assert_eq!(r.is_ok(), first + count <= STEPS);
        let r = Mayo2Pubkey::expand_steps_while(seed, out, first, || false);
        assert_eq!(r.is_ok(), first <= STEPS);
        if let Ok(n) = r {
            assert_eq!(n, 0);
        }
    }
    assert!(Mayo2Pubkey::expand_steps_into(seed, out, usize::MAX, 1).is_err());
    assert!(Mayo2Pubkey::expand_steps_into(seed, out, 1, usize::MAX).is_err());
    assert!(whole.0[..LEN] == out[..], "an out-of-range call wrote");
});
