#![cfg_attr(any(target_arch = "bpf", target_os = "solana"), no_std)]

//! Test-only SBF program for the sBPF-kernel differential.
//!
//! One account (any owner, read-only) whose data is exactly a prepared
//! MAYO-2 key (`MAYO2_PREPARED_PUBKEY_LEN` bytes, 8-aligned in the input
//! region). Instruction data is `signature ‖ message`. The program sets
//! return data `accept:u8 ‖ y:[u64; 4] LE ‖ t:[u64; 4] LE`, where `(y, t)`
//! is `Mayo2Signature::__public_map` and `accept` is `verify_with_prepared`
//! (both computed on chain, so through `asm/`).

/// Length of the return data.
pub const RETURN_LEN: usize = 1 + 32 + 32;

#[cfg(any(target_arch = "bpf", target_os = "solana"))]
mod entry {
    use solana_mayo2::Mayo2Signature;
    use solana_mayo2::{MAYO2_PREPARED_PUBKEY_LEN, MAYO2_SIGNATURE_LEN, Mayo2PreparedPubkey};

    #[panic_handler]
    fn panic(_info: &core::panic::PanicInfo) -> ! {
        loop {}
    }

    const MAX_PERMITTED_DATA_INCREASE: usize = 10 * 1024;

    /// # Safety
    ///
    /// `input` is the runtime-serialised, 8-aligned parameter region.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
        unsafe {
            if *(input as *const u64) != 1 || *input.add(8) != 0xff {
                return 1;
            }
            let rec = input.add(8);
            let data_len = *(rec.add(80) as *const u64) as usize;
            let data = core::slice::from_raw_parts(rec.add(88), data_len);
            let mut off = 8 + 88 + data_len + MAX_PERMITTED_DATA_INCREASE + 8;
            off = (off + 7) & !7;
            let ix_len = *(input.add(off) as *const u64) as usize;
            let ix = core::slice::from_raw_parts(input.add(off + 8), ix_len);
            if data.len() != MAYO2_PREPARED_PUBKEY_LEN {
                return 2;
            }
            let Ok(prepared) = Mayo2PreparedPubkey::try_from_slice(data) else {
                return 3;
            };
            let Some((sig, msg)) = ix.split_first_chunk::<MAYO2_SIGNATURE_LEN>() else {
                return 4;
            };
            let sig = Mayo2Signature::from_ref(sig);
            let accept = sig.verify_with_prepared(msg, prepared);
            let (y, t) = sig.__public_map(msg, prepared);
            let mut out = [0u8; super::RETURN_LEN];
            out[0] = accept as u8;
            for i in 0..4 {
                out[1 + 8 * i..9 + 8 * i].copy_from_slice(&y[i].to_le_bytes());
                out[33 + 8 * i..41 + 8 * i].copy_from_slice(&t[i].to_le_bytes());
            }
            solana_define_syscall::definitions::sol_set_return_data(out.as_ptr(), out.len() as u64);
            0
        }
    }
}
