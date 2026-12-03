// Soak-corpus generator for solana-mayo's differential tests.
//
// Builds against MAYO-C (NIST Round 3, ENABLE_PARAMS_DYNAMIC) and writes,
// per parameter set, KEYS fresh key pairs each with MSGS signatures over
// random messages of random length (0..=255 bytes):
//
//   file   = KEYS × key_block
//   key    = cpk[CPK] ‖ MSGS × record
//   record = mlen:u8 ‖ msg[mlen] ‖ sig[SIG]
//
// Every signature is checked with the reference mayo_verify before it is
// written. See host-tests/gen/README.md for the build line.
#include <mayo.h>
#include <randombytes.h>
#include <stdio.h>
#include <stdlib.h>

#define KEYS 4
#define MSGS 32

static int gen(const mayo_params_t *p, const char *path) {
    FILE *f = fopen(path, "wb");
    if (!f) return 1;
    unsigned char pk[8192], sk[64], msg[256], sig[2048];
    for (int k = 0; k < KEYS; k++) {
        if (mayo_keypair(p, pk, sk) != MAYO_OK) return 2;
        fwrite(pk, 1, PARAM_cpk_bytes(p), f);
        for (int i = 0; i < MSGS; i++) {
            unsigned char mlen;
            randombytes(&mlen, 1);
            randombytes(msg, mlen);
            size_t siglen = 0;
            if (mayo_sign_signature(p, sig, &siglen, msg, mlen, sk) != MAYO_OK) return 3;
            if (siglen != (size_t)PARAM_sig_bytes(p)) return 4;
            if (mayo_verify(p, msg, mlen, sig, pk) != MAYO_OK) return 5;
            fwrite(&mlen, 1, 1, f);
            fwrite(msg, 1, mlen, f);
            fwrite(sig, 1, siglen, f);
        }
    }
    fclose(f);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "usage: %s <mayo1.out> <mayo2.out> <mayo3.out>\n", argv[0]);
        return 1;
    }
    int r = gen(&MAYO_1, argv[1]);
    if (r) return r;
    r = gen(&MAYO_2, argv[2]);
    if (r) return r;
    return gen(&MAYO_3, argv[3]);
}
