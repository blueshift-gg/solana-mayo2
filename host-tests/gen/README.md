# Soak corpus generator

`gen_soak.c` writes `tests/fixtures/mayo{1,2,3}_soak.bin` from the MAYO-C
reference (NIST Round 3). To regenerate:

(`-DTARGET_ARM64 -DTARGET_OS_MAC` match an Apple-silicon host; use the
defines your MAYO-C CMake build reports in `build/apps/CMakeFiles/*/flags.make`.)

```sh
git clone https://github.com/PQCMayo/MAYO-C && cd MAYO-C
cmake -S . -B build -DMAYO_BUILD_TYPE=ref -DENABLE_AESNI=OFF && cmake --build build -j
clang -O2 -DENABLE_PARAMS_DYNAMIC -DMAYO_BUILD_TYPE_REF -DTARGET_ARM64 -DTARGET_OS_MAC \
  -Iinclude -Isrc -Isrc/generic -Isrc/common \
  /path/to/solana-mayo/host-tests/gen/gen_soak.c \
  build/src/libmayo.a build/src/libmayo_common_sys.a -o gen_soak
./gen_soak /path/to/solana-mayo/host-tests/tests/fixtures/mayo1_soak.bin \
           /path/to/solana-mayo/host-tests/tests/fixtures/mayo2_soak.bin \
           /path/to/solana-mayo/host-tests/tests/fixtures/mayo3_soak.bin
```
