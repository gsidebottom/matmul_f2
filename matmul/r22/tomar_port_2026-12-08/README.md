# Tomar's rank-22 search (tejasvi/rank333-f2) built on an arm64 Mac (2026-12-08)

Clones: ~/projects/rank333-f2 (search, tables, native Lean proof) and
~/projects/rank333-f2-kernel (kernel-only proof), both shallow, of 2026-12-08.

His C++ is written for x86 with AVX-512, GNU libstdc++ and HiGHS.  The files
in shim/ let Apple clang build `prof7R3` (the search at r = 22) and
`tsolve4` (the completion search) without changing his sources:

- `bits/stdc++.h`: the standard headers under the GNU name;
- `immintrin.h`, `x86intrin.h`: the 22 AVX-512, BMI2 and SSE4.2 intrinsics
  his search uses, as plain loops over 8 x u64 or 64 x i8, and `__rdtsc`
  as the monotonic clock;
- `compat.h` (force-included): `MADV_HUGEPAGE`, `fdatasync`, and
  `std::thread` with a 256 MB stack (macOS gives a thread 512 KB; his
  workers keep a large frame and crashed with SIGBUS);
- `highs_stub.cc`: the HiGHS C API.  His production flags give
  `--lp 99 99`, so no node LP is solved; only the start-up calibration
  calls it.  A real LP request aborts.  The Farkas certificate generator
  (`--pcert`) would need the real library.

Build, from rank333-f2/cpp:

    clang++ -O3 -mcpu=native -std=c++17 -pthread -include $SHIM/compat.h -I$SHIM \
      -Iinclude -Isearch -Isearch/xp2 search/prof7R3.cc search/xp2/xpeel.cc \
      search/xp2/xpeel2.cc $SHIM/highs_stub.cc -o prof7R3
    clang++ -O3 -mcpu=native -std=c++17 -I$SHIM tsolve/tsolve4.cc -o tsolve4

Tables: `zstd -d` the files of rank333-f2/data/tables.  flagsI.txt and
flagsII.txt are his FLAGS_I and FLAGS lines (data/RECIPE.txt) without the
packed-certificate options, with this machine's scratch paths.

Run records and the estimate they give are in doc/matmul_plan.md.
