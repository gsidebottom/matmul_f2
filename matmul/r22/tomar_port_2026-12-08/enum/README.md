# Tomar's profile enumeration (lineenum9qe) built on an arm64 Mac (2026-12-09)

The enumeration program of rank333-f2-kernel (generators/e1g/cpp:
lineenum9qe.cc with packlp_avx.h, e1pemit.h, e1pleaf.h, gen7.h) enumerates
the coset profiles of a quotient <3,3,3>/S up to the stabilizer of S, with
LP bounds, and refutes every profile (leaf) by the completion search gen7.
It serves the class raises, the point, and the caps (line cap L_0 in the
compiled proof, plane caps E_436 and E_422 in the kernel proof).

The copy in rank333-f2 (cpp/enum) does not build as published: it includes
packlp_avx.h, which only the kernel repository carries.  Everything here
uses the kernel repository's copy and inputs.

## Build

HiGHS 1.16.1 from Homebrew (`brew install highs`, 3.7 MB bottle, no
dependencies; his build used the highspy 1.15.1 wheel).  The files in shim/:

- `immintrin.h`: the 84 AVX-512 / AVX2 / SSE intrinsics the sources use,
  as loops over the lanes with Intel's semantics (masked loads and stores
  touch only the selected lanes; ordered compares; min/max return the
  second operand on a tie); it defines the five `__AVX512*__` macros the
  source checks;
- `malloc.h`: `malloc_trim`;
- `compat.h` (force-included): the standard library, then `std::thread`
  with a 256 MB stack;
- `bits/stdc++.h`.

    K=~/projects/rank333-f2-kernel/generators/e1g/cpp
    clang++ -O3 -mcpu=native -std=c++17 -pthread -include shim/compat.h -Ishim -I$K \
      $K/lineenum9qe.cc -o lineenum9qe \
      -L/opt/homebrew/opt/highs/lib -lhighs -Wl,-rpath,/opt/homebrew/opt/highs/lib -lz

No source of his is changed.  PackLP (his own simplex) solved every node
LP in all runs here: 0 fails, 0 fallbacks to HiGHS.

## Inputs

`inputs/e1g/ip_core.tar.zst`, `ip_classes.tar.zst`, `cut.tar.zst` and
`inputs/classes/rootjobs.tsv.zst` of the kernel repository, unpacked in
the session scratchpad.  They give, per job, his node and leaf counts:
`cut/js436_1.txt`, `cut/js422_1.txt` (the light jobs of the two plane
caps), `cut/point_count_st.txt` (the light jobs of the point) and
`rootjobs.tsv` (the root jobs of the 21 classes of the kernel proof).

The options per context are those of the production emitter
(generators/e1g/tools/v8.2/py/kjlib.py, EMIT and emit): scripts/run_cap.sh,
run_class.sh, run_class_jobs.sh (search only) and run_emit.sh (with leaf
certificates).  The scripts carry the scratchpad paths of the session
that wrote them.

## Gate

Class 460 (a plane class, 579 root jobs): the leaves of every job equal
his (2,037,189 in all), in three runs (10 threads twice, 1 thread once).
Node counts differ from his in about 80 jobs by a few nodes (7,248,675,
7,248,369 and 7,248,617 against 7,248,463): the LP warm start follows the
order in which a thread takes jobs, as his docs/e1g.md says for
multithreaded runs, and two runs here differ from each other in the same
way.  The same holds for every sample: leaves equal in every job, nodes
within 0.01%.

## The LP of the rank-22 search

`prof7R3` relinked with the real HiGHS instead of the stub (same build
line as ../README.md with `-L/opt/homebrew/opt/highs/lib -lhighs` in place
of `highs_stub.cc`) lets `--lp a b` run: an exact LP bound at depths a..b,
which production switches off with `--lp 99 99`.  scripts/chain4.sh and
chain5.sh compare off, 8..21 and 8..13 on jobs of the depth-7 frontier of
case II; their logs are runs/lp_*.log and runs/wide_lp_*.log.

## Papers read on 2026-12-09

Tomar, Hexagon 2611.00372v2 (4x4 >= 35); Wu and Peng, Hexagon
2612.00461v1 (32 and 39); Yang, arXiv 2609.14393; Tsyganov et al., arXiv
2609.22054.  What they change for this track is in doc/matmul_plan.md.
scripts/repeated_factors.py is the scan of the 17,376 known 23-term
schemes for repeated factors (a repeated rank-3 factor exists, so the
quotient by a rank-3 point has rank 21).

## Records

runs/: the logs, state files and per-stratum reports of the samples.
The numbers and what they mean are in doc/matmul_plan.md.
