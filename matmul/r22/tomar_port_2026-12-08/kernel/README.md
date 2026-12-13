# ckern: his completion search, the same tree, a node 7 to 12 times cheaper (2026-12-09)

Every leaf of Tomar's enumerations is refuted by a completion search
(rank333-f2/cpp/tsolve/tsolve4.cc; gen7 with certificates in the kernel
proof): given the first factors, find nonzero b and c for every term, or
show there are none.  After ../admis and ../point the enumerations are
cheap, and what is left of the proof's cost is this search at the leaves:
2.7e10 leaves of the two plane caps and 5.2e9 of the line classes.

`ckern.rs` is the same search, with the same node counts, and a cheaper
node.  Build: `rustc --edition 2021 -O -C target-cpu=native ckern.rs -o ckern`.

## Where his time goes

tsolve4 is plain C++ (no AVX-512), so a port alone gains nothing.  A
profile on 20,000 leaves of plane class 460: 83% of the time is the
count of the candidate pairs of a term (`candidates` and
`Sys::solutions`), 8% the kernels of the 63 residual matrices, 3% ranks.
An instrumented copy (`runs/tsolve4_instrumented_class460.txt`): 3.9
terms are counted at a node, each from 4 tight and 6.7 slack-1
functionals, by trying 28 vectors b; 94% of the nodes end at a term with
no candidate.

## What is different

- **A subspace of F2^9 is a 512-bit set.**  The column space and the row
  space of a residual are two such sets; an intersection is an AND, a
  size a popcount, the condition c.x = 1 one table mask.  The candidates
  of a term come from the smaller side, b or c, and a term with an empty
  side costs nothing.
- **A dead node is found first.**  His scan takes the first term with the
  fewest candidates and stops at a term with none.  A node with such a
  term is dead whichever term shows it, so each term is first asked only
  whether it has a candidate, starting with the term that killed the last
  node of that depth.
- **Nothing is computed twice.**  Ranks, kernels and the two sets of a
  functional are computed when a term needs them and kept per level of
  the search; a functional changes only when a term through it is
  assigned, and at the root they belong to the target.

The tree is his: the same term is chosen (the first with the fewest
candidates, with his rule for the symmetric first branching and for terms
with equal first factors), and every candidate pair is tried.

## Gates

On every refuted instance the node count equals the reference, instance
by instance; the reference is tsolve4 itself, or ../leafreasons (his
search again, gated on tsolve4 before).

| family | instances | nodes | reference CPU-s | ckern CPU-s |
|---|---|---|---|---|
| plane class 460 (tsolve4) | 20,000 | 203,610 | 5.47 | 0.47 |
| full tensor, sets of the rank-22 search (tsolve4) | 3,000 | 64,060 | 4.03 | 0.58 |
| full tensor (leafreasons) | 30,000 | 623,596 | 75.98 | 6.05 |
| line class 485 (leafreasons) | 50,000 | 423,621 | 32.70 | 1.81 |
| the point (leafreasons) | 30,000 | 427,757 | 39.73 | 2.89 |
| plane cap 436, two hard jobs (leafreasons, limit 300,000 nodes) | 1,253 | 8,507,184 | 412.61 | 25.74 |

(leafreasons is itself about 1.8 times slower than tsolve4.)  In the last
family 83 leaves are satisfiable and 6 pass the node limit, in both
programs; ckern verifies every decomposition it finds.  His 13 positive
controls (data/checks/controls: Laderman's scheme and 12 quotients) are
found satisfiable and verified (`runs/positive_controls_13.out`); on
satisfiable instances the node counts differ from his by a few, because
the candidates are tried in another order.

## The plane caps, measured

`../point/ipenum` on the IP of cap 436 with his order and his frontier:
500 random light jobs give his leaves in every job, 1,958,908 in all
(`runs/cap436_light_500_jobs_*`).  The enumeration costs 1 microsecond a
node and about 3 a leaf.  ckern on those leaves: 29.7 nodes and 72.6
microseconds a leaf; 14 leaves pass 300,000 nodes.  On 517,031 leaves
taken one in 400 from the first minute of ten of the 343 heavy jobs
(`runs/cap436_heavy_sample_*`): 42.5 nodes and 112 microseconds a leaf.

At 112 microseconds the 2.25e10 leaves of cap 436 cost about 700
CPU-hours, and the two caps about 830.  The earlier estimate for his own
programs (1,200 to 1,800 CPU-hours for these leaves, doc/matmul_plan.md)
came from two easy jobs and was too low: at 42.5 nodes and 27
microseconds a node his search needs about 7,000.

So the kernel is 10 times faster and the plane caps are still too
expensive for a 500-hour proof: 1.2e12 completion nodes.  The way out is
fewer leaves or fewer nodes, not a faster node.

## Printing a found scheme (2026-12-12, records in `runs/scheme_print_2026-12-12/`)

ckern now prints each scheme that it finds and checks it twice, as
../admis and ../classes/ipenum do (../classes/README.md, section
"Printing a found scheme").  Before this change, ckern only counted a
satisfiable instance and checked it with its own test (`verify`).  The
route gives ckern the solutions over the node limit of ipenum, so ckern
was the last program of the route without the print.

**The line.**  For each scheme found, ckern writes one line on stderr.
With `--schemes-out F`, it also appends the line to F.  Only the first
100 schemes are printed.

    SCHEME n line L terms R E e1,e2,.. kernel-check ok IsDecomp-mod-E-check ok: a:b:c ...
    SCHEME n line L terms R target FILE kernel-check ok target-check ok: a:b:c ...

- L is the number of the instance's line in the instance file, from 1.
- Each factor is a 3 x 3 matrix as 9 characters, and character 3r+s is
  entry (r, s).  The first factors a are the values of line L, in their
  order.  With `--E`, they are 9-bit matrices, not reduced modulo E.
  With `--target`, they are in the coordinates of the target.
- kernel-check is `verify`, the kernel's own test in its coordinates.
- The first form is for `--E`, and for the default target <3,3,3>,
  where E = {0}.  Its second test is `is_decomp_mod`, the function of
  ipenum: the definition `IsDecomp` of Tomar's Lean files, modulo E.
- The second form is for `--target`.  Its second test is
  `is_decomp_target`: the sum of the terms must equal the tensor of the
  target file.  The test builds this tensor again from the lines of the
  file.
- If the search found a scheme, a last line on stderr gives three
  counts: schemes found, schemes printed, and printed schemes that
  failed the second test.

**The gate.**  Before the search, ckern tests its two checks on
Laderman's scheme reduced mod 2 (the lists LA, LB and LC of Tomar's
lean/R22B/Corollaries.lean).  The 5 cases of ipenum test
`is_decomp_mod`.  2 more cases test `is_decomp_target`: it must accept
the scheme against the 27 lines of <3,3,3> and refuse the copy with one
bit changed.  If a case fails, ckern stops.

**The tests** (`run_tests.sh`, `run_tests.out`).  Each test ran the new
binary and the binary built from `ckern.rs` before the print
(`ckern_old_bin`).  In all 22 tests, the node files of the two (verdict
and nodes for each instance) are equal.  The first 14 tests use
Tomar's 13 positive controls (data/checks/controls of his first
repository): Laderman's scheme and 12 quotients, each with a target
file.  `make_laderman_instances.py` writes the instances of the other
tests from the list LA.

| test | instances | options | result | nodes |
|---|---|---|---|---|
| lader | his `lader.a` | (target <3,3,3>) | 1 scheme | 32 |
| lader_e0 | his `lader.a` | `--E 0` | 1 scheme | 32 |
| pos0 to pos11 | his `posK.a` | `--target posK.t` | 1 scheme each | 35, 923, 203, 43, 43, 54, 26, 312, 36, 59, 24, 87 |
| la_r23 | LA | (target <3,3,3>) | 1 scheme | 25 |
| la_drop22 | the 23 sets of 22 terms of LA | (target <3,3,3>) | 23 refuted, no scheme | 4 |
| la_e1_r22 | LA without 1 | `--E 1` | 1 scheme | 32 |
| la_e1_r22_reps | the same, each odd value v as v xor 1 | `--E 1` | 1 scheme | 32 |
| la_e12_r21 | LA without 1 and 2 | `--E 1,2` | 1 scheme | 4,516,450 |
| la_e124_r20 | LA without 1, 2 and 4 | `--E 1,2,4` | 1 scheme | 39 |

The node counts of the controls are those of
`runs/positive_controls_13.out`.  The counts of the tests with LA are
those of ipenum's tests.  In `la_e1_r22_reps`, the values 8, 24, 64 and
192 each come twice, because v xor 1 is another value of the line.  The
quotient by <1> is the same, so the search is the same.

Every scheme passed both tests.  `check_scheme_lines.py` checked each
scheme a third time from its text.  It also found the first factors
equal to the instance line.

**The regate** (`regate.sh`, `regate.out`, `regate_c.out`).  The new
binary and `ckern_old_bin` ran on three sets of instances with known
results.

- A: the four families of ckern's gate of 2026-12-09
  (`runs/gate_four_families.out`), on 10 threads.  Both binaries wrote
  the node files of that gate again.  Against leafreasons, no verdict
  and no node count of a refuted instance differs.
- In A, the leaves of the plane cap of class 436 have 83 schemes.  The
  new binary printed all 83, and all passed both tests and
  `check_scheme_lines.py`.
- B: the three families of ../leancal/gate.sh, on 1 thread.  Both
  binaries wrote the node files that leancal keeps in
  ../leancal/runs/gate.  For all of class 460, the regate compares
  their sha256.
- C: the 22 files of solutions over the node limit of the route, with
  the options of run_classes.sh and run_small_classes.sh, on 1 thread.
  These are 56 solutions of plane classes and 211 of small classes.
- In C, the lines "instances" and "nodes" of both binaries equal those
  of the full runs: 267 refuted, 662,262,647 nodes, no scheme.
- The first run (`regate.out`) had a time limit of 90 minutes.  It ran
  on the efficiency cores, 4 runs at once, and stopped in C after 10
  files.  A second run with `PARTS=C` (`regate_c.out`) did the other 12
  files on the performance cores, 10 runs at once.

**The cost** (the logs of the regate, and `cost_extra.sh` with
`cost_extra.out`), from the instructions and cycles that
`/usr/bin/time -l` gives.  The search did not change.  The new code
runs at the start, when ckern reads an instance, and after a find.

- At its start, the new binary retires about 8 million more
  instructions: 40.6 to 41.0 million against 32.7 to 33.2 million on an
  empty file.  This is the gate of the two checks, about 2 million
  cycles.
- On class460_20k of B (20,000 instances, 10 nodes each on average),
  the new binary retires 0.2% to 0.3% more instructions in 3 rounds.
  Its cycles and its user time are in the range of the old binary.
- On the 22 route files, the new binary retires 1.000003 to 1.00033
  times the instructions of the old binary.  It uses 0.996 to 1.005
  times the cycles.  The two binaries ran side by side on each file.
- On 10 threads (A), the instructions of the two binaries differ by at
  most 0.3% either way.

## One instance at a time (2026-12-12, records in `runs/share_threads_2026-12-12/`)

Until 2026-12-12, a free thread of ckern took the next 64 instances of
its file.  So a file of at most 64 instances ran on one thread.  The
route has 22 files of solutions over the node limit (`*.hard.uniq` in
`../classes/runs/full` and `../classes/runs/small`), with 1 to 92
instances.  In the full runs, 21 of them ran on one thread.  The file
of class e303 has 92 instances and ran on two.

Now a free thread takes the next instance (`par_map`).  The cost of an
instance varies widely: in c485, one instance of 19 has 35% of the
nodes.  So with 64 at a time, one thread can get most of the work of a
file.  The atomic add that hands out an instance costs far less than
the cheapest instance.

**The tests and the regate** (`run.sh`, output in `run.out`) all pass.
The binary before the change is that of commit 2cb9670.

- T: the 22 tests of the scheme print
  (`../scheme_print_2026-12-12/run_tests.sh`), on 14 threads.  The node
  files and the SCHEME lines are as before, and `check_scheme_lines.py`
  accepts every scheme.
- A: the four families of the gate on 10 threads, both binaries, in 3
  rounds.  Every node file equals that of the gate of 2026-12-09.  Each
  run prints the 83 schemes of cap436_hard.
- B: the three families of leancal's gate on one thread.  The node
  files equal those that leancal keeps.
- C: the 22 route files on 14 threads, one after another, as in the
  route.  The lines "instances" and "nodes" equal those of the full
  runs, and the node files equal those of one thread.

`load.log` samples the load every 30 s.  No other compute job ran,
except two one-thread runs of leancal from 14:42.  They ran beside the
last run (`C2_e321.new`), whose times match those of `C_e321`.

**Wall time.**  On the 22 files, the kernel now takes 415 s, against
1,787 s in the full runs.

- The 7 files of plane classes take 233 s, against 689 s.  They ran one
  after another inside the 16 h 07 min of the full run of the plane
  classes (`../classes/README.md`).  A new run of the route would thus
  take 7.6 minutes less.
- The 15 files of small classes take 182 s, against 1,098 s.  In the
  full runs they had 4 threads, beside the runs of the plane classes.
- c485 now takes 183 s.  Its largest instance alone takes about 177 s
  on one thread (35% of 506 s).
- A file of one instance gains nothing.

| file | instances | largest instance, share of the nodes | threads in the full run | full run, wall s | full run, user s | now (14 threads), wall s | now, user s |
|---|---|---|---|---|---|---|---|
| c485 | 19 | 35% | 14 | 506 | 506 | 183 | 554 |
| e284 | 19 | 8% | 4 | 325 | 300 | 36 | 303 |
| e303 | 92 | 6% | 4 | 268 | 371 | 29 | 363 |
| e321 | 37 | 9% | 4 | 152 | 148 | 21 | 180 |
| c420 | 30 | 14% | 14 | 146 | 146 | 23 | 164 |
| e205 | 3 | 86% | 4 | 64 | 55 | 38 | 43 |
| e236 | 9 | 18% | 4 | 56 | 51 | 9 | 46 |
| e203 | 9 | 17% | 4 | 51 | 39 | 6 | 34 |
| e204 | 9 | 19% | 4 | 46 | 40 | 7 | 36 |
| e207 | 9 | 20% | 4 | 42 | 38 | 7 | 34 |
| e213 | 8 | 23% | 4 | 36 | 33 | 6 | 29 |
| e212 | 4 | 40% | 4 | 18 | 17 | 5 | 14 |
| c470 | 2 | 53% | 14 | 13 | 13 | 6 | 13 |
| e218 | 4 | 37% | 4 | 12 | 11 | 4 | 9 |
| e159 | 1 | 100% | 4 | 9 | 7 | 5 | 5 |
| e394 | 3 | 36% | 4 | 9 | 8 | 3 | 7 |
| c487 | 1 | 100% | 14 | 8 | 8 | 8 | 8 |
| e237 | 3 | 60% | 4 | 8 | 8 | 4 | 6 |
| c490 | 2 | 53% | 14 | 8 | 8 | 5 | 8 |
| c465 | 1 | 100% | 14 | 4 | 4 | 4 | 4 |
| c455 | 1 | 100% | 14 | 4 | 4 | 4 | 4 |
| e245 | 1 | 100% | 4 | 3 | 2 | 2 | 2 |
| all 22 | 267 | | | 1,787 | 1,816 | 415 | 1,865 |

The share of the largest instance is by nodes, from the node files of
`../scheme_print_2026-12-12`.  The times of the full runs are in their
logs (`*.hard.log`).

**The cost**, from the user time and the instructions and cycles that
`/usr/bin/time -l` gives:

- On one thread, nothing changes.  On class460_20k (B, 3 rounds each),
  the new binary retires 7.292 to 7.295 billion instructions, against
  7.293 to 7.296 billion.  Both take 0.48 s.
- Where both binaries spread a file over 10 threads (A), their user
  times differ by at most 3% either way.  Their instructions differ by
  less than 0.5%.  The wall times are lower: 2.6 s against 3.5 s on
  cap436_hard, 0.45 to 0.47 s against 0.70 to 0.91 s on class485_line.
- A file that ran on one thread now uses more CPU time.  On the same
  day, both binaries ran c420 and e321 on 14 threads (`C2_*`).  The
  instructions are equal within 0.05%.
- On c420 the new binary uses 5% to 7% more cycles and 17% to 19% more
  user time.  On e321 it uses 15% to 16% more cycles and 31% more user
  time.
- Two likely causes, not measured one by one: one thread alone runs on
  a performance core at its highest clock.  Fourteen threads also use
  the 4 efficiency cores, and all cores busy run at a lower clock.
- Over the 22 files, user and system time is 1,869 s, against 1,818 s
  in the full runs.  At the ratios of c420 and e321, the extra cost is
  at most about 0.16 CPU-hours.

## Not included

Certificates: his gen7 writes a certificate for every leaf, which Lean
checks.  ckern writes none.
