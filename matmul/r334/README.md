# <3,3,4> over F2: the pilot toward rank >= 28 (started 2026-12-20)

Greg (2026-12-20): "Yes, start the <3,3,4> pilot. Make it as fast and efficient as possible using NEON, SME, and GPU
where applicable. Don't worry about verification to start."

## What 28 needs

Tomar proved R(<3,3,4>) >= 27 over F2 [1]. His split flattening shows that the ranks of the first factors of a
decomposition sum to at least 36, so a decomposition with at most 27 terms has a first factor of rank 2 or 3. Then
28 follows if both "point" quotients, by span(v2) (class 707) and by span(v3) (class 708), have rank at least 27: his
two point searches with L = 26 instead of 25, every cap one larger (his Section 8).

A point search enumerates the profiles of length L: multisets of the 255 nonzero cosets of the point, canonical under
the stabilizer of the point (96 or 168 elements), with at most cap(S) = L - lb(S) elements in every one of the 417,198
strict superspaces S. Tomar's search prunes with a linear program at every node. A profile that meets every cap is a
leaf; its completion (a decomposition of T mod E with that profile) is refuted by an exact search.

## The verdict of the pilot (2026-12-20, 15:15)

R(<3,3,4>) >= 28 by Tomar's route is out of reach in seven days on this machine. The point searches at L = 26 need
the bounds of 40 plane classes raised by one first, and the 40 plane raises produce tens of millions of leaves each,
a fifth of which need a completion search of about 0.1 s with his solver (details below). What could change this: a
completion test that refutes partial profiles inside the search, a completion search about 100 times as fast as his,
or another argument.

## Files

- `ip334.rs`, `leafq.py`, `leafroot.rs`: the programs (build lines in their headers).
- `run_plane.sh C L ENUM THREADS`: one class raise with his programs (IP, search, leaf questions, `tsolve334`).
  `sample_planes.sh SECS THREADS`: the sample of the 40 plane raises. Both find his programs and inputs in
  `$B334` (default `~/projects/rank444-f2-search`, with `src/` unpacked and `bin/` built).
- `ipenum_wide12.patch`: the change to `../r22/tomar_port_2026-12-08/classes/ipenum.rs` for 768 copies.
- `csolve.rs`: the completion search; `exp/gen_sat.py`: leaves with a completion, for the soundness test of csolve.
- `run_plane2.sh`, `run_plane3.sh`, `exp/keep_done_leaves.cc`, `lp/`: the faster plane search and its scripts (see
  "A faster plane search" below).
- `runs/est`: the estimates; `runs/ipenum`: the runs of ipenum (with the one leaf of point 707); `runs/raise`,
  `runs/planes`: the logs and job states of the plane searches; `runs/sample/summary.tsv`: the 40-plane sample;
  `runs/gate/leafroot_vs_tsolve334.txt`: the check of the leaf filter.
- `exp/flipub.rs`, `exp/check_ub.py`, `exp/ub_classes.py`, `exp/prefix_root.rs`, `lp/bench/kill_test.sh`: the tools of
  2026-12-21 (upper bounds, their check, the experiment with the root step, hard stops; see "Plane 658 in full").
  `runs/ub`: the upper bounds of the 40 planes with their decompositions, and of all classes;
  `runs/est/whatif_planes.txt`: the point searches with sets of planes raised.
- `ccore.rs`, `leafcheck.rs`, `lcgpu.rs`, `run_plane4.sh`, `test_plane4.sh`: the leaf checks during the search, with
  the dead-node test on the GPU (see "The leaf checks during the search, with the GPU" below); `csolve.rs` is now a
  main program over `ccore.rs`.
- `lp/mk_m4f.py`, `lp/bench/m4f_tests.sh`, `lp/bench/m4f_sub.txt`: the search for IPs with a label cap of 4
  (`lineenum9m4f`, derived at build time); `exp/order`, `runs/order`: the experiment with the order of the labels;
  `exp/dead_subtrees.patch`, `exp/resstat.rs`, `runs/est/plane_sizes.txt`: see "After the first full check" below.
- `iptr.py`: the transposition added to the group of an IP; `exp/tr_test.py`, `exp/tr_planes23.sh`, `exp/trcheck.py`:
  its tests; `runs/gate/transposition_tests.txt`, `leafcheck_full_c658.txt`, `point707_L25.txt`, `sepscan_tests.txt`:
  the records of 2026-12-22 (see "Plane 658 is raised, and the transposition halves the rest"); `exp/est_strat.py`:
  the size of a search by sampled sub-jobs (`runs/est/est_strat_c658.txt` is its test);
  `runs/est/whatif_points_2026-12-22.txt`, `runs/est/low_planes_2026-12-22.txt`: the what-if runs of the point search
  and the survey of the planes with low bounds; `raise_queue.sh`: class raises one after another.
- `exp/raise_record.sh`, `runs/gate/plane_raises_q1.txt`: the record of the finished raises of a queue;
  `runs/gate/late_checker_tests.txt`: the correction of `run_plane4.sh` of 2026-12-22 and its tests;
  `runs/ub/ub_c621_r22.txt`: a decomposition of T mod S with 22 terms for class 621 (see "The plane raises in a
  queue" below).
- Not in the repository (they can be made again): the IP files (30 MB each for the points), the leaves (9.2 million
  of class 658 alone in the pilot, more than 1.8 billion in its full raise) and the binaries.

## Inputs

Tomar's search archive, `B334-search.zip` of the v1.1 release of github.com/tejasvi/rank444-f2 (code Apache-2.0,
data CC-BY-4.0; sha256 2c637ae4..., equal to the release's SHA256SUMS), downloaded on Greg's word to
`~/projects/rank444-f2-search` (outside this repository) and unpacked in `src/`. Its programs build on the M4 Pro with
Apple clang and Homebrew's HiGHS 1.16.1 (32-bit HighsInt, as the program declares), with the `bits/stdc++.h` stand-in
of `../r22/tomar_port_2026-12-08/shim`, into `~/projects/rank444-f2-search/bin`.

## ip334: the point IPs

`ip334.rs` writes the IP file of a point search, in the format of his `mkip334.py` and `mkcand.py raise`, from the
seeded table `seeded334.tsv` alone (his pipeline needs numba and Wang's certificate files). Gates: 417,199 subspaces
contain the point, each in one class; the rows of every class and the bound of every class equal the columns
`rows707`, `lb707`, `rows708` and `lb708` of his class table `table_v2.tsv` (0 differ, at L = 25). The stabilizers
have 96 and 168 elements, as in his paper. 1.2 s per IP.

Build: `rustc --edition 2021 -O -C target-cpu=native ip334.rs -o ip334`. Usage:
`ip334 SEEDED_TSV TABLE_V2_TSV POINT_CLASS L OUT [--assume DIMS] [--assume-classes C1,C2,..]`; `--assume` writes a
what-if IP in which the bounds of all classes of the listed dimensions are one higher (not proved, for sizing only),
and `--assume-classes` does the same for the listed classes (`run_plane4.sh` with `ASSUME`).

## Sizing (runs/est)

His search has an estimator (`--estimate K`: K random dives, Knuth's estimate of the size of the tree). With his
options (`--lp 1 L-1 --sepmode 1 --inherit 0 --lpadd 50`), 14 threads:

| Point | L | Dives | Estimated nodes | His run |
|---|---|---|---|---|
| 707 | 25 | 200 | 5.5e5 +- 5.4e5 | 1,529,941 nodes, 1 leaf |
| 707 | 26 | 300 | 8.7e10 +- 8.2e10 | |
| 708 | 26 | 300 | 9.9e11 +- 9.6e11 | |

The estimator is not reliable here: at L = 25, with 2,000 dives, it gives 3.6e4 nodes for 707 (his run: 1,529,941)
and 3.3e4 for 708 (his run: 12,833,599). Most dives end within 3 levels, where the LP prunes, and the mass of the tree
lies in rare deep subtrees. Its counts at small depths are better, since many dives pass them:

| Search | Nodes at depth 3 | depth 4 | depth 5 |
|---|---|---|---|
| 707, L = 25 | 990 | 3,800 | 8,400 |
| 707, L = 26 | 16,000 | 710,000 | 1.7e7 |
| 708, L = 25 | 960 | 6,400 | 26,000 |
| 708, L = 26 | 10,000 | 480,000 | 1.5e7 |

At L = 26 every cap is one larger: each coset may occur 2 or 3 times instead of 1 or 2, and the caps of the larger
superspaces grow too. The tree is about 1,000 times wider at depth 5 and still grows about 25 to 40 times a level at
depth 8, where the estimates end. His search spends about 0.23 CPU-seconds per node near the root (it solves the LP
again from the start in each of about 16 rounds of row generation). At L = 26 the point searches are out of reach of
his search, and of a search 100 times faster.

**What-if: raised classes** (`ip334 --assume`, 1,000 dives, L = 26). If the bounds of all classes of some dimensions
were one higher (not proved):

| Raised dimensions | 707: nodes at depth 3, 4, 5 | 708: nodes at depth 3, 4, 5 |
|---|---|---|
| none (300 dives) | 16,000; 710,000; 1.7e7 | 10,000; 480,000; 1.5e7 |
| 2 (lines) | 16,000; 650,000; 1.8e7 | 10,000; 450,000; 1.1e7 |
| 2 and 3 (lines and planes) | 1,100; 5,500; 20,000 | 1,100; 11,000; 7,200 |
| 2, 3 and 4 | 1,100; 5,600; 15,000 | 1,100; 11,000; 87,000 |
| 3 (planes) | 1,700; 7,900; 42,000 | 1,600; 18,000; 170,000 |

Raising the lines alone does not help. With the planes one higher, the point searches at L = 26 come within 2 to 6
times his point searches at L = 25 near the root, and with the lines and the planes one higher they look like them. So the route to 28 is a ladder, as for <3,3,3>: first raise the
bounds of the line and plane classes that the point IPs use by one, each by a search of his kind one rank higher,
then the two point searches at L = 26. A class whose quotient has rank exactly its present bound cannot be raised:
its search finds a decomposition instead.

## The first raises (runs/planes)

The IP of a class search comes from his `mkipS9` (with `--raise` for his raised lines and planes, and
`--maxgroup 2048`), the search from his `lineenum9vr` with the options of his table searches (`--lp 1 L-1 --sepmode 1
--inherit 0 --lpadd 50 --sibk 4`), on 14 threads with jobs at depth 3.

- Class 640 (a plane, bound 22) at L = 22: no profile meets the caps, so its bound rises to 23 at once.
- Class 658 (a plane, bound 24) at L = 24: stopped after 303 s, with 6.9% of its 8,768 jobs done: 3.1e7 nodes,
  1,589,176 leaves, about 1.0e5 nodes a second; the estimate for the whole search is 4.5e8 nodes, about 23 million
  leaves and 1.2 hours on the machine.
- The leaves: `leafq.py` writes his leaf questions (the same files as his `mkcompS9`, checked on 2,000 leaves). His
  `tsolve334` refutes the first 2,000 leaves of class 658 in 2.5 s, 1,941 of them at the root. But a sample spread
  over the 9.2 million leaves that the stopped run wrote (every 90th, 100,000 leaves) is harder: 77,501 are refuted
  at the root, 22,494 need a search, and 5 pass the time limit of 60 s; 2,843 CPU-seconds in all, 28 ms a leaf.
  With a limit of 1,800 s the 5 are refuted too (UNSAT), in 74, 100, 108, 124 and 1,180 s (4,569,515 nodes for the
  last). With them the sample costs about 4,100 CPU-seconds, 41 ms a leaf.
- The full raise of class 658 with his programs (`run_plane.sh`) was stopped after 18 minutes on 12 threads: 630 of
  8,768 jobs done, 9.2 million leaves written, an estimate of 8.9e8 nodes (about 3 to 4 hours). The leaves are
  concentrated in a few large jobs; a guess for the whole search is 20 to 100 million, which at 28 ms a leaf is 150
  to 800 CPU-hours of his `tsolve334` for this one class.
- With the bounds of its 5-dimensional superspaces one higher (what-if), the search of class 658 shrinks only 2 to
  4 times (6,939 jobs instead of 8,768; about three times as fast in its first 3 minutes).

## A sample of the 40 plane raises (sample_planes.sh, runs/sample/summary.tsv)

The 40 planes of the point IPs with bound 23 or 24, each raised by one: his IP (`mkipS9`, his raised lines and planes
one higher), his search for 60 s on 12 threads (`lineenum9vr`, or `m4`/`m8` when a label cap exceeds 3), then
`leafroot` on the leaves it wrote. (The 60 s ended before the first progress line, so the fraction of jobs done is not
known.)

- In their first minute the 40 searches wrote 11,197,475 leaves: 39,381 to 730,682 a plane (median 250,291).
- `leafroot` passed on 2,206,728 of them (20%; 1% to 74% a plane, median 43,308): these need a completion search.
- At 41 ms a leaf (his `tsolve334` on the sample of class 658, its hard leaves included), every minute of search on
  12 threads makes about 3 CPU-hours of leaf work per plane, 128 for the 40. Class 658's search alone was estimated
  at 3 to 4 hours.

So the 40 raises would cost thousands to tens of thousands of CPU-hours of completion searches, besides their own
searches: far beyond the 2,200 CPU-hours that this machine gives in seven days, also with a completion search ten
times as fast as his.

## The leaf filter (leafroot.rs)

`leafroot` makes the root step of his `tsolve334` for many leaves on threads: the hyperplane test, then, term by
term, whether a candidate pair (b, c) exists under the rules of his Lemma 6.1 (with the GL4 restriction on the first
branching, as his program has it). A leaf that it does not refute goes on to `tsolve334`. It stops at the first
candidate of a term, tries the terms with the most tight functionals first and enumerates the solutions of the
b-system by Gray code: 10 microseconds a leaf on one thread, against 1.24 ms for `tsolve334` on the easy leaves.

Gates: with `LEAFROOT_CHECK=1` it also runs an exact replica of his root step (the same counts, in his order) on
every leaf and stops if the verdicts differ (none on 2,000 leaves). On the 100,000 leaves above, its verdicts equal
those of `tsolve334` leaf for leaf: 77,501 refuted at the root by both, 22,499 passed on (`tsolve334` needed more
than one node for each of them).

Build: `rustc --edition 2021 -O -C target-cpu=native leafroot.rs -o leafroot`; usage:
`leafroot TARGET INSTANCES THREADS OUT_SURVIVORS`.

## ipenum on the point IPs (runs/ipenum)

`ipenum` (our search of the <3,3,3> class IPs, `../r22/tomar_port_2026-12-08/classes/ipenum.rs`) reads the same IP
format. It has no LP: per level it keeps the elements that can still be taken, the rows that can still bind and the
group elements that can still matter. Built with `--cfg wide`, it takes 512 copies of labels (the point IPs at L = 25
have 258); for the point IPs at L = 26 (513 copies) apply `ipenum_wide12.patch` and build with `--cfg wide12` (768).

- Point 707 at L = 25, 2 threads, stopped at its time limit of 840 s: 1,482 of 9,662 jobs at depth 4 (15%), 30,756,965
  nodes, about 54 microseconds a node. It found one solution, `2,2,3,3,4,6,18,36,54,64,67,128,146,260,288,320,325,
  354,359,390,432,448,455,498,501`: exactly the leaf of Tomar's Table 3 (his single leaf of the span(v2) search).
  The whole search would take about 3 CPU-hours, against about 90 vCPU-hours for his (31 minutes on 176 threads).
- Point 708 at L = 25, the same run: in 840 s it took 2 jobs and finished neither (3.5 million nodes). Without the LP
  this tree is far larger.
- Class 658 at L = 24, the 40 jobs of his run above: the same leaves job for job (2 and 2, 6 and 6, none elsewhere),
  but up to 31 million nodes where his LP prunes the job at its root. On the class searches the LP is essential.

## The completion search in Rust (csolve.rs, 2026-12-20)

Greg (17:20): "Yes start here with step 1, the profile of his solver on the hard leaves and then the faithful Rust
port". The leaves that the root step does not refute ("hard leaves") take almost all the leaf time: in the sample of
100,000 leaves of class 658, the 22,499 hard leaves took 4,096 of about 4,100 CPU-seconds of his `tsolve334`.

**The profile** (`sample`, 30 s, 1,125 hard leaves): 51% in his `candidates`, 41% in `Sys::solutions` (the lists of
all b of a term, at every node and for every term, to find the term with the fewest candidate pairs), 4% in
`computeInfo`.

**csolve** is his search with the same tree: at every node the same branching term (the least count of candidate
pairs, ties to the lowest term; at the root the terms whose coset occurs once, with his GL4 restriction), the same
candidate rules and the same order of equal first factors. On a leaf without a completion the number of nodes does
not depend on the order of the candidates, so equal node counts are a strict test. What changed:
- the count of a term runs over the b of its system by a Gray code without lists; along it the combination of each
  tight functional and the left-kernel products of each slack-1 functional change by one XOR; the count stops when
  it exceeds the best count so far; the likely-small terms are counted first (the choice stays his);
- the information of a functional (rank, bases, kernels) is computed again only for the functionals of the term
  that the parent assigned (saved and restored), and its bases only when its slack is 0 or 1;
- his rank check after each assignment is skipped: by his Lemma 6.1 it cannot fail on a pair that passes the
  candidate rules, and it never failed on any node of the 1,125 leaves (`CSOLVE_CHECK=1` runs it);
- the residual update is one 16-lane XOR for each functional.

**Gates and speed:**
- On the 1,125 hard leaves of the profile: every verdict and node count equal his; 7.7 s against 97.8 s (12.8x).
- On all 22,499 hard leaves of the sample, the 5 that took 74 to 1,180 s included (30,005,948 nodes): every verdict
  (UNSAT) and node count equal his; 265 CPU-seconds against 4,096 (15.4x), 33 s on 12 threads. The slowest leaf
  takes 30 s against 1,180 s.
- With `leafroot` first, the 100,000 leaves cost about 266 CPU-seconds instead of about 4,100: 2.7 ms a leaf
  instead of 41. For class 658, with 20 to 100 million leaves, that is 15 to 75 CPU-hours of leaf work instead of
  230 to 1,150.

Build: `rustc --edition 2021 -O -C target-cpu=native csolve.rs -o csolve`; usage:
`csolve TARGET INSTANCES [--threads T] [--timelimit S] [--maxnodes N]`, output lines as `tsolve334` writes them.

## Step 2: the symmetry of the pairs (csolve.rs --pairsym, 2026-12-20)

Greg (18:19): "... and then start step 2 here". The trees of the hard leaves are shallow and wide: on the 1,125
leaves of the profile every node has depth 0, 1 or 2 (1,125 roots, 469,731 nodes at depth 1, 694,764 at depth 2).
Most of the candidate pairs (b, c) at the root keep a large stabilizer in GL4 (the symmetry (b, c) -> (b S, S^-1 c)
fixes T mod S for every S in GL4): 4 to 31 elements for most. His search uses this symmetry only for b at the root.

**The rule** (`CSOLVE_PAIRSYM=1`): the candidates of the branching term are kept only when the pair (b, c) is the
smallest of its orbit (by the key b * 4096 + c) under H, the elements of GL4 that fix every assigned pair. At the root
H is GL4, and b is already the smallest of its orbit, so only the stabilizer of b can lower the pair. The rule is
applied only when the coset of the branching term occurs once in the leaf and no group of equal cosets is partly
assigned: then his ordering of equal first factors and the rule do not interfere (a solution moved by an element of H
keeps the assigned pairs, and the unassigned groups can be sorted again). The branching term is his.

**Results** on hard leaves of class 658 (every leaf without a completion):
- the 1,125 leaves of the profile: 21,910 nodes instead of 1,165,620 (53x), 0.6 s instead of 7.6 s;
- all 22,499 hard leaves of the sample: all refuted, 478,624 nodes instead of 30,005,948 (63x), 14 CPU-seconds instead
  of 265 (and 4,096 for his solver); the slowest leaf in 0.32 s instead of 30 s (his: 1,180 s).
With `leafroot` first, the 100,000 leaves of the sample cost about 15 CPU-seconds: 0.15 ms a leaf instead of 41 ms.

**The soundness test** (`exp/gen_sat.py`, `runs/gate/pairsym_sat_test.txt`): leaves that have a completion, from the
schoolbook algorithm moved by the element of G0 that puts the most of its first factors into a class, then scrambled
by random flips; each is checked against T mod S. 200 leaves for each of the classes 595 and 605 (24 terms), 690 (28),
610 and 706 (32), with a time limit of 60 s a leaf. No run refuted any of the 1,000 leaves. Every leaf completed
without the rule was completed with it too (571 leaves), and 33 more were completed only with it; the others reached
the time limit in both runs (these leaves are hard to complete: 396 with the rule, 429 without).

**In csolve:** the rule is the option `--pairsym` of `csolve.rs` (the group action is computed from the 20,160
matrices of GL4 and the stabilizers of every b). Without the option csolve is still his search: on the 1,125 leaves
every verdict and node count equal his again. The rule was first tried in an experimental copy of csolve (not in the
repository); with `--pairsym`, csolve gives the same verdicts and node counts as that copy on the 22,499 hard leaves.

## A faster plane search (lp/, 2026-12-20 and 21)

**Where the time goes.** A profile of his search (`lineenum9vr` built with masks of one word, `--inherit 1
--lpadd 10`) during the raise of plane 658 on 12 threads: the LP solver (`PackLP::solve` of `packlp.h`) takes 67% of the time, the lookahead (`prep`) 14% and
the separation of rows (`lpCustom`) 7%. On 10 jobs, 93% of the LP solves are the first round of a node, with about
110 rows, 12 columns and 20 pivots.

**The changes**, in `lp/lineenum9vrf.cc`, a modified copy of his `lineenum9vr.cc` (its header lists every change):
1. `lp/packlp_fast.h` (`-DFASTLP`): his `PackLP` with the dictionary kept by columns, the ratio test in two passes (the
   limit of every row without branches, then his scan, which skips blocks of 8 rows that it could not take), and no work
   on columns with a zero in the pivot row. Each entry gets the same floating-point operations as in `packlp.h`: on
   10,696 node LPs dumped from the search, every iteration count, objective, primal and dual equal his
   (`lp/lpb/bench_lp`), and the solver is 1.8 times as fast.
2. A lookahead without loads by row id (`-DNW=1`, IPs of at most 64 labels): the need of each active row from popcounts
   of three masks (the labels taken at least once, twice, three times), and the weights of all rows in one pass. The
   needs equal the counts that `add()` keeps at every node of 10 jobs (`-DCHECKNEED`).
3. `INHTAU=0.5`: with `--inherit 1` a child takes from its parent's final LP only the rows whose slack is at most 0.5 at
   the parent's optimum (his option takes all of them). The LPs fall from about 110 rows to 40.

**Results** on 60 jobs of the raise of plane 658 at L = 24 (`lp/bench/jobs60.txt`, 2 threads, `lp/bench/run2.sh`).
Every run has the 78,165 leaves of his program on these jobs:

| Search | Nodes | CPU seconds | Speed-up |
|---|---|---|---|
| his `lineenum9vr`, the options of his table searches (`--inherit 0 --lpadd 50`) | 5.96 million | 359 | 1.0 |
| his `lineenum9vr`, `--inherit 1 --lpadd 10` | 5,969,457 | 227 | 1.6 |
| and `packlp_fast.h` | 5,969,457 | 137 | 2.6 |
| and the lookahead of change 2 (`lineenum9vrf`) | 5,969,457 | 122 | 2.9 |
| and `INHTAU=0.5` | 5,977,797 | 78 | 4.6 |

Then the LP takes 55% of the time, the lookahead 20% and the separation 13%. Every LP prune is still certified by his
exact integer check, so a change of the LP path changes the node count but not the leaves.

**Tried and dropped**, each on the same jobs or on the dumped LPs:
- Warm starts of the later rounds of a node (`--warmlp`: the separated rows go into the last dictionary, then a dual
  simplex): 83 CPU-seconds against 79. A warm round needs about 38 dual pivots, as many as a cold solve, because the
  added rows are the ones that the last point violates. The dual simplex needed Bland's rule after a run of degenerate
  steps: without it 279 of 2,000 random LPs cycled (`lp/test_dual`), with it none of 20,000; with pivots of at least
  1e-7 and a check of the result it gave no wrong optimum on the dumped LPs (`lp/lpb/test_warm`).
- A dual simplex from x = u that stops at the prune bound: 26 to 90 pivots against 15 to 36 for the primal simplex from
  x = 0 (`lp/lpb/test_dualstart`). Only 37% of the first-round LPs prune.
- The counts by popcounts in the separation pass too: 87 CPU-seconds against 81.
- The parent's LP gap as a sign that a child will not prune: at every node that the LP keeps, the LP value equals the
  number of slots left (the LP is a test of feasibility), so the gap is always 0.

**Stops and resumes.**
- `DRAINFILE=f` or `DRAINAFTER=s` (environment of `lineenum9vrf`): once the file f exists, or after s seconds, no new
  job starts; the started jobs finish and are recorded, and the run ends with `DRAINED` (exit code 4).
  `lp/bench/drain_test.sh`: the 60 jobs stopped after 15 s and resumed give his 78,165 leaves, none twice, and every
  job is recorded once.
- `exp/keep_done_leaves.cc FRONTIER STATE LEAVES OUT`: keeps the leaves of the jobs that the state file records as done
  (a leaf line starts with the three elements of its job) and checks the count of each job against the state file. A
  search that is stopped hard runs its started jobs again when it resumes, so without this filter their leaves would
  appear twice.
- The state file names a job by its index in the list of depth-3 nodes, and the options can change that list: with
  `INHTAU=0.5` plane 658 has 8,765 jobs, without it 8,768. A resume must use the options of the run that wrote the
  state file.
- `run_plane3.sh C L ENUM THREADS`: `run_plane2.sh` with `lp/lineenum9vrf`, `INHTAU=0.5` and `--inherit 1 --lpadd 10`;
  `touch STOP` in the run's folder stops the search cleanly, and the time limit `SECS` does the same. A run again
  resumes: it takes the jobs from the list of the first run (`frontier3.txt`), then filters the leaves. (Since
  2026-12-21 it also sets the switches of the next section.)
- `run_plane2.sh C L ENUM THREADS`: his search and our leaf tools (`leafroot --raw`, then `csolve --pairsym`);
  `ENUMBIN` and `LPOPTS` choose another search binary and other LP options.
- `leafroot --raw SEEDED_TSV CLASS QS_FILE LEAVES THREADS OUT` reads the leaves as his search writes them, in batches
  (the same survivors as `leafq.py` and then `leafroot`, byte for byte, on the 100,000 leaves of the sample), and
  `csolve` reads its input in batches (the same output).

**The raise of plane 658** (`runs/raise2/c658_L24`, not in the repository) has run since 2026-12-20 20:47 with
`--inherit 1 --lpadd 10`. At 22:22 its search binary was changed to one with `packlp_fast.h`; the work of the jobs that
had started was lost, and their leaves were removed with `keep_done_leaves`. Its size estimate grew from 5 x 10^9 nodes
(at 23% of the jobs) to 1.5 x 10^10 (at 76%): the jobs are heavy-tailed, and the long jobs finish last. On 2026-12-21
at 07:00 it had 6,676 of its 8,768 jobs done and 887 million leaves (73 GB).

**The point searches after the plane raises** (`lp/bench_pt`): his search on 30 random jobs of the point IPs at L = 26
with the planes one higher (`ip334 --assume 3`): point 707 has 1,631 jobs, and the 30 took 150 CPU-seconds with 35
leaves (about 2.3 CPU-hours for all); point 708 has 1,368 jobs, and the 30 took 227 CPU-seconds with no leaf (about 2.9
CPU-hours). Heavy tails could make these ten times larger.

**Building and the benchmark.** `lp/build.sh` builds `lp/lineenum9vrf` and the tests (Apple clang, Homebrew's HiGHS).
`lp/bench/run2.sh NAME BINARY THREADS "OPTIONS"` (with `INHTAU` in the environment) needs `ip.txt` and `frontier3.txt`
in `runs/raise/c658_L24` (not in the repository: `run_plane.sh 658 24 vr 12` writes the IP, and
`DUMPFRONTIER=frontier3.txt DUMPONLY=1` with the options of `lp/bench/run.sh` writes the job list), and the leaves of
his program on the same jobs (`lp/bench/run.sh his HIS_LINEENUM9VR 2` writes them to `lp/bench/lv_his.txt`).

## Fewer and cheaper LPs in the plane search (lp/, 2026-12-21)

**Where the nodes are.** On the 60 benchmark jobs (after the changes above: 5,977,797 nodes, 78,165 leaves) the tree is
widest at depth 13 (678,000 nodes) and has about 78,000 nodes at each depth from 21 on: a path to a leaf has few
branches near its end. The search calls the LP at 2.5 million nodes. 59% of the calls prune the node; kept duals of
earlier prunes end 3.4 million more nodes without an LP. So most nodes are dead ends, and most LPs are for dead ends.

**Three changes of the search**, switches of the environment in `lp/lineenum9vrf.cc` (its header describes them):
1. `FREEX=1`, the free child. If the final LP point of a node has at least one unit on a child's label and nothing on
   the labels below it, that point minus one unit is feasible for the child, so the child's LP cannot prune it. The
   search then solves no LP for the child and uses the parent's dual for the fixing step. 72% of the LP calls that kept
   a node were for free children (742,568 of 1,028,343), and no LP of a free child pruned it.
2. `SKIPX=2`, the skip test. Of the children with a label above the first label of the node's LP point, 95% are dead
   ends (4.44 million of 4.65 million). When a dual ends such a child, the search checks the same dual at the node's own
   state for all labels above the child's label. If the exact check shows that those labels cannot fill the open slots,
   the search visits none of the later children. A variant with an LP of its own for this test (`SKIPX=1`) was slower:
   that LP needs 61 pivots.
3. `WARMX=1 WXI=1e-8`, warm starts (`lp/packlp_warm.h`). The search keeps the final dictionary of each node's LP. A
   child copies it, applies its own data and runs a dual simplex that stops when the objective is below the number of
   open slots. Without more this gave little: 97.6% of the dual pivots left the objective as it was, and a call needed
   34 pivots. A perturbation of the zero reduced costs (`WXI`) cured it: 13.5 pivots a call, and no call fell back to a
   cold solve. Every prune still passes his exact check of the dual, which holds for any dual, so the perturbation
   cannot cause a wrong prune.

**Three changes of the code** (`-DNW=1`), found with a profile by source line:
- A kept dual has its label part computed once, so a repeated check costs its rows and the few labels that it does not
  cover (the checks were 13% of the time, then 1%).
- The dual simplex chooses the leaving row with NEON (that loop cost more than the update of the dictionary).
- The lookahead no longer sorts the active rows by slack (9% of the time): `post()` scans their slack bytes 16 at a
  time. The separation scan filters 8 rows at a time.

**Results** on the 60 jobs (2 threads, while the raise of plane 658 ran on 12 threads). Every run has his 78,165 leaves:

| Search | Nodes | CPU seconds | Speed-up |
|---|---|---|---|
| his `lineenum9vr`, the options of his table searches | 5.96 million | 359 | 1.0 |
| the changes of 2026-12-20 (`INHTAU=0.5`) | 5,977,797 | 78 | 4.6 |
| and the free child | 6,223,987 | 76 | 4.7 |
| and the skip test | 2,983,884 | 62 | 5.8 |
| and warm starts without the perturbation | 2,976,542 | 57 | 6.3 |
| and the perturbation | 2,879,312 | 37 | 9.7 |
| and the label parts of the kept duals | 2,879,311 | 31 | 11.4 |
| and the leaving row with NEON | 2,879,311 | 28 | 12.8 |
| and the lookahead without the sort, the scan filter | 2,879,311 | 26 | 13.7 |

The node counts of one build differ by one or two between runs on threads, because a thread keeps the duals of its
earlier jobs.

**Checks of the final build:**
- The 60 jobs on 2 threads, and on 6 threads with work sharing (`--donate 12`): his 78,165 leaves.
- 14 jobs of the raise of plane 658 with many leaves (`lp/bench/jobsB.txt`, `lp/bench/runB.sh`): each job has the number
  of leaves that the raise recorded with the search of 2026-12-20 (4,515,614 in all), and the leaf lines of both runs
  are equal as sorted lists.
- A build with `-DCHECKNEED` on the 60 jobs: every fast check of a dual equals his `certB`, and every need from
  popcounts equals the count that `add()` keeps.
- `lp/lpb/test_warm2`: on random chains of child changes and added rows, 25,620 comparisons with cold solves: the same
  optimum in each, and every early stop was a valid bound.
- `lp/bench/drain_test.sh` with a stop after 4 s: his leaves, none twice.
- The build without flags and switches is his search node for node (5,969,457 nodes with `--inherit 1 --lpadd 10`); the
  build with masks of four words and the new switches has his leaves too.

**Tried and dropped:** the options `--sibk 8`, `--lpadd 4` and `--lp 1 21`, `WTAU` 0.05 and 2, and `WXI=1e-9` (each
within 3%, or slower).
**Not built:** 45% of the duals of LP prunes are covers (every weight 1) of 2 to 5 rows, so a search for a cover among
the rows of the dictionary could replace many LPs.

**The raise of plane 658 again.** The search of 2026-12-20 ran without `--donate`, so a job ran on one thread from its
start to its end. On 2026-12-21 at 08:32, 7,740 of the 8,768 jobs were done, with 407 million leaves; the jobs that
were still running had written 614 million leaves more and held most of the work in flight (about 51 thread-hours).
The search was stopped and resumed at 08:35 with the build of the perturbation row above (`WARMX`, `FREEX`,
`SKIPX=2`) and `--donate 12`: the finished jobs are kept, and the others start again. It then wrote 62,000 leaves a
second, against 27,000 before. `run_plane3.sh` now takes the jobs from the list of the first run (`--frontierfile
frontier3.txt`), so a resume has the same jobs whatever the options are.

## Plane 658 in full, exact planes, and the planes that the point searches need (2026-12-21)

**The size of plane 658.** On 2026-12-21 at 15:10 the raise of plane 658 (L = 24, `runs/raise2/c658_L24`) had finished
8,766 of its 8,768 jobs: 3.06e10 nodes and 1,524,571,641 leaves, in 474,227 thread-seconds (132 CPU-hours, over the
three builds of the search that the run used). The two jobs left, with the labels (1,2,3) and (2,3,4), had written
about 320 million leaves more. The earlier estimates of this search (4.5e8 nodes, then 8.9e8, 5e9 and 1.5e10) were
means over the finished jobs, and the largest jobs finish last:
- the median job has 1 node, the mean job 3.5 million;
- 10 jobs hold 53% of the nodes of the finished jobs, 45 jobs hold 89%, and 236 jobs hold 99.5%;
- the 20 jobs with three distinct labels among the six smallest (1 to 6) hold 70% of the nodes and 83% of the leaves
  (18 of them were finished, with up to 2.6e9 nodes and 193 million leaves a job).

Random dives do not see these jobs either: 300,000 dives of his estimator into this search all end by depth 9. With
`--donate 12` idle threads take parts of a running job only when no job of the list is left to start; until then a
large job has one thread.

**The lock of the leaf file (`LEAFBUF`).** His search writes each leaf at once, under a lock and with a flush, which
is the safest way. In a sample of the running raise (12 threads in jobs with many leaves) the threads waited for this
lock 23% of their time. `lp/lineenum9vrf.cc` now keeps the leaves of a thread in a buffer of that thread. It writes
the buffer under the lock when it holds `LEAFBUF` bytes (default 65536; 0 is his way) and at the end of every job and
of every donated piece, before the job's state line. So the leaf file has all leaves of every job that the state file
records, also after a hard stop. Checks (`lp/bench/leafbuf_tests.txt`):
- The 60 benchmark jobs: his 78,165 leaves on 2 threads (2,879,311 nodes, 26.0 thread-seconds, as before the
  change), on 6 threads with work sharing, with `LEAFBUF=0` and with `LEAFBUF=100`; a clean stop and resume: his
  leaves, none twice.
- The 14 jobs with many leaves on 4 threads with work sharing: 4,515,614 leaves, each job with the count that the
  raise recorded, and the same lines as sorted lists.
- `lp/bench/kill_test.sh`: the search killed (`kill -9`) after 5 s and 9 s (2 threads) and 3 s (6 threads) on the 60
  jobs and after 150 s on the 14 jobs. Each time `exp/keep_done_leaves` finds every leaf of every recorded job
  (34,980, 54,976, 52,596 and 2,323,162 leaves of 18, 38, 38 and 6 jobs), and the file ends with a whole line.

The gain on 12 threads is not measured yet: the raise of plane 658 runs with the build before this change.

**The root step inside the search does not help (`exp/prefix_root.rs`).** The root step of the completion search
(`leafroot`) refutes 74% of the leaves of plane 658. Could it refute a node of the profile search, so that its leaves
are never made? For a node with d placed terms the test replaces the number of terms in the kernel of a functional
by its upper bound (the placed terms in the kernel and all open slots). On 509,389 leaves spread over the leaf file
(`runs/gate/prefix_root_c658.txt`) the smallest depth at which this test refutes all leaves below a node is 24 for
292,992 leaves (the leaf itself), 23 for 81,708, 22 for 1,931 and 21 for 12. So the test would remove 0.4% of the
leaves two levels early and none of the search. On the same sample `leafroot` passes on 134,385 leaves (26.4%), and
`csolve --pairsym` refutes all of them in 73.5 CPU-seconds (0.55 ms a hard leaf, 0.155 ms a leaf with the root step).

**Raising smaller classes first helps little.** In a sample of 169,797 leaves every leaf has a tight row (a superspace
that holds as many terms as its cap allows) of dimension 7 and of dimension 8, 99.95% have one of dimension 6, 75.8%
one of dimension 5 and 13.2% one of dimension 4. If the 40 classes of dimension 6 with a bound below their upper
bound (next paragraph) were one higher, 29% of the leaves would remain; with the 160 such classes of dimension 5
one higher, 45%; with both, 21%. So a ladder from the smaller classes, each step a search of its own, would cut the
leaves of a plane 3 to 5 times at best.

**T mod U is four copies, and an upper bound for every class (`exp/ub_classes.py`).** For a functional X on the
first factors (a 3x3 matrix), the slice of <3,3,4> is the transpose of X tensor the 4x4 unit matrix. So T mod U is
the tensor of the matrix space U^perp (the 3x3 matrices that vanish on U) tensor the 4x4 unit matrix: four copies of
one small tensor with the first factor shared. If U^perp lies in a space spanned by m matrices of rank one, then
rank(T mod U) <= 4m. `runs/ub/ub_classes.tsv` has the least m for each of the 710 classes (class, dimension, bound of
his table with his raises, 4m):
- no bound of his table exceeds 4m (a check of the table);
- the bound equals 4m, so the rank is known exactly, for the 3 classes of dimension 8, 16 of the 17 of dimension 7, 55
  of the 95 of dimension 6, 79 of the 239 of dimension 5, 18 of the 239 of dimension 4 and 3 of the 95 planes (663, 666
  and 670, at 24);
- 4m is not the rank in general. For class 20 (dimension 7) U^perp is spanned by the unit matrix and a matrix with the
  irreducible characteristic polynomial x^3 + x^2 + 1; one copy has rank 5, so 4m = 20, but his bound is 18 and
  `runs/ub/ub_c20_r18.txt` is a decomposition with 18 terms. Over F2 the rank of copies is not additive.

**Upper bounds by a walk in the flip graph (`exp/flipub.rs`).** The walk of Kauers and Moosbauer [2] starts from the
schoolbook decomposition with its first factors taken mod U and applies flips, reductions and, when it is stuck, a
step that adds a term. Each new best decomposition is multiplied out and compared with T mod U before it is reported,
and `exp/check_ub.py` checks the files again against the target of `leafq.py` (`runs/ub/check.txt`). For the 40 planes
(`runs/ub/planes_ub.txt`; 12 s on 2 threads and 40 s on 4 threads a plane):

| Best decomposition | Planes |
|---|---|
| 24 terms | 618, 663, 666, 670 (bound 24); 632, 636 (bound 23) |
| 25 terms | 613, 619, 665 |
| 26 terms | 658 (also after 10 minutes on 4 threads) and 20 more |
| 27 terms | 10 planes |

- **Classes 618, 663, 666 and 670 have rank exactly 24 and cannot be raised.** For 618 and 663 the completion search
  agrees: `leafroot` passes the profile of the 24 first factors on, and `csolve` finds a completion, with and without
  `--pairsym`.
- Classes 632 and 636 can rise from 23 to 24 and no further; classes 613, 619 and 665 can rise to 25 and no further.
- For plane 658 the best decomposition has 26 terms, so nothing known speaks against its raise to 25.

**Which planes the point searches need** (`runs/est/whatif_planes.txt`). The point searches at L = 26 with the bounds
of a set of planes one higher (not proved), by 2,000 dives of his estimator. The counts near the root show the
trend; the totals of such dives are not reliable (see "Sizing").

| Planes one higher | 707: nodes at depth 5 | 708: nodes at depth 5 |
|---|---|---|
| all 40 | 120,000 | 110,000 |
| 37: without 663, 666 and 670 | 89,000 | 120,000 |
| the 29 of the 37 with most rows in the two point IPs | 140,000 | 190,000 |
| the 23 with most rows | no result in 900 s | 230,000 |
| the 17 with most rows | 410,000 | 280,000 |
| the 12 with most rows | no result in 900 s | 410,000 |
| only 663, 666 and 670 | 13,000,000 | 8,900,000 |
| none | 17,000,000 | 15,000,000 |

The planes that cannot be raised are not needed, and about 17 raises give most of the effect. The 17, by rows: 677,
683, 679, 672, 658, 659, 682, 680, 673, 660, 668, 619, 657, 687, 686, 678 and 685.
How large the point searches are in full is still not known: his point searches at L = 25 have 1.5 and 12.8 million
nodes, and samples by dives do not size such trees.

**The cost of a plane like 658 and of the route.** The search of plane 658 has more than 3e10 nodes and more than 1.8
billion leaves. With the present build (7.85 microseconds a node on the 14 jobs with many leaves) such a search costs about 70 to
100 CPU-hours, and the leaf checks cost about 0.155 ms a leaf, 80 CPU-hours: 150 to 180 CPU-hours a plane, 13 to 15
hours on the 12 threads of this machine. Then 17 planes like it take 9 to 11 days and 36 planes about 3 weeks, before the point searches. The
other planes may be smaller or larger than 658: their one-minute samples differ by a factor of 19 in leaves.

**Open.** The verdict on plane 658 (its leaf checks follow the search). Estimates of the other planes that count the
large jobs (a sample from deeper levels of each job, checked on plane 658). The leaf checks at the time of the search,
so that only the leaves that pass the root step are kept (the leaf file of plane 658 has more than 150 GB). The leaf
checks on the GPU. A choice of the planes by their effect on the point searches, not by their rows.

## The leaf checks during the search, with the GPU (leafcheck.rs, ccore.rs, lcgpu.rs, run_plane4.sh; 2026-12-21)

The first full raise of a plane (658) kept its leaves in a file of 169 GB and checked them after the search, in two
passes. Here the leaves go through a pipe to `leafcheck`, which checks them while the search runs. No leaf file is
kept, and a job is recorded as done only when all its leaves have a verdict.

**The completion search on the CPU, with the same tree, in less than half the time.** A profile of `csolve --pairsym`
on the hard leaves of plane 658 showed that about half of the time went to one loop of the root node. There a term
takes only the second factors b that are the smallest of their orbit under GL4 (15 of the 4,095), but the code went
over all 4,095 by a Gray code and dropped the others. `ccore.rs` is the search of `csolve.rs`, now shared with
`leafcheck.rs`, with these changes:

- at the root, the information of every T(X) (rank, bases, kernels) comes from the class, and the counts and the list
  go over the 15 orbit-minimal b, with the combinations of each in every T(X) from a table;
- the pair symmetry at the root is a table (per orbit-minimal b, the c that its stabilizer does not lower);
- a node first tests every term for one candidate, and counts only when all have one (98% of the nodes below the
  root end in that test);
- the exact counts take the terms with the fewest b first, and the lists below the root use the Gray code of the
  counts (then his order of the b);
- one solver per thread serves every leaf.

The branching term (the least count, ties to the lowest term) and the candidates are the same, so the tree is the
same. Gates, each by verdict and node count of every leaf:

| Leaves | Mode | Leaves | Nodes | Equal to |
|---|---|---|---|---|
| hard leaves of the 100,000-leaf sample of class 658 | without `--pairsym` | 22,499 | 30,005,948 | Tomar's tsolve334 |
| the same | `--pairsym` | 22,499 | 478,624 | csolve of the commit before |
| hard leaves of the sample of the full raise (509,389 leaves) | `--pairsym` | 134,385 | 2,683,258 | csolve of the commit before |

CPU time on the 134,385 leaves: 74.0 s before, 31 to 38 s now (per-leaf times summed; other jobs loaded the machine
in all runs). On the 3,306,676 leaves of 14 leaf-rich jobs, measured back to back on 4 threads: leafroot and csolve of
the commit before 163.2 CPU-seconds, `leafcheck` on the CPU alone 45.0, and with the GPU 16.5 (plus 5.6 s of GPU
time).

**The dead-node test on the GPU (`lcgpu.rs`, Metal).** Below the root, 98% of the nodes are dead: some unassigned
term has no candidate pair. The kernel makes this test for one node per GPU thread: the residuals of the functionals
that hold an assigned term, their ranks by elimination, then for each term with a tight functional the Gray code over
its b until one has a c. It answers "dead", "not dead" or "not decided" (a term with more than 16 tight or 16
slack-1 functionals). `leafcheck` searches the nodes with the last two answers on the CPU, so only a wrong "dead"
could lose a completion. `leafcheck TARGET --gputest INSTANCES` compares every answer with the CPU's; on the 134,385
hard leaves of the sample:

| Nodes | Count | Dead on the CPU | Dead on the GPU | Not decided | Dead on the GPU but not on the CPU |
|---|---|---|---|---|---|
| children of the roots | 1,909,476 | 1,857,989 | 1,857,988 | 104 | 0 |
| children of the children that are not dead | 632,780 | 631,816 | 631,816 | 1 | 0 |

The GPU of the M4 Pro tests about 0.9 million nodes a second at the first level and 2.0 to 2.4 million at the
second; one CPU thread tested 60,000 to 100,000 in the same runs.

**`leafcheck`** reads the leaves as the search writes them. For each leaf: the root node on the CPU (71% of the
leaves of plane 658 end there); with `--gpu` the children of the root go to the GPU in batches; the children that are
not dead are expanded on the CPU, and their children go to the GPU; what is not dead there is searched on the CPU.
On the sample of 509,389 leaves the totals are the same with and without the GPU, and equal to leafroot and csolve of
the commit before: 375,004 leaves refuted at the root, 134,385 passed on, 3,058,262 nodes (the root nodes of all
leaves included), no completion. With the GPU, 83% of the nodes are tested there (2,541,727 in 2.5 to 3.5 s of GPU
time), and the CPU time on one thread falls from 31.9 s to 10.5 s (20.6 microseconds a leaf; another job used 12
threads).

**The pipe and the state file.** With `STATEMARK=1` the search (`lp/lineenum9vrf`) writes the state line of a finished
job into the leaf output, as a line `#S ...` after the job's leaves. `leafcheck` appends it to `state.txt` when every
leaf before it has its verdict. A stopped run resumes from `state.txt` alone: the jobs without a line run again. A leaf
with a completion goes to `completions.txt` with its B and C, checked against T mod S, and `leafcheck` asks the
search for a clean stop. `run_plane4.sh C L THREADS` runs both from copies of the script and of the two programs in
the run's folder (`runs/raise4/c<C>_L<L>/bin`), so a later edit or build does not touch a run.

**Tests** (`runs/gate/leafcheck_tests.txt`):

- `test_plane4.sh` on the 60 benchmark jobs: a whole run with the GPU and one without give the benchmark's 78,165
  leaves and the counts of the file pipeline (76,556 refuted at the root, 1,609 passed on, 88,547 nodes). After a
  killed search, a killed `leafcheck` and a clean stop, the resumed runs end with each of the 60 jobs recorded once
  and 78,165 leaves.
- 14 leaf-rich jobs (3,306,676 leaves) through the pipe with the GPU: 2,986,676 refuted at the root, 320,000 passed
  on, 6,565,095 nodes, equal to leafroot and csolve of the commit before on a leaf file of the same jobs. The search
  with the checks in the pipe took 185 s on 6 threads; the search alone, writing the file, took 200 s.
- 200 leaves of class 610 that have a completion (`exp/gen_sat.py`), with a limit of 5 s a leaf: no leaf is refuted,
  with the GPU or without it. With the GPU 80 completions are found and 120 leaves stop at the limit; on the CPU alone
  85 and 115 (the leaves near the limit differ from run to run). Every completion is checked against T mod S. A first
  version of the GPU path expanded every child of such a leaf that is not dead and ran out of memory; now a leaf with
  more than 256 such children, and a node with more children than a batch holds, go to the depth-first search on the
  CPU.

**What a plane like 658 costs now** (from the sample; a full raise with the new script is not yet run): the search
about 80 CPU-hours as before; the leaf checks about 12 CPU-hours and 4 GPU-hours, during the search. The two passes
after the search of the first raise take about 110 CPU-hours: leafroot 12, and csolve, still running at the time of
this commit, 47 for the first 47% of its leaves. On 12 search threads that is one pass of 7 to 8 hours where the
three passes take 16 to 17.

Build: `bash lp/build.sh`; `rustc --edition 2021 -O -C target-cpu=native leafcheck.rs -o leafcheck` (and the same
line for `csolve.rs`); `ccore.rs` and `lcgpu.rs` are modules of both. The kernel is for classes with 64 functionals
(the planes); for other classes `leafcheck` runs on the CPU.

## After the first full check: wide leaves, labels that occur four times, the sizes of the planes (2026-12-21, night)

**The leaves with the most nodes are wide, and the GPU now takes them (`leafcheck --alivemax`).** In the completion
pass of the first raise of plane 658 (`csolve --pairsym` on the leaf file, `exp/resstat.rs` for the sums), the first
293,902,833 hard leaves have 6,705,555,158 nodes and 52.0 CPU-hours of leaf time:

| Time of a leaf | Leaves | Nodes | Share of the time |
|---|---|---|---|
| under 1 ms | 265,455,834 | 3,140,403,883 | 52.6% |
| 1 to 10 ms | 27,333,328 | 1,817,128,786 | 31.1% |
| 10 to 100 ms | 1,084,224 | 1,042,413,684 | 11.7% |
| 0.1 to 1 s | 28,657 | 469,759,765 | 3.2% |
| 1 to 100 s | 787 | 178,216,689 | 1.0% |
| 100 s or more | 3 | 57,632,351 | 0.3% |

The three slowest leaves take 106, 237 and 299 s (13.9, 25.3 and 18.4 million nodes). These leaves are wide, not
deep: a leaf with 809,440 nodes has 1,320 children of the root, of which 1,314 are not dead, 793,085 nodes at the
second level (99.6% dead) and 15,034 at the third (all dead). The first version of `leafcheck` sent every child of
the root after the 256th that is not dead to the CPU (a rule against the memory use of leaves with a completion).
The pieces of the second level already bound the memory, so the rule is now an option (`--alivemax N`, default: no
limit), and a node on the GPU counts one microsecond against the time limit of its leaf. With the same node counts:

- four slow leaves (4,041,765 nodes), one thread and the GPU: 30.5 CPU-seconds with the old rule, 12.6 without;
- the two slowest leaves (43,763,145 nodes): 536 CPU-seconds in the completion pass, 154 CPU-seconds and 19 s of GPU
  time now;
- five pieces of 40 MB late in the leaf file (2,442,230 leaves): the hardest piece (490,445 leaves, 11,281,098 nodes)
  40.4 CPU-seconds before and 32.7 now, the others unchanged;
- 200 leaves of class 610 with a completion (limit 5 s): 80 found (79 with the old rule), none refuted;
- the sample of 509,389 leaves and `test_plane4.sh`: the counts of the commit before (record:
  `runs/gate/leafcheck_wide.txt`).

The late part of the leaf file is harder than the sample that sized the leaf checks: 24, 24, 67, 19 and 30
microseconds of CPU a leaf on the five pieces (GPU: 10 to 17), against 21 on the sample. So the estimate of the
section before is low: the leaf checks of a plane like 658 take about 16 CPU-hours, not 12, and the one pass about 8
to 9 hours, not 7 to 8.

**A search for the planes where a label may occur four times (`lp/mk_m4f.py`, `lp/lineenum9m4f`).** In the IP of a
plane raise at L = 24 a label may occur up to four times for 13 of the 34 planes that can still be raised (610, 619,
657, 661, 662, 665, 668, 674, 675, 678, 679, 681, 683; six of them are among the 17 planes with most rows). Tomar's
`lineenum9vr`, and `lineenum9vrf` made from it, handle up to three; his archive has `lineenum9m4` for four, which his
script `enum/mk_m4.py` derives from `lineenum9vr.cc` by counted text replacements (a fourth mask `r4`).
`lp/mk_m4f.py` does the same for `lineenum9vrf.cc`: 39 of his replacements and 47 for the parts that
`lineenum9vrf.cc` adds (the multiplicity masks of the vectorized passes, the weighted dual check, the warm LP, the
skip tests). `lp/build.sh` derives `lineenum9m4f.cc` and builds it; `run_plane4.sh` takes the search program by the
largest label cap of the IP. Tests (`lp/bench/m4f_tests.sh`, record `runs/gate/m4f_tests.txt`):

- on the 60 benchmark jobs of plane 658 (no cap of 4, one thread) every count equals `lineenum9vrf`: nodes by depth,
  LP calls, pivots, the leaves;
- on 12 sub-problems of plane 683 at L = 24 (30 labels forbidden, `lp/bench/m4f_sub.txt`; each keeps the labels of
  three leaves that take the label of cap 4 four times) the leaves are those of his `lineenum9m4` with his options:
  315,793 leaves, each once, 1,259 of them with a label four times (on a sub-problem of 54,323 leaves his program
  takes 182 s and `lineenum9m4f` 16 s);
- the build with `-DCHECKNEED` (his code beside the vectorized passes at every node) and the work sharing on 6
  threads give the same leaves.

The leaf checks on class 683: on 2,812 leaves of these sub-problems (171 with a coset four times, 432 with one three
times) `csolve` without `--pairsym` has the verdict and the node count of Tomar's `tsolve334` for every leaf (118,517
nodes), and `leafcheck`, with the GPU and without it, has the counts of `csolve --pairsym` (2,291 refuted at the
root, 521 passed on, 7,820 nodes). The 171 leaves with a coset four times all end at the root.

**Size indicators of the planes (`runs/est/plane_sizes.txt`).** For each plane: the search of Tomar's raise (L = 23,
complete in seconds) and the numbers of nodes at depths 3 and 5 of the raise at L = 24. Plane 658 has 135,157 nodes
and 175 leaves at L = 23, and 8,860 and 380,885 nodes at depths 3 and 5 of L = 24. Of the 17 planes with most rows
only 677 is larger by the nodes at depth 5 (1.66 times); the others are between 0.24 and 0.96 of plane 658, and the
sum over the 17 is 11.1 times plane 658. This is a rough indicator only: the jobs of plane 658 differ in size by
seven orders of magnitude, and one-minute samples and random dives missed its size before.

**Closed by measurement: the order of the labels.** The search places the labels in the order of the IP, and
`--order` takes another. At L = 23 (plane 658: 135,157 nodes, 175 leaves in every order) the order changes the
search up to 9 times: the reversed order has 680,040 nodes, two random orders 212,481 and 329,263, and 120 orders by
the coordinates in a random basis of the quotient space between 75,899 and 243,079 (`runs/order/sweep23_c658.txt`).
At L = 24 this does not carry over. On three sub-problems of plane 658 (16 random labels forbidden; 57,589, 2,028 and
85,735 leaves in every order) the five best orders of L = 23 are between 24% better and 27% worse than the IP's
order, and the best of 24 new random basis orders on one sub-problem (21% better) is 30% worse on the second and 4%
better on the third (`runs/order/ab24_*.txt`, `sweep24_c658_z16_s1.txt`; scripts in `exp/order`). No order found is
better than the IP's order on all three.

**Closed by measurement: the dead ends of the search.** A profile of the search on the leaf-rich jobs: the LP and
its dual checks 58% (the dual simplex 26%, the set-up of a child's LP and the separation 20%, the dual checks, fixes
and copies 12%), the lookahead 27% (`prep` 19%, `post` 8%), `add` 5%, the check and output of a leaf 4%. On the 60 benchmark jobs 68% of the
2,879,313 nodes lie in subtrees without a leaf (`runs/gate/dead_subtrees_c658_60jobs.txt`, counters in
`exp/dead_subtrees.patch`). But these subtrees are small: 56% of their nodes are subtrees of one node (a child that
its own LP ends), 37% are in subtrees of 2 to 127 nodes, and 7% in larger ones (the largest has under 4,096 nodes);
their roots are spread over depths 5 to 20. So a stronger bound at a node, such as cuts or an exact test, would
remove little: the search is near what the LP bound gives.

## Plane 658 is raised, and the transposition halves the rest (2026-12-22)

**Plane 658 is raised to 25: no leaf of its search has a completion.** The first full raise (`run_plane3.sh`, the
three passes with files) ended on 2026-12-22 at 04:13. Its search has 8,768 jobs, 3.68e10 nodes and 2,068,983,806
leaves. The root step refutes 1,477,667,064 leaves. The completion search refutes the other 591,316,742; none has a
completion, and none reached the time limit of an hour (the slowest leaf took 299 s).

Two programs gave every leaf its verdict, and all their counts are equal (`runs/gate/leafcheck_full_c658.txt`):

| | Files, CPU only (`leafroot`, `csolve --pairsym`) | `leafcheck` with the GPU |
|---|---|---|
| Leaves | 2,068,983,806 | 2,068,983,806 |
| Refuted at the root | 1,477,667,064 | 1,477,667,064 |
| Passed on, all refuted | 591,316,742 | 591,316,742 |
| Nodes of the completion search below the roots | 15,642,022,588 | 15,642,022,588 |
| Wall time | 12.1 h on 12 threads | 6.23 h on 4 threads |
| CPU and GPU time | about 145 thread-hours | about 17 CPU-hours (estimate) and 3.31 GPU-hours |

`leafcheck` counts the root of every leaf as a node: its 17,119,689,652 nodes less the 1,477,667,064 leaves refuted
at the root are the 15,642,022,588 nodes of `csolve`. Both runs shared the machine with other jobs, so the times are
upper bounds. The CPU time of `leafcheck` was not recorded at the end of that run (three readings of the process
gave 2.66 to 2.70 cores); `leafcheck` now prints its CPU time and peak memory at its end, and `run_plane4.sh` writes
the CPU time of the search and `leafcheck` together into `times.txt`.

So T mod S_658 has no decomposition with 24 terms, and with the bound 24 of Tomar's table: QuotLB(S_658) >= 25. This
uses no other raise of ours. The rows of the IP of a plane come from the bounds of the subspaces above it, which have
dimension 4 and more; there his final table is `seeded334.tsv`. The list of his raised lines and planes that the run
scripts pass to `mkipS9` does not change the IP of a plane: built without the list it is the same file, byte for
byte.

The times of the completion pass by leaf (`exp/resstat.rs` on its result file of 64.6 GB):

| Time of a leaf | Leaves | Nodes | Share of the time |
|---|---|---|---|
| under 1 ms | 525,557,173 | 6,430,636,657 | 46.0% |
| 1 to 10 ms | 62,479,549 | 4,169,968,576 | 32.0% |
| 10 to 100 ms | 3,176,368 | 2,747,916,360 | 15.0% |
| 0.1 to 1 s | 100,336 | 1,599,323,372 | 5.0% |
| 1 to 10 s | 3,253 | 547,098,582 | 1.5% |
| 10 s or more | 63 | 147,079,041 | 0.4% |

The sum over the leaves is 120.2 CPU-hours (0.73 ms a leaf; the sample of 509,389 leaves gave 0.34 ms: the late
jobs of the search have harder leaves).

**The transposition is a symmetry that the route can use.** Tomar's paper [1, Section 2] names the map
(a, b, c) -> (a^T, c^T, b^T) as a symmetry of T, and says that his route does not use it. His table lists the classes
of subspaces under G0 = {a -> P a Q}: 710 classes. Under G0 with the transposition they are 496: 282 classes are
equal to their transposes, and 214 pairs of classes are transposes of each other (two classes of his table are in
one pair when they have the same class of <3,3,3>, the column `cls333` of `seeded334.tsv`). This gives two things.

1. *A raise of a class is a raise of the class of its transposes.* QuotLB(S, k) and QuotLB(S^T, k) are equivalent.
   Plane 672 is the transpose class of plane 658, so **plane 672 is raised to 25 too**. Among the 17 planes with
   most rows in the point searches there are three pairs (658 and 672, 660 and 673, 686 and 687), and plane 685 is
   in a pair with plane 684. So 14 raises give 18 planes, and one of the 14 is done.
2. *The search of a class that is equal to its transpose runs under a group of twice the order.* `iptr.py` finds
   P, Q with P S^T Q = S, writes t(a) = P a^T Q as a permutation of the labels of the IP, and adds the coset tG to
   the group G of the IP. It does not trust the argument: it checks that t maps every row of the file onto a row with
   the same cap, that t is not in G, that t t is, and that t g t^-1 is for every g. `run_plane4.sh` applies it to
   every IP (`TR=1`, the default; the first IP is kept as `ip_g0.txt`), and its result line names the transpose
   class of a raised class. Ten of the 14 raises are of planes equal to their transposes (677, 683, 679, 659, 682,
   680, 668, 619, 657, 678), and both points are (the stabilizers grow from 96 to 192 and from 168 to 336).

Tests (`runs/gate/transposition_tests.txt`):

- *On the tensor* (`exp/tr_test.py`): 60 decompositions of T (the schoolbook moved by random elements of G0, then
  random flips), each transposed term by term and multiplied out: all equal T. For 14 classes, the terms outside S
  of each decomposition, mapped by (a, b, c) -> (P a^T Q, Q^-1 c^T, b^T P^-1), are a decomposition of T mod S' of
  the same length, where S' = P S^T Q is the representative of the transpose class (658 to 672, 660 to 673, 686 to
  687, 685 to 684, 690 to 689; ten classes to themselves). A control without the swap of b and c fails on all 20
  of its decompositions.
- *On our earlier records*: the complete searches at L = 23 of the two classes of a pair, each under its own
  stabilizer, have the same number of leaves (175 for 658 and 672, 367 for 660 and 673, and so on for 8 pairs).
- *On complete searches* (`exp/tr_planes23.sh`, `exp/trcheck.py`): for the ten planes above at L = 23, the leaves
  under the larger group, with their transposes, are exactly the leaves under the stabilizer in G0, orbit by orbit:

| Plane | Group | Nodes, G0 | Nodes, with t | Leaves, G0 | Leaves, with t | Of them equal to their transpose |
|---|---|---|---|---|---|---|
| 659 | 1 to 2 | 77,008 | 43,041 | 102 | 64 | 26 |
| 668 | 2 to 4 | 41,884 | 34,911 | 76 | 52 | 28 |
| 657 | 2 to 4 | 52,217 | 34,055 | 136 | 84 | 32 |
| 677 | 1 to 2 | 243,999 | 126,621 | 306 | 180 | 54 |
| 682 | 2 to 4 | 345,659 | 183,969 | 261 | 151 | 41 |
| 680 | 2 to 4 | 179,575 | 105,325 | 259 | 155 | 51 |
| 678 | 3 to 6 | 433,950 | 232,362 | 207 | 120 | 33 |
| 683 | 1 to 2 | 273,987 | 153,412 | 172 | 98 | 24 |
| 679 | 1 to 2 | 152,832 | 86,830 | 121 | 75 | 29 |
| 619 | 2 to 4 | 1,176,503 | 617,440 | 5,440 | 2,773 | 106 |

- *On Tomar's own point search*: point 707 at L = 25 with his table and the group of order 192 has 574 jobs
  (942 under G0), 528,379 nodes (1,133,706) and takes 1,027 CPU-seconds (2,139). It finds one leaf, the leaf of his
  run, which `leafcheck` refutes (`runs/gate/point707_L25.txt` for the run under G0).

**What it changes for the route.** By the number of nodes at depth 5 (`runs/est/plane_sizes.txt`, plane 658 = 1,
a rough indicator), the 16 planes of the 17 that were left came to 10.1. With the pairs and the larger groups the
13 raises that are left come to about 5 (the searches at L = 23 above are 1.2 to 1.9 times smaller with t), and
they give 18 planes. All 34 planes of his list that can be raised come to about 6.

**The point searches run through the same script.** The last step of the route is the two point searches at L = 26
(the quotients by the rank-2 point v2, class 707, and by the rank-3 point v3, class 708). A point IP has 255 labels
and 417,198 rows. `lp/build.sh` builds the search for it from the same source (`lp/lineenum9vrf4`, masks of four
words), `run_plane4.sh` takes the IP from `ip334` and picks the program by the number of labels, and `ASSUME` lists
classes whose bounds the IP takes one higher (plane raises that are not yet proved; the result line says so).
The gate is Tomar's own point search: point 707 at L = 25 with his table has one leaf, the leaf of his run
(`runs/gate/point707_L25.txt`). `leafcheck` checks point leaves on the CPU; its GPU kernel is for the 64 functionals
of a plane quotient.

**A faster separation pass in the point search (`State::sepScan` in `lp/lineenum9vrf.cc`).** A node of a point
search costs about 1.2 ms, more than 100 times a node of a plane search, and a profile with timers shows why
(`runs/gate/sepscan_tests.txt`): every round of row generation scans the 416,943 rows, and of 39 s on a benchmark
(33 jobs at L = 26) the scans take 21 s in the warm LPs and most of the 7 s of the cold LPs. The scan first bounds
the sum of x over a row by a popcount (every label of the support counts as ceil(x)); 3% of the rows pass, and each
got an exact sum: 455 million sums for 9 million violated rows, of which 320,000 enter an LP. Three changes:

- *A second bound in halves* for the rows that pass the first: x <= ceil(2x)/2, so twice the sum is at most the
  popcount bound plus the number of the row's labels with x above 1/2, 3/2, 5/2. 86% of the exact sums go away. The
  rows found are the same, so this is on for every search (`SEPHALF=1`), and the plane search has the counts of the
  build before on the 60 benchmark jobs (2,879,308 nodes, the same LP counts and pivots, 3% less time).
- *Only the rows that pass the first bound are visited* (a mask of the eight rows of a step, not a loop over them).
- *An early stop* (`SEPSTOP=20`, with `--lpadd 20`; `run_plane4.sh` sets both for a point IP): the pass of a warm
  LP scans the rows in blocks of 4,096 from a moving start and ends after the block in which it has 20 violated
  rows. A pass that finds none has scanned every row, so a kept node is still a node that no row cuts off, and every
  prune still passes the exact check of its dual. Other rows enter the LPs, so the node counts move by about 1%;
  the leaves are the same.

On the benchmark the instructions fall by 1.55 times at L = 26 and by 1.31 at L = 25. The whole search of point 707
at L = 25:

| Group | Build | Jobs | Nodes | Leaves | CPU-seconds |
|---|---|---|---|---|---|
| 96, the stabilizer in G0 | commit 2a8ae6b | 942 | 1,133,706 | 1 | 2,139 |
| 192, with the transposition | commit 2a8ae6b | 574 | 528,379 | 1 | 1,027 |
| 192, with the transposition | this build, `SEPSTOP=20 --lpadd 20` | 574 | 524,544 | 1 | 628 |

For scale: his run of this search, with his options, has 1,529,941 nodes and took 31 minutes on 176 threads [1].

**Point leaves are easy on average and have a heavy tail.** A sample of 20,000 leaves of point 707 at L = 26 (from
the what-if search below): the root step refutes 6,739, and `csolve --pairsym` refutes 13,260 of the other 13,261 in
116 CPU-seconds in all. The last one needs 52,249,798 nodes and 817 s, and it is refuted too. So a point search
needs the time limit of a leaf at an hour (the default of `run_plane4.sh`) and several threads for `leafcheck`: one
such leaf holds a thread, and with one thread the full pipe stops the search (the first try of the run below stood
still for that reason).

**The size of the last step: what-if runs (`runs/est/whatif_points_2026-12-22.txt`).** Nothing in this part is a
result: each IP takes the bounds of a set of planes one higher than Tomar's table, and of those raises only 658 and
672 are proved. "all34" is the set of the 34 planes of his list of raised planes that can still be raised.

- *The jobs have a heavy tail, as for the planes.* Point 707 with the 17 planes and the group of order 96: after
  2 h 14 min on 2 threads 441 of 4,036 jobs were done with 5.3 million nodes, 97% of them in 12 jobs, and two
  running jobs had taken 2.7 thread-hours more without an end. With all34 and the group of order 192 there are
  1,040 jobs; in 34 minutes on 3 threads 238 finished with 2.5 million nodes, and three did not finish.
- *An estimate by sampled sub-jobs* (`exp/est_strat.py`: every job runs with a node budget, the jobs over the budget
  are split two levels down, a sample of the sub-jobs runs with the budget, and so on). It errs low: for plane 658
  it gives 1.35e10 nodes where the search has 3.68e10 (`runs/est/est_strat_c658.txt`). With all34 it gives about
  4e8 nodes for point 707 and about 2e8 for point 708. At 0.75 ms a node that is 80 and 40 CPU-hours; with the
  error of the test on plane 658, a few hundred CPU-hours for the two searches. This is an order of magnitude, not a
  count. With only the 18 planes it gives 4.5e8 nodes for point 707, the same within its error, but the exact first
  level has 65 jobs over the budget where all34 has 28.
- *The leaves of point 707 are many and come from one corner.* The run with all34 met 300,713 leaves in its 34
  minutes; all but 8 were refuted within the limit of 60 s set for that run, at 9.3 ms a hard leaf, and the leaf
  checks took 44% of the CPU time of the search. One leaf in about 26,500 needs minutes (the one measured: 817 s).
  The sampled sub-jobs of point 708 have no leaf at all (5,000 sub-jobs).
- *Where they come from.* 134,158 of the first 135,094 leaves are in one job: the profiles with the labels 2, 2, 3, 3,
  four terms in a plane of class 595 (basis E00, E01, E10, five rank-one matrices). His table has the bound 21 for
  that class, so 5 terms may lie in such a plane at L = 26. 57 plane classes have bounds from 19 to 23 in his
  table; they are not among the 34, and the route so far did not look at them.
- *The planes with low bounds rise fast, and so far this changes little.* `run_plane4.sh 595 21` raises class 595
  to 22 in 4 seconds (34 jobs, 30 leaves, all refuted); at L = 22 it has many hard leaves and no verdict yet. A
  survey of short raises of the 38 classes (up to transposition) is in progress at this commit
  (`runs/est/low_planes_2026-12-22.txt`, 16 classes): 15 classes go from 22 to 23 in 4 seconds each (for 5 of them
  the search has no job at all: the rows alone exclude 22 terms), and 10 of these go on to 24 in 5 to 165 seconds
  (616, 631 with 634, 635 with 643, 637 with 644, 638 with 645, 639, 640 with 646, 647, 650 with 651, 653).
  Four raises at L = 23 did not end within the survey's limit of two minutes, and class 632 has 5 leaves over its
  limit of 30 s. These are bounds from Tomar's table for the subspaces above a plane, as every plane raise here. For
  point 707 with all34 the bounds of the first nine of these classes take 4% of the nodes off the exact first level
  of the estimate and 10% off the sample of the second. With these bounds but without the 34 planes at 25 the search is far
  larger (7,546 jobs, most of the first ones over the budget), so the raises of the 34 planes stay necessary.

**Where the route stands.** Done: plane 658, and with it plane 672. Left: 13 plane raises for the 18 planes (about 5
times the work of plane 658 by the rough indicator, each about 80 CPU-hours of search and 17 CPU-hours and 3.3
GPU-hours of leaf checks for a plane of that size), or 25 raises and about 6 times that work for all 34; then the
two point searches, a few hundred CPU-hours by the estimate above. Raises of the low planes can only lower the last
number: a raise removes profiles. `raise_queue.sh NAME THREADS CLASS...` runs the raises one after another from a
frozen copy of the tools (`runs/raise4/NAME/tools`, with their checksums), each in `runs/raise4/c<C>_L24`, with a
line per raise in `runs/raise4/NAME/queue.log`. The order, largest first, one class of each transpose pair:
677 683 679 659 682 680 673 668 619 657 687 678 685, then 681 654 613 669 665 667 662 655 661 664 671 610.

## The plane raises in a queue, the low planes as surveyed, and a correction of run_plane4.sh (2026-12-22, day)

Greg (2026-12-22, 06:56): "commit this work to the main branch and push it to GitHub, and then start the plane raises
one after another on 12 threads, largest first (677, 683, 679, 659, 682, 680, 673, 668, 619, 657, 687, 678, 685, then
the smaller ones)".

**The queue.** `raise_queue.sh q1 12 677 683 ... 610` (the order of the section before) started at 07:14. Each raise is
`run_plane4.sh C 24`: the search on 12 threads, `leafcheck` on up to 6 threads and the GPU, from the frozen copy of
the tools. `exp/raise_record.sh runs/raise4/q1` writes the record of the finished raises
(`runs/gate/plane_raises_q1.txt`): the lines of `times.txt`, the counts line of `leafcheck`, the result line, and a
check that `state.txt` has every job once.

| class | group | jobs | nodes | leaves | refuted at the root | refuted by the completion search | hours | CPU-hours | GPU-hours | result |
|---|---|---|---|---|---|---|---|---|---|---|
| 677 | 1 -> 2 | 6,358 | 37,243,696,582 | 2,181,875,885 | 1,270,222,372 | 911,653,513 | 7.36 | 99.1 | 4.0 | raised to 25 |

- *Class 677 is raised to 25.* No leaf has a completion, and none ran over the time limit of 3,600 s. The class is
  equal to its transpose, so the search ran under the group of order 2 (6,358 jobs for 11,979). `leafcheck` used
  17.3 of the 99.1 CPU-hours; the GPU tested 16,758,728,474 nodes below the roots (16,449,137,664 dead, 186,488 not
  decided) in 3.99 hours.
- *The cost is that of plane 658 for a plane 1.66 times its size.* The indicator of `runs/est/plane_sizes.txt` is
  1.66 for class 677. Plane 658 had 3.68e10 nodes and 2,068,983,806 leaves without the transposition; class 677 has
  3.72e10 nodes with it. Two of the 6,358 jobs hold 41% of the nodes and 49% of the leaves.
- *The rest of the queue.* The indicators of the other 24 raises add up to 8.2 (class 677: 1.66). At the cost of class
  677 for a class equal to its transpose (18 of the 25) and 1.64 times that for the 7 others, the 24 raises take about
  42 hours more. This is rough: the indicator counts nodes at depth 5, and the jobs differ by orders of magnitude.

**The low planes, as the survey ended** (`runs/est/low_planes_2026-12-22.txt`). 31 of the 38 classes (up to
transposition) with bounds below 24 had a try, with short time limits: part 1 on 6 threads with the GPU, part 2 on 2
threads at background priority beside the queue. A class and its transpose class are written together.

| bound now | classes |
|---|---|
| 24 (from 22) | 608 611; 616; 630 641; 631 634; 633 642; 635 643; 637 644; 638 645; 639; 640 646; 647; 648; 650 651; 652; 653 |
| 23 (from 22), the raise to 24 not finished | 609 614; 617; 622; 623 625; 626; 628; 629; 649 |
| 23 (from 22), no try at L = 23 | 596 603 |
| 22 (from 21) | 595; 620 624; 627 |
| 22 (his bound), the raise to 23 not finished | 600 606 |
| 22 exactly | 621 |
| 21 and 23 (his bounds), leaves over the time limit | 597 605 (L = 21); 632 636 (L = 23) |
| no try | 594 602; 598 601; 599 604; 607; 612; 676; 688 |

- *Class 621 has rank exactly 22.* Seven leaves of length 22 have a completion. `exp/check_ub.py` multiplies each of
  the seven out and finds T mod S (a file with one term changed fails); `runs/ub/ub_c621_r22.txt` is the first of
  them. His bound for the class is 22.
- *No unfinished raise has a completion.* The raises that did not end within their limits have leaves that take
  minutes each at these settings (class 628 at L = 23, in its second run: 2,313 of 2,854 jobs done, 8.0 million
  leaves checked, none with a completion).
  They are open, not failed.
- *What it gives the point searches* is not measured again. With the bounds of the first nine classes the estimate
  for point 707 changed by less than its error (the section before).

**A correction of run_plane4.sh** (`runs/gate/late_checker_tests.txt`). Two short raises of part 2 gave no result
line: class 620 at L = 21 and class 596 at L = 22.

- *The fault.* The script keeps the pipe between the search and `leafcheck` open while the search runs and closes
  it when the search has ended. `leafcheck` opened the pipe by its name. Both searches took a second, and
  `leafcheck`, slow at background priority beside a full load, was not ready when the script closed the pipe. The
  lines in the pipe were gone, and `leafcheck` waited for a writer without end. A run in that state has no result
  line, so no verdict was wrong. A search of hours cannot meet it.
- *The correction.* The script opens the reading end before either program starts and passes it to `leafcheck` as
  its standard input. The pipe has a reader from the start.
- *The tests.* With a checker that starts 10 s late, the script of the commit before gives no result on either
  raise within 60 s; the corrected script gives both: class 620 is raised to 22 with its transpose class 624 (the
  search has no job), and class 596 to 23 with class 603 (20 jobs, 1 leaf, refuted at the root). `test_plane4.sh` has
  this as its case 5, and its cases 1 to 4 pass with the corrected script. The queue runs with its frozen copy of the
  script of the commit before; a queue that is stopped and started again under a new name copies the corrected one.

**Where the route stands.** Done: the planes 658 and 672, and 677. Running: the other 24 raises of the queue, for 31
planes. Then the two point searches at L = 26, with the bounds that are proved by then.

## References

1. T. S. Tomar. "The rank of 4x4 matrix multiplication over F2 is at least 35." 2026.
   [hexagonmath.org/2611.00372v2](https://hexagonmath.org/2611.00372v2); programs and Lean proof:
   [github.com/tejasvi/rank444-f2](https://github.com/tejasvi/rank444-f2), doi:10.5281/zenodo.23761132.
2. M. Kauers and J. Moosbauer. "Flip graphs for matrix multiplication." ISSAC 2023.
   [arXiv:2212.01175](https://arxiv.org/abs/2212.01175).
