# <3,3,4> over F2: the pilot toward rank >= 28 (started 2026-12-20)

Greg (2026-12-20): "Yes, start the <3,3,4> pilot. Make it as fast and efficient as possible using NEON, SME, and GPU
where applicable. Don't worry about verification to start."

**Note (2027-01-01).** The bound 28 for <3,3,4> over F2 has an earlier claim by another method: W. Sun [5],
3 December 2026. The route of this folder is a second one to the bound, by an exhaustive search given Tomar's
table. See the section of 2027-01-01 below.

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
  `runs/ub/ub_c621_r22.txt`: a decomposition of T mod S with 22 terms for class 621;
  `runs/est/est_strat_planes_2026-12-22.txt`: sampled size estimates of class 619 and of the two finished raises
  (see "The plane raises in a queue" below).
- `runs/gate/class619_mac_final_2027-01-01.txt`, `runs/gate/class619_mac_2026-12-31.txt`,
  `runs/gate/class619_mac/`: the raise of class 619 on the Mac, which was stopped on 2027-01-01 without a result:
  the final record, the snapshot of 2026-12-31, the records of the run and its tools (see the section of
  2026-12-26 to 2027-01-01 below).
- `exp/wupeng/test_ours.py`, `exp/wupeng/mk_mod.py`, `runs/gate/wupeng_counting_2027-01-01.txt`,
  `runs/gate/wupeng_counting/test_ours.out`: the double counting of Wu and Peng [3] with the class bounds of our
  route, one length higher (see the section of 2027-01-01 below). `exp/wupeng/wp_lp.py`, `exp/wupeng/wp_exact.py`,
  `exp/wupeng/run_lp.sh` and the other files of `runs/gate/wupeng_counting/`: their relaxation for <3,4,4> as a
  linear program, the outputs of its runs, and a witness at length 32 in exact arithmetic.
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
| 683 | 1 -> 2 | 4,987 | 27,694,399,447 | 2,103,419,734 | 1,313,375,483 | 790,044,251 | 6.15 | 79.4 | 3.7 | raised to 25 |
| 679 | 1 -> 2 | 4,823 | 13,817,089,070 | 1,009,044,933 | 680,059,353 | 328,985,580 | 3.61 | 41.3 | 1.8 | raised to 25: one leaf over the time limit, decided apart (the section after this one) |
| 659 | 1 -> 2 | 4,364 | 5,549,515,174 | 332,847,553 | 269,908,165 | 62,939,388 | 1.26 | 14.5 | 0.5 | raised to 25 (queue q2, the same tools) |
| 682 | 2 -> 4 | 3,567 | 37,424,172,199 | 2,300,065,290 | 1,136,487,747 | 1,163,577,543 | 6.34 | 78.3 | 4.4 | raised to 25 (queue q3, the faster search of the night section) |
| 680 | 2 -> 4 | 3,260 | 15,599,000,440 | 1,219,299,292 | 772,847,559 | 446,451,733 | 2.66 | 31.3 | 1.9 | raised to 25 (queue q3) |
| 673 | 2 | 5,286 | 28,370,240,935 | 1,957,272,346 | 1,241,389,598 | 715,882,748 | 5.26 | 58.0 | 3.5 | raised to 25, and class 660 with it (queue q3; the transpose of 673 is class 660, so no larger group) |
| 668 | 2 -> 4 | 2,942 | 4,531,290,168 | 266,866,862 | 203,941,882 | 62,924,980 | 0.79 | 9.7 | 0.4 | raised to 25 (queue q3) |
| 619 | 2 -> 4 | 3,362 | | | | | | | | started 16:40 on 2026-12-23 and stopped by hand after 6 minutes: its leaf checks held the search (the section "Class 619 and the rule for equal first factors"); it runs again after class 685, with new tools |
| 657 | 2 -> 4 | 2,201 | 3,700,402,373 | 247,055,483 | 199,145,792 | 47,909,691 | 0.71 | 7.7 | 0.4 | raised to 25 (queue q3) |
| 687 | 3 | 4,425 | 26,393,275,179 | 1,702,149,209 | 1,089,360,422 | 612,788,787 | 4.51 | 53.5 | 2.8 | raised to 25, and class 686 with it (queue q3; the transpose of 687 is class 686, so no larger group) |
| 678 | 3 -> 6 | 2,228 | 24,806,326,819 | 1,886,616,154 | 1,101,877,872 | 784,738,282 | 4.27 | 50.6 | 3.1 | raised to 25 (queue q3; the first raise under a group of order 6) |
| 685 | 3 | 4,175 | 7,053,578,430 | 400,459,304 | 273,614,350 | 126,844,954 | 1.22 | 15.1 | 0.7 | raised to 25, and class 684 with it (queue q3; the transpose of 685 is class 684, so no larger group) |

- *Class 677 is raised to 25.* No leaf has a completion, and none ran over the time limit of 3,600 s. The class is
  equal to its transpose, so the search ran under the group of order 2 (6,358 jobs for 11,979). `leafcheck` used
  17.3 of the 99.1 CPU-hours; the GPU tested 16,758,728,474 nodes below the roots (16,449,137,664 dead, 186,488 not
  decided) in 3.99 hours.
- *The cost is that of plane 658 for a plane 1.66 times its size.* The indicator of `runs/est/plane_sizes.txt` is
  1.66 for class 677. Plane 658 had 3.68e10 nodes and 2,068,983,806 leaves without the transposition; class 677 has
  3.72e10 nodes with it. Two of the 6,358 jobs hold 41% of the nodes and 49% of the leaves.
- *Class 683 is raised to 25* (14:35 to 20:44). No leaf has a completion, and none ran over the time limit. The class
  is equal to its transpose (4,987 jobs for 8,196), and its largest label cap is 4, so the search is
  `lp/lineenum9m4f`. `leafcheck` used 16.2 of the 79.4 CPU-hours; the GPU tested 16,418,303,668 nodes below the roots
  (16,094,543,146 dead, 1,182,532 not decided) in 3.74 hours. 4,980 of the jobs were done after 1.85 hours; the other
  seven took 4.3 hours more, shared among the 12 threads. Six jobs hold 79% of the nodes and 85% of the leaves.
- *The indicator is off by a factor of 1.5 between the two raises.* The first estimate, from class 677 alone, was
  about 42 hours for the other 24 raises, and 3.6 hours for class 683 (indicator 0.81); class 683 took 6.15. For a
  unit of the indicator, class 677 has 2.24e10 nodes and class 683 has 3.42e10.
- *The rest of the queue.* The indicators of the other 23 raises add up to 7.4: 5.5 for the 16 classes equal to
  their transposes and 1.9 for the 7 others. With 2.24e10 to 3.42e10 nodes for a unit for the 16, the 3.68e10 nodes
  of plane 658 (measured without the transposition) for the 7, and 1.33e6 nodes a second, the 23 raises take 40 to
  54 hours more. This is rough: the indicator counts nodes at depth 5, and the jobs differ by orders of magnitude.
- *Where the time of a raise goes* (the counters at the end of `search.log`). The search takes 81.8 of the 99.1
  CPU-hours of class 677 and 63.2 of the 79.4 of class 683; `leafcheck` takes the rest. For one leaf that is 135 and
  108 microseconds of search, 28 of `leafcheck` and 6.5 of the GPU. The search counts 17.1 and 13.2 nodes for a leaf
  and solves 10.4 and 8.0 warm LPs for a leaf, with 9.7 dual pivots a call. 76% and 73% of the LPs prune their
  child; 8.3e9 and 6.1e9 children are kept without an LP. By depth (d placed terms, 24 - d open slots): the tree is
  widest at depth 19 (class 677, 5.9e9 nodes) and 20 (class 683, 4.7e9) and has 2.0e9 to 2.2e9 nodes at each depth
  from 22 on. 76% and 85% of the LPs are at depth 17 and deeper, and 44% and 58% at depth 19 and deeper. The LPs at
  depth 23 (2.0e8 and 2.8e8) prune nothing, and those at depth 22 (4.1e8 and 5.8e8) prune 20% and 23%. The GPU is
  busy for 54% and 61% of the time of a raise. While only the last five to seven jobs of class 683 ran, shared
  among the 12 threads, the leaves came as fast as on average (about 100,000 a second).
- *A second indicator does not agree with the first.* `runs/est/plane_sizes.txt` also has the complete searches at
  L = 23. Relative to plane 658 their leaf counts are 31 for class 619, 5.3 for class 654, 5.2 for class 613, 3.4
  for class 667 and 2.1 for class 673, where the depth-5 indicators of these classes are 0.48, 0.25, 0.24, 0.17 and
  0.59. On the three raises that are measured the two indicators agree within a factor of 2: the leaves at L = 24
  for one leaf at L = 23 are 1.18e7 for plane 658, 7.1e6 for class 677 and 1.22e7 for class 683 (the last two with
  the transposition). If the raise of class 619 follows its leaf count at L = 23, it has 4e10 to 7e10 leaves and
  takes 100 to 200 hours alone; if it follows the depth-5 indicator, it takes 2 to 4 hours.
- *Sampled estimates decide it: class 619 is of the size of the classes 683 and 677*
  (`runs/est/est_strat_planes_2026-12-22.txt`; `exp/est_strat.py` with the options that gave 1.35e10 nodes for the
  3.68e10 of plane 658, on 3 threads beside the queue, 10 to 21 minutes a class). Class 619: 5.0e10 nodes and 3.3e9
  leaves. The same estimate gives 4.7e10 nodes for class 683, whose raise has 2.77e10, and 2.4e10 for class 677,
  whose raise has 3.72e10. So on the three raises that are known the estimator is within a factor of 3 either way
  (true count over estimate: 0.59, 1.56 and 2.73), and class 619 has 2.9e10 to 1.4e11 nodes: 6 to 28 hours. The leaf
  count at L = 23 is no guide to the size at L = 24, and the depth-5 indicator is too low for this class by 2 to 12
  times.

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

**Where the route stands.** Done: the planes 658 and 672, 677 and 683. Running: the other 23 raises of the queue,
for 30 planes. Then the two point searches at L = 26, with the bounds that are proved by then.

## The night of 2026-12-22: class 679 and a leaf over the time limit, a plane search with a third less CPU time, new tools for the queue (2026-12-22 and 23)

Greg (2026-12-22, 23:15): "I'll be back in the morning. Do anything you can to speed up the run overnight."

**Class 679 is raised to 25, with one leaf decided apart.** The raise ran from 20:44 to 00:21 (3.61 hours, 41.3
CPU-hours, 1.8 GPU-hours): 4,823 jobs, 13,817,089,070 nodes, 1,009,044,933 leaves. Of the leaves, 680,059,353 were
refuted at the root and 328,985,579 by the completion search, and none has a completion. One leaf ran over the limit
of 3,600 s of leaf time, so the result line of the raise says OPEN, not RAISED. It is the first such leaf in 7.3
billion.

- *The leaf.* Its first factors are `1 2 2 3 3 4 5 7 18 18 20 21 23 32 39 48 53 54 128 133 134 144 151 162`. The root
  of its completion search has 2,730 children. Of these, 91 have about 1.6 million children each, and almost all of
  those are dead at once. So the tree is wide and flat: 2.0e8 nodes at depth 2, nothing to expand below.
- *The program.* `exp/oneleaf.rs` runs the completion search of `csolve --pairsym` on one leaf with many threads. A
  piece is the search below one node. A piece that passes a budget of nodes is given up; its node is expanded and its
  children become pieces. A record of the finished subtrees lets a run stop and go on. The node count of a leaf is
  that of `csolve`. For this, `ccore.rs` takes paths of any length (three lines).
- *Its tests.* On the 22,499 hard sample leaves of class 658, every verdict and every node count equals the record of
  `csolve --pairsym` (478,624 nodes), with budgets of 1, 3, 50 and 200,000 nodes a piece. It finds the completions
  of 12 leaves that have one. A run from half of its record, with the last line cut off, gives the same count.
- *The verdict.* The leaf has no completion: 295,821,272 nodes, 24.6 minutes on 4 threads beside the queue.
  The leaf checker of the queue (its frozen binary), on the CPU alone with a long limit, gives the same verdict
  with the same node count in 84 minutes on one thread.
- The record is `runs/gate/open_leaf_c679.txt`. The queue is not held up by such a leaf: the raise ends as OPEN and
  the next one starts.

**The estimates of the evening: class 619 and the twelve small raises stay in the queue.** The sampled estimates
(`runs/est/whatif_points_2026-12-22.txt`, the evening part) are for the point searches at L = 26.

| planes taken at 25 | point 707 | point 708 |
|---|---|---|
| all 34 | 3.9e8 nodes | 1.9e8 nodes |
| the 18 of the first 14 raises | 4.5e8 | 3.5e8 |
| those 18 without class 619 | 2.3e10 | 5.0e8 |

- Without class 619, point 707 comes out 50 times as large. The exact part of the estimate is 1.4 to 1.5 times as
  large; the rest rests on a few sampled jobs, so the true factor may be 5 or 50. The raise of class 619 costs 6 to
  28 hours (the section before), and a point search 5 times as large costs more.
- With only the 18 planes, the exact first level has 2.3 times (point 707) and 1.8 times (point 708) the jobs over
  the budget. The twelve small raises cost 10 to 13 hours, and the estimates show no gain from leaving them out.

**The plane search takes 31 to 43% less CPU time on the deep part of a raise** (`lp/lineenum9vrf.cc`,
`lp/packlp_warm.h`, `run_plane4.sh`; record `runs/gate/search_speed_2026-12-23.txt`). By the sampled estimate of
class 683, 94% of the nodes of a raise are below nodes at the depths 9 to 13. The benchmark is those sub-jobs: 1,636
at depth 13 (4,588,476 nodes, 592,101 leaves) and 2,000 at depth 11. The measure is the CPU cycles of one thread.

- *The profile is flat.* After the work of 2026-12-21 no routine has more than a quarter of the time. The gains came
  from loops with a branch that the processor cannot predict, and from work that was done twice.
- *The changes.* Each keeps the nodes and the leaves of every job.
  1. The check of every leaf, a recount of all rows, runs from the row masks. Tomar's check still decides every leaf
     that the fast recount does not accept (none so far).
  2. At the last open slot every allowed label that keeps the sequence canonical is a leaf. The node needs no
     lookahead and no LP, and a leaf needs no update of the row counts.
  3. The need of a row comes from its need at the parent, in both lookahead routines, and one pass computes the needs
     and keeps the active rows.
  4. The slack bytes are written 16 rows at a time when no row of the block binds.
  5. The second lookahead routine (`post`) takes whole blocks of 16 rows: 9% of the cycles.
  6. The row counts are bytes, and a label's rows are a 0/1 vector: an update is 173 vector steps for 2,761 rows.
  7. The ratio test of the dual simplex has no branch on the data, with the same arithmetic and the same choice: 5%.
- *The LP bound stops four levels above the leaves* (`LPBACK`, default 4 for a plane IP). With one to three open
  slots the lookahead ends most dead nodes, and an LP there costs more than it saves. The nodes grow by 1 to 2%.

| benchmark | build | LP to depth | nodes | CPU cycles | against the build of the queue q1 |
|---|---|---|---|---|---|
| depth 13 | q1 | 23 | 4,588,476 | 1.025e11 | |
| depth 13 | new | 23 | 4,588,476 | 6.71e10 | 34.6% less |
| depth 13 | new | 20 | 4,686,381 | 5.84e10 | 43.1% less |
| depth 11 | q1 | 23 | 9,119,067 | 2.713e11 | |
| depth 11 | new | 23 | 9,119,067 | 1.865e11 | 31.3% less |
| depth 11 | new | 20 | 9,231,767 | 1.722e11 | 36.5% less |
| 189 small jobs from depth 3 | new | 20 | 1,035,974 | 3.05e10 | 22.6% less (q1: 3.94e10) |

- *Two tries were slower and are taken out:* the separation pass with the rows of small room first (most rows have
  small room), and the same pass with popcounts as bytes.
- *The gates* (part 3 of the record). On one thread, with the LP bound to depth 23, the new build has the leaf lines
  and the nodes and leaves of every job of the build of q1, on three sets of jobs of the classes 658 and 683. With
  the LP bound to depth 20 the leaf lines are the same, also on 6 threads with work sharing and on the 14 jobs with
  4.5 million leaves. Builds with cross-checks compared the new steps with the old ones at every node: 134 million
  blocks of `post`, every need, every leaf. `test_plane4.sh` passes with the new tools (kills, a clean stop, a late
  checker). `lineenum9m4f` has the leaves of Tomar's `lineenum9m4` on the 12 sub-problems. After hard stops every
  recorded job has all its leaves. The four-word build for the point searches has the nodes and leaves of every job
  on the point benchmark (only the changes 2 and 7 apply to it).
- *What a raise should gain.* The leaf checks are as before (28 µs of CPU and 6.4 µs of GPU a leaf), so a raise
  should take about 30% less time. Class 682 will be the first measure. The GPU may then be the limit in the phases
  with most leaves.
- *What class 682 gained (measured, 2026-12-23 07:58).* The search used 5.60 µs of CPU a node, where the four raises
  with the tools of q1 used 7.91 to 8.37 (31% less than their mean). The wall time is 610 s for 1e9 nodes, where
  theirs is 711 to 942 (class 677, the raise most like it in size and in nodes a leaf: 711, so 14% less; their mean:
  818, so 25% less). The gain in wall time is smaller than the gain in CPU time because the GPU is now the limit in
  the jobs with most leaves: it was busy 70% of the elapsed time of class 682 (41% to 61% of the four raises before),
  and half of the leaves of this class go on to the completion search (19% to 42% before). In the last job, alone
  for 1.22 hours, the search ran on about 6 of its 12 threads: a sample at 07:07 has a third of the time of its
  threads in the wait for the lock of the leaf output, whose holder waits for the pipe, and the GPU at 93%. So the
  next gain must come from the leaf checks.

  | class | tools | search CPU a node | wall time for 1e9 nodes | nodes a leaf | leaves that go on | GPU busy | leafcheck CPU a leaf | GPU a leaf |
  |---|---|---|---|---|---|---|---|---|
  | 677 | q1 | 7.91 µs | 711 s | 17.1 | 41.8% | 54% | 28.5 µs | 6.58 µs |
  | 683 | q1 | 8.22 µs | 800 s | 13.2 | 37.6% | 61% | 27.7 µs | 6.40 µs |
  | 679 | q1 | 8.37 µs | 942 s | 13.7 | 32.6% | 49% | 32.9 µs | 6.37 µs |
  | 659 | q1 | 7.99 µs | 819 s | 16.7 | 18.9% | 41% | 24.1 µs | 5.54 µs |
  | 682 | new | 5.60 µs | 610 s | 16.3 | 50.6% | 70% | 31.5 µs | 6.91 µs |
  | 680 | new | 5.26 µs | 614 s | 12.8 | 36.6% | 72% | 25.1 µs | 5.62 µs |
  | 673 | new | 5.07 µs | 667 s | 14.5 | 36.6% | 66% | 33.3 µs | 6.40 µs |
  | 668 | new | 5.94 µs | 631 s | 17.0 | 23.6% | 55% | 30.6 µs | 5.92 µs |

**The queue.** `switch_queue.sh` starts a new queue when the running one ends at a stop mark.
- q1 ended after class 679 (00:21). q2 started 5 s later with the same tools.
- **Class 659 is raised to 25** in q2 (00:21 to 01:37, 1.26 hours, 14.5 CPU-hours; `runs/gate/plane_raises_q2.txt`):
  4,364 jobs, 5,549,515,174 nodes, 332,847,553 leaves, none with a completion and none over the time limit. The size
  indicator gave 0.66 of the nodes of plane 658 for it; it has 0.15.
- q3 has the new search and the new `run_plane4.sh` (`runs/raise4/q3/tools.sha256`). It started 5 s after the end of
  class 659 (01:37), with the other 21 classes in the same order: 682 680 673 668 619 657 687 678 685 681 654 613 669
  665 667 662 655 661 664 671 610.
- **Class 682 is raised to 25** in q3 (01:37 to 07:58, 6.34 hours, 78.3 CPU-hours, 4.4 GPU-hours;
  `runs/gate/plane_raises_q3.txt`): 3,567 jobs under the group of order 4, 37,424,172,199 nodes, 2,300,065,290
  leaves, 1,136,487,747 refuted at the root and the other 1,163,577,543 by the completion search, none with a
  completion and none over the time limit. The job with the first labels 1, 2, 3 is the largest of every raise so
  far; here it has 11,849,257,915 nodes (32%) and 938,930,744 leaves (41%).
- **Class 680 is raised to 25** in q3 (07:58 to 10:37, 2.66 hours, 31.3 CPU-hours, 1.9 GPU-hours): 3,260 jobs
  under the group of order 4, 15,599,000,440 nodes, 1,219,299,292 leaves, 772,847,559 refuted at the root and the
  other 446,451,733 by the completion search, none with a completion and none over the time limit. The size
  indicator below gave 1.88e10 nodes and 3.2 hours for it.
- **Class 673 is raised to 25, and class 660 with it** (q3, 10:37 to 15:52, 5.26 hours, 58.0 CPU-hours, 3.5
  GPU-hours): 5,286 jobs, 28,370,240,935 nodes, 1,957,272,346 leaves, 1,241,389,598 refuted at the root and the other
  715,882,748 by the completion search, none with a completion and none over the time limit. It is the first raise of
  the queue for a class that is not equal to its transpose: its ratio to the nodes at L = 23 is 162,900 (plane 658:
  272,000), where the estimate took twice the mean of the classes equal to their transposes (203,800), so it gave
  3.55e10 nodes and 6 hours. The wall time for 1e9 nodes is 667 s: benchmark runs and gates of the point-search work
  took one to six cores for parts of these hours.

**A better size indicator.** The nodes of the complete search at L = 23 (`runs/est/plane_sizes.txt`, without the
transposition) predict the nodes of the raise at L = 24 (with it) within a factor of 1.5 on the five raises of classes
equal to their transposes: the ratio is 152,600 (677), 101,100 (683), 90,400 (679), 72,100 (659) and 108,300 (682);
class 680, raised after this was written, has 86,900.
The nodes at depth 5 are off by a factor of up to 5 on the same raises. Plane 658 is not equal to its transpose
(class 672), so the transposition gives its search no larger group; its ratio is 272,000, the only one measured for
such a class. With the mean ratio of the five (104,900; twice it for a class that is not equal to its transpose) the
other 20 raises have about 3.9e11 nodes: class 619 about 1.2e11 (the sampled estimate of the evening gave 5.0e10),
class 678 4.5e10, the classes 673, 687 and 613 about 3e10 to 3.6e10 each. At the wall time of class 682 (610 s for
1e9 nodes) that is about 66 hours (45 to 96 with the spread of the ratio). No class with a group larger than 4 is
measured yet. After class 680, with the mean ratio of the six (101,900): the other 19 raises have about 3.6e11 nodes,
about 61 hours (43 to 92). The seven raises up to class 685 (673, 668, 619, 657, 687, 678, 685) have about 2.5e11 of
them, about 42 hours; the twelve raises after class 685 about 1.1e11, about 19 hours.

**Where the route stands** (2026-12-24, 03:40). Done: the planes 658 and 672, 677, 683, 679, 659, 682, 680, 673 and
660, 668, 657, 687 and 686, 678, and 685 and 684 (17 of the 18 planes that the point searches will have; class 668:
15:52 to 16:40, 2,942 jobs, 4,531,290,168 nodes, 266,866,862 leaves; class 657: 16:47 to 17:30, 2,201 jobs,
3,700,402,373 nodes, 247,055,483 leaves; class 687: 17:30 to 22:00, 4,425 jobs, 26,393,275,179 nodes, 1,702,149,209
leaves, one job with half of the nodes, and the size indicator 28% high (3.37e10 nodes); class 678: 22:00 to 02:17
on 2026-12-24, 2,228 jobs under the group of order 6, 24,806,326,819 nodes, 1,886,616,154 leaves, two jobs with two
thirds of the nodes, and the size indicator 78% high (4.42e10 nodes; the first raise measured under a group larger
than 4); class 685: 02:17 to 03:30, 4,175 jobs, 7,053,578,430 nodes, 400,459,304 leaves, and the size indicator 32%
low (4.80e9 nodes); none with a completion, none over the time limit). The queue q3 ended at 03:30:32 at the end of
its list. Class 619 started by itself at 03:30:54 (queue q4, started by `runs/raise4/start_q4.sh`: the leaf checks with
the rule for equal first factors and 12 threads) and was stopped by hand at 04:25; it runs again since 04:50:47
with a stronger IP (queue q6; the paragraph "Class 619 again" below). Then the two point searches at L = 26 (queue
pt); the two paragraphs after this one and the section "Class 619 and the rule for equal first factors".

**The queue ends after class 685** (Greg, 2026-12-23 11:53, on the question "Should the queue stop after class 685 so
that the point searches start with the 18 planes raised by then?": "yes"). The twelve raises after class 685 (681
654 613 669 665 667 662 655 661 664 671 610, about 19 hours by the size indicator) do not run now: with only the 18
planes of plane 658 and of the first 13 raises (658 672 677 683 679 659 682 680 673 660 668 619 657 687 686 678 685
684) the sampled estimates of 2026-12-22 give point searches 1.2 and 1.8 times as large as with all 34, about 2
hours more with the faster point search. If the point searches come out far larger than that, they stop and the
twelve raises run after all. `stop_queue_after.sh` (new) sets the stop mark of a queue as soon as a given raise has
started; a copy of it waits for the start of class 685 in q3 since 11:55. `start_points_after.sh` (new) waits for
the end of q3 at that mark, checks that each of the 13 raises of the list has the result "RAISED to 25" (a raise with
leaves over the time limit counts when the file `open_decided.txt` in its folder says that they have no completion;
without that file the script goes on with a warning; any other result stops it), and starts
`QL=26 GPU=0 ASSUME=658,677,683,679,659,682,680,673,668,619,657,687,678,685 raise_queue.sh pt 12 707 708`: the two
point searches at L = 26 one after the other, with the tools of commit e0ffe1e frozen in `runs/raise4/pt/tools`.
Tests of both scripts on fake queues, of a point search through `raise_queue.sh` (point 707 at L = 25: one leaf,
raised to 26) and of the folder of point 707 at L = 26 with these planes (the IP is byte for byte the what-if IP
of 2026-12-22 with the 18 planes; 2,213 jobs; a stopped search goes on from its finished jobs):
`runs/gate/point_start_tests_2026-12-23.txt`.

**Since the evening of 2026-12-23** the order is another one. Class 619 started at 16:40 and was stopped by hand at
16:46 (its leaf checks, see the section on it), and q3 went on at 16:47 with the list 657 687 678 685, which ends
at class 685 by itself: no stop mark is needed, and the two copies of the scripts above ended with the first q3.
Two copies of scripts wait now (`runs/raise4/start_q4.sh` and `start_points.sh`, since 17:49):
`start_queue_after.sh` (new) waits for the end of q3, however it ends, and starts
`CTH=12 raise_queue.sh q4 12 619` (class 619 from its first job, with the tools frozen in `runs/raise4/q4/tools`:
the leaf checks with `--gauge` and 12 threads); `start_points_after.sh`, with `WAITSTART=1`, waits for q4 to start
and to end, makes the same checks of the 14 raises, and starts the same point searches. It now also takes a queue
that ended at the end of its list after a raise with rc 0. The point tools (`runs/raise4/pt/tools`) have the search
programs of the second round of the point-search work, and since 17:45 the `leafcheck` and `run_plane4.sh` of the
evening (the correction for terms with more than 64 tight functionals; `--gauge` stays off for the points).
Tests of the new script and of the changed one on fake queues, and of both frozen tool sets:
`runs/gate/gauge_rule_2026-12-23.txt`, parts j and k. At 22:14 the waiting copy of `start_points_after.sh` was
started again with `CTH=12`: the point searches check their leaves on the CPU alone, their leaf checks took 1 to 44%
of the CPU time of the search in the runs so far, and a leaf-rich job with 12 search threads wants more than 6
checker threads. The frozen point checker gives the counts of the point benchmark with 12 threads, and
`exp/oneleaf`, the program for a leaf over the time limit, has the node count of `csolve` on the slowest point leaf
met so far (52,249,798 nodes: 817 s on one thread on 2026-12-22, 193 s on 4 threads now):
`runs/gate/point_start_tests_2026-12-23.txt`, the last part. With the leaf checks the two point searches should take
4 to 5 hours on this machine (2 to 12).

**Files.** `exp/oneleaf.rs` (new), `ccore.rs` (paths of any length), `lp/lineenum9vrf.cc`, `lp/packlp_warm.h`,
`lp/mk_m4f.py` (one more replacement), `run_plane4.sh` (`LPBACK`), `switch_queue.sh` (new),
`lp/bench/sub683.sh` and `lp/bench/sub683_d13.txt` (the benchmark of the deep sub-jobs), `runs/gate/open_leaf_c679.txt`,
`runs/gate/search_speed_2026-12-23.txt`, `runs/gate/plane_raises_q1.txt` (with class 679), `runs/gate/plane_raises_q2.txt`, `runs/gate/plane_raises_q3.txt`, `runs/est/whatif_points_2026-12-22.txt` (the evening part), `runs/est/est_strat_planes_2026-12-22.txt`.

## The point search 1.9 times as fast (lp/lineenum9vrf.cc with -DNW=4, lp/packlp_warm.h, run_plane4.sh; 2026-12-23, morning)

The two point searches at L = 26 come after the queue of plane raises. A node of a point search cost about 0.7 ms of
CPU on the benchmark, against 5.6 µs in the plane search: the IP of a point has 255 labels and 416,943 rows, and the
separation pass of every LP round, the lookahead and the counts of a label's rows all go over those rows. The plane
search has had its speed work; this is the same work for the point search. Record:
`runs/gate/point_speed_2026-12-23.txt`.

**What changed.**
1. *The separation pass by bit planes* (`SEPT=1`, `State::sepScanBits`). The pass by rows computes for every row the
   number of its labels in the support of the LP point and compares it with the room of the row, then a second bound
   in halves, then the exact sum. As the second bound alone decides, the test is: (the sum over the labels of the row
   of ceil(2x), by the thresholds of the pass) + 2 count > 2 cap. Here the rows are the bits of one bitmap a label.
   For 64 rows at a time the pass adds up the left side in binary, one word a digit: the bitmap of a label enters at
   the digits of its weight, the counts enter one digit up (planes of the counts, kept by depth and built from the
   parent's with the bitmap of the label that was added), and three words of a digit make one word of the digit and
   one of the next. A comparison by digits with twice the caps gives the bits of the rows that go on to their exact
   sum. These are the rows of the pass by rows, and they come in its order, so the search is the same search.
2. *The lookahead in one pass* (`WIDEX`, default on in a build of more than one word). The active rows are kept by
   depth with their masks and needs, the needs come from the parent's, and the slack bytes are written 16 rows at a
   time: the code of the build of one word of the night before, for masks of four words. The same search.
3. *Fewer rows from the parent* (`WTAU=0.1`, was 0.5). A child keeps the rows of its parent's LP with a slack of at
   most 0.1. The LPs are smaller and need a few more rounds, which are now cheap.
4. *The leaving row by Devex weights* (`WDEVEX=1`, `lp/packlp_warm.h`): the row with the largest violation squared
   over its weight. About 30% fewer pivots (140 to 85 a call on the benchmark at L = 26, with 3 too).
5. *More rows a round* (`SEPSTOP=40` and `--lpadd 40`, were 20 and 20).

The changes 3 to 5 give the LPs other paths: other duals, so other fixings and a few percent other nodes; the leaves
are the same, as every prune still passes the exact check of its dual. `run_plane4.sh` sets 1, 3, 4 and 5 for a point
IP. A plane IP runs as before.

**The gain** (one thread beside the queue; cycles of the process):

| benchmark | before | the new build, new parts off | + bit planes | + lookahead | + 3, 4, 5 | gain |
|---|---|---|---|---|---|---|
| 33 jobs of point 707 at L = 26, 17 planes one higher | 87.9e9 | 83.3e9 | 66.6e9 | 61.6e9 | 45.4e9 | 1.94 |
| 56 jobs of point 707 at L = 25, Tomar's table | 302.0e9 | 301.3e9 | 253.4e9 | 246.0e9 | 161.2e9 | 1.87 |

The whole search of point 707 at L = 25 through `run_plane4.sh` (a known result: one leaf, raised to 26) takes 355
CPU-seconds, where it took 628: 574 jobs, 497,424 nodes (524,544 before), the one leaf with its 14 nodes of the
completion search.

**The gates.**
- The new build with the new parts off has the nodes and leaves of every job, the LP counts and the leaf lines of the
  build installed in the night, on both benchmarks. So do `SEPT=1` against `SEPT=0` and `WIDEX=1` against `WIDEX=0`.
- The final settings have the leaf lines of the old build on both benchmarks (116 and 0 leaves). A build with
  `-DCHECKNEED` (every need of the lookahead against the counts) has no mismatch and the same search.
- `lp/lpb/test_warm2` (random chains against cold solves) passes with `WDEVEX=1`: 25,620 comparisons, no other
  optimum, no wrong early stop.
- The builds of one word (`lineenum9vrf`, `lineenum9m4f`) have the nodes and leaves of every job and the LP counts
  of the builds of the queue q3 on the three plane benchmarks, and the leaves of Tomar's search on 6 threads with
  work sharing. `test_plane4.sh` passes. `lp/mk_m4f.py` leaves the code for more than one word out of its check of
  the lines that keep three masks.

**Tried and not kept.**
- *A list of live rows a node.* A row is live at a node when the labels that the node allows can still put more
  units on it than its room; only such a row can be violated below the node. With complete passes the search is the
  same search, and it is no faster: a list has 209,000 of the 417,000 rows on average, because a node allows far
  more labels than its children with high labels do, and a list for every kept node costs what it saves.
- *The Devex rule and the smaller `WTAU` in the plane search:* no gain (5.62e10 to 5.70e10 cycles on
  `lp/bench/sub683.sh` for every variant). The LPs of a plane are small (13.5 pivots a call).
- A prefetch of the next chunk's bitmaps: 1%, inside the noise.

**Where the time goes now** (samples of the benchmark at L = 26): the separation 28% (two thirds of it the sums by
digit, one third the exact sums), the dual simplex 21%, the 33 cold root LPs of the benchmark 18% (about 5% in a whole
search), the lookahead 15%, `add()` 7%.

**What the point searches should cost.** With all 34 planes at 25 the sampled estimates of 2026-12-22 gave 3.9e8 nodes
for point 707 and 1.9e8 for point 708 (within a factor of 3). At the cost of the benchmark (0.36 ms of CPU a node,
where it was 0.74) that is about 58 CPU-hours, about 5 hours on 12 threads, where it was about 10.

**Files.** `lp/lineenum9vrf.cc` (`sepScanBits`, `cntPlanes`, the lookahead for NW > 1), `lp/packlp_warm.h`
(`WDEVEX`), `lp/mk_m4f.py` (its check), `run_plane4.sh` (the settings of a point IP),
`runs/gate/point_speed_2026-12-23.txt`.

### The second round (2026-12-23, midday): 1.8 to 2 times as fast again

Greg (12:35): "Let's to the point-search speed work." The benchmarks of the morning are small jobs with 17 planes.
Two new ones are whole jobs of the real searches, with the 18 planes that the point searches will have: benchmark B,
four jobs of point 707 (152,859 nodes, 642 leaves), and benchmark C, two jobs of point 708 (191,740 nodes). On B the
separation pass was still half of the time: 177,112 passes for 124,542 LP calls, most of them complete passes over
the 416,943 rows that find a few violated rows. The lookahead took 16% and add() 11%.

6. *The rows that were violated last* (`HOTX=1024`). A warm LP looks first at a ring of the 1,024 different rows that
   entered LPs at its depth last, and at the rows that the child dropped from its parent's dictionary for their
   slack. Siblings and cousins violate the same rows, so 80% of the looks find a violated row, and the pass over all
   rows runs only in a round in which the ring has none: 33,642 passes where there were 177,112. A node is still kept
   only after a pass over all rows that finds nothing.
7. *A smaller lookahead* (`--look 8`). The lookahead read 10,394 active rows at every node and rejected 1,699 of
   150,916 children. With the 256 rows of the two largest kinds, and without the 10,795 rows of the kind below, the
   search has 0.5% more nodes and takes 23% less time.
8. *The counts of the rows as bit planes* (`PLANEX=1`). A label of a point IP is in 29,211 rows, and add() and undo()
   changed a byte for each. Now the counts are five words of binary digits for every 64 rows; add() and undo() add
   and subtract the bitmap of the label in place, and a row whose count reaches its cap is found by a comparison with
   the planes of the caps. Every reader takes a count through `cntOf`. The same search.

| benchmark (cycles) | commit e0ffe1e | now | gain |
|---|---|---|---|
| B: four whole jobs of point 707, L = 26, the 18 planes | 152.5e9 | 83.7e9 | 1.82 |
| C: two whole jobs of point 708, L = 26, the 18 planes | 192.5e9 | 94.8e9 | 2.03 |
| 33 jobs of point 707, L = 26, 17 planes | 44.7e9 | 30.7e9 | 1.45 |
| 56 jobs of point 707, L = 25, Tomar's table | 167.5e9 | 127.8e9 | 1.31 |

The whole search of point 707 at L = 25 takes 232 CPU-seconds (355 after the first round, 628 before it): 589 jobs
(the smaller lookahead gives 15 more nodes at depth 3), 499,972 nodes, the one leaf.

*Gates* (parts 7 of the record). The new build with the new parts off has the nodes and leaves of every job and the
LP counts of the build of commit e0ffe1e on the three job sets, and so has `PLANEX=1` against `PLANEX=0`. The final
settings have the leaf lines of that build on the three sets (116, 0 and 642 leaves) and on B with 4 threads and work
sharing. A build with `-DCHECKCNT` and `-DCHECKNEED` (the byte counts kept beside the planes and compared at every
read and after every add) has no mismatch. The builds of one word have the nodes, leaves and LP counts of the builds
of the queue q3 on the three plane benchmarks; `test_plane4.sh` and `lp/bench/m4f_tests.sh` pass.

*A gate that passed on stale files.* The second run of the script that compares the one-word builds found the state
files of its first run. The search resumed with every job done and did nothing; one check failed and one passed. The
script now deletes its files first and takes a comparison only when both runs are fresh.

*Tried and not kept:* a bound-flipping ratio test (it would replace 8.6% of the pivots), more sibling duals, and two
shortcuts in the checks of single rows.

*Where the time of B goes now:* the dual simplex 35%, the pass over all rows 30%, the look at the ring 11%, the count
planes 10%.

*What the point searches should cost now.* A node costs 0.17 ms of CPU on B and 0.15 ms on C. With the 18 planes the
sampled estimates of 2026-12-22 give 4.5e8 nodes for point 707 and 3.5e8 for point 708 (within a factor of 3): about
35 CPU-hours for the two searches and a few more for the leaf checks of point 707, so about 3.5 hours on 12 threads.

## Class 619 and the rule for equal first factors (ccore.rs `--gauge`; 2026-12-23, evening)

**What happened.** The raise of class 619 started at 16:40 as the tenth of the queue. Within four minutes `leafcheck`
fell from 37,000 leaves a second to under 1,000, with all its 6 threads busy and the GPU 82 to 89% busy, and the 12
search threads waited at the full pipe. It was stopped by hand at 16:46 (222 of 3,362 jobs recorded, no completion),
and the queue went on with the other four raises. Measurements and gates: `runs/gate/gauge_rule_2026-12-23.txt`.

**Why class 619 is different.** Its costly leaves have a first factor that occurs 3 or 4 times (the label cap of this
class is 4): 500 to 2,700 nodes of the completion search a leaf and 5 to 25 ms on the CPU, where a leaf with first
factors that occur at most twice has 20 to 30 nodes. The cost is not at the two levels that the GPU tests: the
costliest sample leaf has one child at the root, 28 and 168 children at the next two depths (a pair of equal first
factors), and then 84 nodes with 4,587 children each, nearly all dead at once. The search writes such leaves fast: the
first job (prefix 2,2,2) wrote 2.36 million in 40 s on one thread, and by a sampled estimate it has 4.4e8 leaves in
all, with about 29 CPU-hours of leaf checks on the CPU alone. For the class the same kind of estimate gives about 91
CPU-hours of leaf checks on the CPU alone (98 us a leaf; class 658: 13.6 us). The sampled size estimate of 2026-12-22
counted nodes and leaves, not leaf checks, so it did not show this.

**The rule (`--gauge`).** The k terms with one first factor a enter every equation of the completion search only
through the matrix M = sum b_i c_i^T. When T mod S has no decomposition with fewer terms than the leaf, M has rank k
in every completion: a lower rank would give a shorter decomposition. Then the pairs (B, C) with B C^T = M are exactly
the (B G, C G^-T) with G in GL_k, and exactly one of them has the b_i, taken in the order of the terms, as the reduced
echelon basis of their span: the leading bits of the b_i increase with the term, and no b_i has the leading bit of
another. The search keeps only that one. For a term this gives bits that its b must not have (equations of the
linear system of b) and the places that the leading bit of b may take. Tomar's order of the pairs of equal first
factors leaves k! of the |GL_k| pairs out; this rule leaves all but one out (|GL_2| / 2! = 3, |GL_3| / 3! = 28,
|GL_4| / 4! = 840 pairs for one), and it implies his order. It goes with the root rule and with `--pairsym` as his
order does: those act on a term whose first factor occurs once, and only when no group is partly assigned.

**Its premise.** A raise of a class from its proved bound L searches leaves of L terms, so no decomposition with
fewer terms exists and the rule holds. Without that premise the rule can lose a completion (one in which a group has
lower rank), so it is an option: `csolve --gauge`, `leafcheck --gauge`, `exp/oneleaf --gauge`. `run_plane4.sh` sets
it (`GAUGE=1`) when `mkip.log` gives the class a seeded bound of at least L, and not for a point search unless
`GAUGE=1` is given (at L = 26 the premise would be Tomar's raise of both points to 26). The GPU keeps its test
without the rule: it ends no node that the rule keeps, and the CPU ends some nodes that the GPU passes on.

**The early test.** Most dead children of one node end at the same term. A node below the root now first updates the
functionals that the term without a candidate of the last dead node of its depth reads, and tests that term: half of
the updates and most of the counts go away for a dead node. The test is the one of the choice of the branching term,
so the tree is the same (the node counts of every leaf are equal).

**A correction.** The list of the candidate pairs of a term read tables of 64 entries with all tight functionals of
the term; the count before it leaves all but 64 out. With more than 64 the program stopped with an index error. A
quotient by a plane has 32 functionals a term, so no plane raise could meet this. The leaves of class 706 (a line)
do: the committed `csolve` stops on them. A point search (256 functionals a term) could have met it; the 642 leaves
of the point benchmark do not. The list now leaves the same functionals out as the count, which keeps every pair that
all functionals allow. The point tools of the queue have the corrected `leafcheck`.

**Measured.**

| leaves of class 619 | nodes | time | with the early test | with `--gauge`: nodes | time | both |
|---|---|---|---|---|---|---|
| 1,500 first leaves of job 0 | 3,165,234 | 36.1 s | 26.3 s | 965,743 | 10.9 s | 8.6 s (4.2 times as fast) |
| every 1,500th of 2.36 million of job 0 | 649,278 | 6.4 s | 4.8 s | 355,760 | 3.6 s | 2.9 s (2.2) |
| 6,000 sample leaves of level 5 | 203,022 | 2.8 s | 2.3 s | 213,810 | 2.7 s | 2.5 s (1.1) |
| 3,000 sample leaves of level 4 | 21,500 | 0.3 s | 0.2 s | 21,840 | 0.3 s | 0.3 s (1.1) |

(`csolve --pairsym`, summed leaf times on 3 threads beside the queue.) By the pattern of the largest multiplicities
the nodes a leaf go from 2,709 to 861 for (4,2,2), from 624 to 121 for (4,3,2), from 500 to 273 for (3,2,2), and stay
at 32 for (2,2,1). Through `leafcheck` with the GPU, on 42,784 leaves (the first 6,000 of job 0, every 400th of 2.36
million, and the samples of two levels): 57.8 CPU-seconds with the committed program, 42.1 with the early test, 17.4
with `--gauge` too (7,094,989 nodes before, 3,354,238 with the rule; 19,843 leaves passed on and refuted in each).
On the 22,499 hard leaves of class 658, where first factors are seldom equal, the rule changes nothing (478,624
nodes without, 480,326 with). On targets with a planted decomposition (below) it has 50 to 120 times fewer nodes.

**Gates.** (1) Without `--gauge` every leaf has the verdict and the node count of the committed `csolve`: the 22,499
hard leaves of class 658 with `--pairsym` and without (30,005,948 nodes, Tomar's tree), and 12,000 leaves of class
619. (2) With `--gauge` every leaf of both sets is refuted. (3) The 1,000 leaves with a known completion of
2026-12-20 (`exp/gen_sat.py`, five classes, first factors that occur up to 7 times), `--pairsym --gauge`, 10 s a
leaf: 629 completed, 371 over the limit, none refuted; every completion passes its check. (4) `exp/planted_gauge.py`
(new): 1,500 random targets with a planted decomposition in groups of up to 6 equal first factors, whose completion
is unique up to the changes of basis inside the groups when the factors are generic, so that the run with `--gauge`
must find the one in reduced echelon form: it does in all 1,500 (one of them is over the node limit without the
rule). `exp/count_gauge.py` (new) counts all completions on 538 smaller planted targets with a test build: the
count without the rule equals the count with it times the product of |GL_k| / k! over the groups (3 to 2,520) in
every instance, so there the rule loses no class of completions and keeps exactly one of each. (5) `exp/oneleaf`
has the node counts of `csolve` with and without the rule; `leafcheck --gputest` with the rule has no node that is
dead on the GPU and not on the CPU; `test_plane4.sh` passes with a new case for `GAUGE=1`.

**What it means for the raise of class 619.** With the rule and the early test the leaf checks of the costly leaves
take 2 to 4 times less CPU time, and the raise gets 12 `leafcheck` threads (`CTH=12`), since its leaf checks are
limited by the CPU and not by the GPU. A rough estimate: 30 to 45 CPU-hours of leaf checks and about 70 of search, 8
to 12 hours for the raise. Class 619 has a known decomposition with 25 terms (`runs/ub`), so its rank is 24 or 25:
the raise can fail, with a leaf that has a completion. A walk of 30 minutes in the flip graph on 2 threads found no
decomposition with 24 terms.

**Class 619 again: the classes above it are raised first** (2026-12-24, 04:00 to 04:55; the record with every step
and check: `runs/gate/class619_ladder_2026-12-24.txt`). With the new leaf checks the raise of class 619 did not stall
as on 2026-12-23, but the leaf checks still held the search: in 54 minutes 57,899,578 leaves were checked (none with
a completion), 10,000 to 20,000 a second with 138 nodes of the completion search a leaf (class 678: 9), on all cores
and the GPU. With the 3.35e9 leaves of the sampled estimate that is 2 to 4 days, not the 8 to 12 hours that were
estimated before. The raise was stopped by hand at 04:25.

A row of the IP of a class S says that at most L - lb(W) terms have their first factor in a superspace W of S, where
lb(W) is a proved lower bound of the rank of T mod W. The IPs so far took every lb(W) from Tomar's table. For class
619 the 63 spaces S + <v> of dimension 4 (v a label) are in 38 classes with bounds 20 (class 369: one label, which
may occur 4 times), 21 (17 classes: 24 labels, 3 times) and 22 (20 classes: 38 labels, twice)
(`exp/supclasses.py`; `exp/above_classes.py` lists the classes of every dimension above a class). These classes can
be raised by the method of the plane raises at a small size. `sub_raise.sh C L` (new) makes one step: Tomar's
`mkipS9` for the class, his `lineenum9m8` (label caps up to 8) with a leaf file, and `leafcheck --gauge` on the file
(CPU alone: the GPU kernel is for 64 functionals); `exp/ladder_steps.sh` repeats steps while they end "RAISED", and
`exp/collect_raises.py` gives the bounds that the steps in a folder prove. Results: all 17 classes with bound 21 are
at 22 after a first step of seconds (two of them with 61,130 and 75,041 leaves in some minutes; one leaf over the
time limit was decided by `exp/oneleaf`), and 18 of the 20 classes with bound 22 and four of the first group are at
23: 35 classes of dimension 4 are raised, and three of dimension 5 from a first try (132 with 146, and 221).
Class 369 has rank exactly 20, class 413 exactly 22, and class 431 (with 456) exactly 22: a leaf of that length
has a checked completion. Second and third steps cost minutes or more (hundreds of thousands of leaves), and some
were not finished. Cross-checks: Tomar's own `tsolve334` on two steps, the pipeline of the plane raises
(`run_plane4.sh`, with the transposition) on seven, and the two searches of class 369 give the same 225 profiles
with a completion.

`run_plane4.sh` has the new option `RAISEX="class=bound,.."`: `mkipS9` gets these bounds (the classes of the
transposes too), the list is kept in `raisex.txt` and the result line names it. With the 38 classes the IP of class
619 has 41 labels that may occur once, 21 twice and one 4 times (before: 38 twice, 24 three times, one 4 times) and
2,598 jobs (3,362). The sampled estimate (`exp/est_strat.py`, the options of 2026-12-22) falls from 3.35e9 leaves to
1.55e9 with 13 classes raised and to 8.1e8 with 35; the queue q6 runs class 619 with all 38 since 04:50:47. (A queue
q5 with 35 classes ran from 04:38 to 04:41 and was stopped to take three more raises in.) At 06:54, after 2.06 hours,
q6 had checked 190,307,247 leaves, none with a completion and none over the time limit, with 1,378 of its 2,598 jobs
done: 10,000 to 72,000 leaves a second with 32 to 270 nodes of the completion search a leaf, and since 06:46 a
stretch of costly leaves (1,000 to 5,000 a second with 190 to 840 nodes a leaf), in which the search waits for the
leaf checks. The raise of class 619 then rests on these small raises of ours, each of which rests on Tomar's table
for the classes above it.

A second way for the leaves with the label of class 369 four times, as a cross-check (`exp/lift369.py`; the raise
does not use it): S + <2> is the representative of class 369, so in a decomposition with 24 terms of which four have
the label 2 the other 20 terms reduce to a decomposition of T mod (S + <2>) with 20 terms, and their labels modulo 2
are one of the 225 profiles. Only 17 leaves of class 619 reduce to one of them and keep every row; `leafcheck`
refutes the 17, with and without `--gauge`. Control: the search itself lists 516,525 leaves with the label four
times (13 classes raised, no symmetry group), and exactly these 17 reduce to one of the 225 profiles.

The classes of dimension 5 above class 369 were tried too (record, sections 7, 9 and 10), because nearly all of the
cost is in the leaves with the label 2 of class 369 two times or more. The 31 spaces S + <2, v> are 31 lines
{v, v + 2} of labels: five classes with bound 16 in the table (120, 125, 138, 139, 155), seven with bound 18 (132, 146,
149, 154, 158, 159, 161) and five with bound 20. Raise steps gave 19 for 132, 146, 149, 154, 158 and 159 and 20 for
161; the next steps did not end in 30 to 50 minutes. The five classes with bound 16 have rank exactly 16 (a leaf of
length 16 with a completion for 120, 125 and 138; 139 and 155 are the classes of the transposes of 120 and 138), so
their rows stay. The bounds found lower the caps of 19 rows of the IP of q6. On a spread sample (250 random nodes
three levels below the 12 open jobs with the label 2 two or three times: 17,730 leaves) these rows remove 9.5% of
the leaves with the label three times and none of the others, so q6 was not restarted. A bound of 20 on all seven
classes would remove 87% of the leaves of the sample with the label three times and 21% of those with it twice, with
81% of the nodes of the completion search, so their raises from 19 to 20 would shorten the raise if they can be done.
(A first version of this paragraph, in commit 97e1a97, said that no raise above class 369 can shorten the raise. It
rested on samples of the first 12 seconds of each job, where the smallest labels come first, and was wrong.)
A test that gave nothing: the terms of a leaf outside a superspace W must decompose T mod W, but for the costliest
leaves that smaller problem (18 to 21 terms) is not refuted more cheaply than the leaf itself.

**Class 619 paused, the point searches first (2026-12-24, 09:00; record, sections 11 and 12).** The raise of class
619 is far larger than estimated. Three runs of the sampled estimate give 8.1e8, 1.9e9 and 5.4e9 leaves, and since
06:46 the search waits for the leaf checks in pockets of costly leaves: 750 leaves a second with 2,700 nodes of the
completion search a leaf from 07:39 to 08:59, four fifths of the nodes on the CPU. With today's tools the raise needs
1 to 3 days in all, and about a tenth of it is done: 197.8 million leaves checked, none with a completion and none
over the time limit. Greg, 2026-12-24 08:53, on the question "Should I pause class 619, stop the waiting start
script, and start the two point searches (classes 707 and 708 at L = 26) now?": "yes". So the search of class 619 is
stopped with SIGSTOP since 08:59:16. No work is lost: its checker finishes the leaves that it has and then waits, and
the search continues on SIGCONT. The queue `pt` runs the point searches since 09:00:07 from the frozen tools of
2026-12-23: class 707, then class 708, with 12 search threads and 12 checker threads on the CPU and the 18 planes
taken at 25. Class 619 is one of the 18 and is not raised, so the results of the point searches hold only if its
raise ends with every leaf refuted (`runs/raise4/pt/CONDITIONAL.txt` on the machine of the run). Class 707 has 2,216
jobs; the dry run of 2026-12-23 had 2,213 from the same IP, because three nodes that it pruned are kept here, and
both lists are valid.

**If the raise of class 619 fails.** Nothing starts by itself after it. By the estimates of 2026-12-22 the point
search of class 708 hardly changes without class 619 (5.0e8 nodes for 3.5e8), and that of class 707 comes out 50
times as large (2.3e10 for 4.5e8; the true factor may be 5 or 50). Greg, 2026-12-23 22:22, on the question "If the
raise of class 619 finds a completion, should I start the point search of class 708 with the other 17 planes at once
and run a size estimate of point 707 without class 619 beside it?": "yes". The decision on point 707 is then his,
with a measured size.

**Tried and not kept.** A test of all children of a large node that share a third factor (from the column spaces of
the tight functionals and of those with slack 1): the dead children need both factors, because a functional with
slack 2 becomes tight when b is outside its column space and c outside its row space; the test removed 2% of them.

**Files.** `ccore.rs` (`set_gauge`, `gauge_of`, `lastdead`, the correction of `list`), `csolve.rs`, `leafcheck.rs`,
`exp/oneleaf.rs` (`--gauge`), `run_plane4.sh` (`GAUGE`), `test_plane4.sh` (case 1b), `exp/planted_gauge.py` and
`exp/count_gauge.py` (new),
`start_queue_after.sh` (new), `start_points_after.sh` (the end of a list, `WAITSTART`, `PTGAUGE`),
`exp/raise_record.sh` (a raise that did not finish has one line), `runs/gate/gauge_rule_2026-12-23.txt` (new),
`runs/gate/plane_raises_q3.txt` (with the classes 657 and 687).

## 2026-12-24: the leaves that limit the route, and the handoff to a larger machine

**The handoff.** `RUNBOOK.md` (new) is for an agent that runs the search on a new machine without this history: the
statement and its parts, the setup on Linux, the gates with their expected values, every step with its command and
the results of the Mac, and what is not tested yet. Greg plans the run on an AWS r8g.48xlarge (192 Graviton4 cores,
no GPU). New for it:

- `lcgpu_none.rs` and three places of `leafcheck.rs`: on a system without Apple's Metal (or with `--cfg nogpu`) the
  stand-in replaces `lcgpu.rs`, `--gpu` prints a line and every leaf is checked on the CPU; the peak memory is read
  in the unit of the system. A build with `--cfg nogpu` on the Mac gives the verdicts and node counts of the build
  with the GPU (1,514,678 nodes on the 64 leaves of `gate/monster_c619.a`, 297,683 on `gate/inst126_c619.a`).
- `lp/build_linux.sh`: the three search programs, `leafcheck`, `csolve`, `ip334` and `exp/oneleaf` on Linux. It ran
  in a Linux container on the Mac (below). A build of the search without its NEON paths (`-U__ARM_NEON`, as x86-64
  compiles it) gives the 78,165 leaves of the 60 benchmark jobs, 21% slower.
- `run_plane4.sh` sets the stack limit on Linux (the Mac build gives the search's threads 256 MB through the
  stand-in of `bits/stdc++.h`); `raise_queue.sh` takes `sha256sum` when `shasum` is missing.
- `gate/run_gates.sh` with its small inputs: nine tests with expected values (the ninth, test 8b, since the evening:
  the point search at L = 25 restarted in pieces), and with `FULL=1` the raise of class 659 as a test at full size.
  On the Mac without the GPU (6 + 6 threads) all pass
  (`runs/gate/handoff_2026-12-24.txt`), and in the Linux container too.
- `exp/split_jobs.sh SRC DST K`: the job list and state file of a new run folder in which every job that is not
  done is cut into its sub-jobs K levels deeper (`--roots` of the search; `--frontierfile` takes prefixes of any
  length). Test: 60 benchmark jobs of class 658, 30 taken as done; the 30 done jobs and the 4,560 sub-jobs of the
  other 30 give exactly the 78,165 leaves (sorted files equal). A restart then loses minutes, not the hours of the
  last large jobs, and a job list in small pieces is what many cores or several machines need.
- `SPLIT=K` of `run_plane4.sh` (18:30): at a resume the script calls `exp/split_jobs.sh` with the program and the
  options of its own search and exchanges the two lists in the raise's folder (the lists before the cut are kept;
  a mark file guards the exchange, because a state file read with the other job list would name wrong jobs as
  done). `raise_queue.sh` freezes `exp/split_jobs.sh` with the other tools. `test_plane4.sh` has it as case 6: 30
  of the 60 jobs, then `SPLIT=2` (4,590 jobs, of which 2,000 run), then `SPLIT=1` (12,958 jobs): every job once,
  48,484 + 16,013 + 13,668 = 78,165 leaves, raised; a folder with the mark is refused.
- `mopup_open.sh DIR CLASS THREADS [--gauge]`: decides the leaves over the time limit of a raise (the `ABORT` lines)
  with `exp/oneleaf`, one after another, and writes `open_decided.txt`. It ran beside the point search of class 707.
  A leaf whose job ran again after a hard stop has its `ABORT` line twice; it is decided and counted once.
- `exp/ladder619.sh`: proves again the 38 bounds that the raise of class 619 takes (tested on three classes).
- `exp/ladder_low.sh` with `gate/low_planes.txt`: proves again the 40 bounds of the low planes of the survey of
  2026-12-22 (tested on three classes), for a point search that takes them.
- `exp/tight_rows.py`: the full rows of a leaf by dimension, with the classes of their spaces.

**The Linux build, tested in a container (15:00 to 15:15).** A Linux image that was on the Mac already (Debian 12 on
aarch64: g++ 12.2, rustc 1.94.1, Python 3.11, mawk) ran without a network on a copy of the files of this commit and
of Tomar's sources (`gate/linux_test/run_in_container.sh`). No Linux build of the LP library was at hand, so the
programs were linked with a stand-in that ends the program at any LP call of HiGHS (`gate/linux_test/highs_stub.c`).

- The first run found a fault: the NEON loads and stores of `lp/lineenum9vrf.cc` did not compile with g++ on Linux,
  where `uint64_t` is `unsigned long` and not `unsigned long long`. Two macros with a cast correct it; on the Mac
  the old and the new source build the same three programs byte for byte.
- The second run: Tomar's `build.sh` builds his 12 programs, `lp/build_linux.sh` builds our 7, and
  `gate/run_gates.sh` (6 + 6 threads) passes all eight tests with the numbers of the Mac: 1,514,678 and 297,683
  nodes of the completion search, 2,309,384 nodes of `exp/oneleaf`, the IP of class 658 with the Mac's checksum (by
  his `mkipS9` built there), 78,165 and 4,515,614 leaves of the benchmark jobs, `test_plane4.sh` with its stops and
  restarts, class 640 raised to 24 with 247,623 leaves, and point 707 at L = 25 raised to 26 with one leaf.
- No gate needed an LP of HiGHS there (the point search at L = 25 needs one on the Mac; the LP is floating point,
  and the job list at depth 3 of class 658 has 8,920 jobs there for 8,860 and 8,768 on the Mac).
- (This list first said that Tomar's search programs solve every LP with HiGHS. That was wrong: like ours they take
  their own LP solver first and HiGHS when it gives up, or for every LP with the option `--highs`.)

**The same container with the real LP library (18:45 to 19:06; Greg, 18:42, on the download: "Yes to all").** The
wheel highspy 1.15.1 for Linux on aarch64 came from PyPI (Python 3.11, glibc 2.28 or later; its sha256 is the value
that PyPI lists; PyPI has such wheels for Python 3.9 to 3.14), and its file `highspy/libhighs.so.1` went into the
container (`runs/gate/handoff_2026-12-24.txt`, section 18, has the checksums and the counts).

- Tomar's `build.sh` and `lp/build_linux.sh` link it, and all nine gates pass with the Mac's counts: test 6 with its
  new case of the restart in pieces, and test 8b (the point search at L = 25 stopped after 300 of its 589 jobs, then
  `SPLIT=2`: 1,967 jobs, each once, the one leaf).
- Two classes of step A of the runbook (`exp/ladder619.sh` on the classes 132 and 221: his `mkipS9` and
  `lineenum9m8`, our `leafcheck`) give the Mac's results: 1 and 6 leaves, raised to 19 and 22.
- No LP of these runs went to HiGHS, so `gate/linux_test/highs_lp_test.sh` (new) gives every LP to it: our search on
  10 benchmark jobs of class 658 has the 23,430 leaves of the run with its own solver (sorted files equal; 50 s
  for 2 s), and his `lineenum9m8` the 6 leaves of class 221.
- Still new on the real machine: Amazon Linux 2023 with its own compilers and its Python 3.9, and more than 12
  threads.

**What the day showed: the searches are limited by rare, very large leaves.**

- *Class 619* (queue q6, paused at 08:59:16 after 4.1 hours by a stop signal to its search; the checker went on
  with what it had). 198,209,963 leaves checked, none with a completion; 1,378 of 2,598 jobs done. Three leaves
  ran over the limit of 3,600 s on one thread with the GPU (labels 2 2 2 4 4 6 16 16 18 20 32 38 48 52 64 66 and
  eight more) and are not decided. The 12 jobs in progress, found by repeating the shuffle of the search
  (all 1,378 finished jobs are among the first 1,390 of its order): `2,4,6` `2,4,18` `2,2,2` `2,4,4` `2,2,16` `2,4,16`
  `2,16,18` `4,6,16` `2,2,6` `2,16,16` `2,32,34` `2,4,20`.
- *Where its cost is.* The search alone writes the first 10.15 million leaves of job `2,2,2` in 300 s on one thread.
  Of 8,220 leaves sampled along the first leaves of two such jobs, the 10 costliest hold 44% of the nodes of the
  completion search, the 100 costliest 76% and the 300 costliest 89% (largest: 200,582 nodes). In the three
  costliest every node is at depth 3 or above, and every node at depth 3 is dead (393, 50,161 and 150,027 nodes at
  the depths 1 to 3 of the first). `exp/tight_rows.py`: the three leaves over the limit are full on rows of the
  classes 137 and 150 (dimension 5, bound 20 in the table), 45, 52, 38 and 42 (dimension 6, bound 20), 23 and 37
  (dimension 6, bound 16) and 12 and 13 (dimension 7, bound 16).
- *The point search of class 707* (queue `pt`, from 09:00:07, started by hand with class 619 taken as raised:
  its result holds only if that raise ends well; two pauses of 42 and 11 minutes). At 12:54: 2,205 of 2,216 jobs
  done by the search, 1,528,516 leaves written, 1,423,222 checked, none with a completion. Three leaves ran over the
  limit; `exp/oneleaf` refutes all three with 314,443,209, 309,503,954 and 115,259,531 nodes. A leaf check of the
  point search costs 400 to 2,600 nodes a leaf at 15 to 30 microseconds a node, on the CPU alone: the search waits
  for its checker (40 to 250 leaves a second).
- *All three have the labels 1, 2, 2, 3*: four terms in one plane of class 595 at its cap (bound 21 in the table,
  22 by our survey). Class 595 at 23 would exclude all three, class 596 at 24 two of them. Both raises were tried
  and stopped: class 595 at L = 22 (148 jobs under the group of order 128) wrote 342,928 leaves in a minute, and the
  checker with the GPU finished no block of them in four minutes (150 sampled leaves: median 43 nodes, mean 26,248,
  9 over 4 s); class 596 at L = 23 has a label cap of 5, which only Tomar's `lineenum9m8` takes: 405 of 408 jobs and
  5.3 million leaves after 27 minutes. So the raises that would remove such leaves are large searches themselves,
  and the one of class 595 cannot succeed: its rank is exactly 22 (found later that day, see "Exact ranks" below).

**The low planes.** The point IPs take the bounds of the plane classes below 24 from Tomar's table. The survey of
2026-12-22 proved more for 40 of them (`runs/est/low_planes_2026-12-22.txt`):

```text
595=22 596=23 603=23 608=24 609=23 611=24 614=23 616=24 617=23 620=22 622=23 623=23 624=22 625=23 626=23 627=22
628=23 629=23 630=24 631=24 633=24 634=24 635=24 637=24 638=24 639=24 640=24 641=24 642=24 643=24 644=24 645=24
646=24 647=24 648=24 649=23 650=24 651=24 652=24 653=24
```

With them 4,179 plane rows of the IP of point 707 get lower caps (3,204 from 4 to 2, 892 from 4 to 3, 83 from 5 to
4). Of 760 leaves from the start of the job `1,2,2`, 44% keep every new row, and none does when class 628 is also
taken at 24 (each of them is full on about 23 of its 384 planes). But that sample is one corner of the tree again:
a sampled estimate of the whole search gives 3.2e8 nodes with these bounds and class 628 at 24, 4.9e8 with the
bounds alone and 4.5e8 without them, all inside the error of the estimator; and in 150 s the search alone writes
17,403, 26,155 and 89,477 leaves of that job under the three problems (the stronger problem reaches its other
leaves sooner). The other 16 high planes at 25 keep 98% of the sample. So these bounds remove families of leaves
and cost nothing, but they do not make the search small. The raise of class 628 from 23 to 24 was taken up again
(the survey had 2,313 of its 2,854 jobs): at 13:04 it had 2,847 jobs done and 17,494,215 leaves checked, none with
a completion; its old leaf over a limit of 30 s is refuted (2,309,384 nodes). It is not finished.

**The low bounds on a larger sample, and the pause of class 628 (14:38).** The 17,403 leaves that the search alone
writes in 150 s on the job `1,2,2` (4 threads): 16,564 (95.2%) keep every row of the IP with the 40 bounds, and 14,727
(84.6%) with class 628 at 24 as well. Every tenth leaf got the node count of its completion search (`csolve
--pairsym`, 8 s a leaf): the 84 leaves that the 40 bounds exclude hold 1.6% of the nodes (mean 399 nodes; the 1,657
kept leaves: mean 1,208, 7 over the limit), and with class 628 at 24 the excluded leaves hold 2.0%. In the 760 leaves
of the first seconds of that job the leaves with five terms in the plane of class 595 held 91% of the nodes: the
corner again. A uniform sample finds no heavy part at all: 102 random sub-jobs three levels below 17 jobs with small
labels whose leaves were not all checked yet end within 40 s, with 52 leaves together. So the proved low bounds and
class 628 at 24 are small levers for the point search. `exp/ladder_low.sh` (new) proves the 40 bounds of
`gate/low_planes.txt` again (tested on the classes 616, 631 and 639 without the GPU: the leaf counts of the survey,
1,545, 18,164 and 24,634). The raise of class 628 is paused since 14:38 by a stop signal to its search: 2,847 of 2,854
jobs, 20.2 million leaves written, 19.8 million checked, none with a completion.

**Exact ranks of low planes (new).** A walk in the flip graph (`exp/flipub`, 15 s on 2 threads a class) on the 60
plane classes 594 to 653 (`runs/ub/low_planes_ub_2026-12-24.txt`) meets the lower bound that our survey proved for
six classes and their transposes, and `exp/check_ub.py` multiplies each decomposition out (`runs/ub/check.txt`):

| Class | Rank | Lower bound | Decomposition |
|---|---|---|---|
| 595 | 22 | our raise from 21 | `runs/ub/ub_c595_r22.txt` (found in under a second) |
| 627 | 22 | our raise from 21 | `runs/ub/ub_c627_r22.txt` |
| 623 and its transpose class 625 | 23 | our raise from 22 | `runs/ub/ub_c623_r23.txt` |
| 637 and its transpose class 644 | 24 | our raises from 22 | `runs/ub/ub_c637_r24.txt` |
| 639 | 24 | our raises from 22 | `runs/ub/ub_c639_r24.txt` |
| 653 | 24 | our raises from 22 | `runs/ub/ub_c653_r24.txt` |

With class 621 (rank 22, survey) and class 618 (rank 24, Tomar's bound) ten of the 60 classes have a known rank. For
the point searches the first row counts: no raise can exclude a leaf with four terms in a plane of class 595.

**The image of a point leaf in a plane class: no cheaper refutation.** If a leaf of a point search has n terms in a
plane W through the point, its other 26 - n terms, taken modulo W, are a leaf of the class of W of length 26 - n,
and a completion of the point leaf gives a completion of that image. For seven of the eight leaves over the limit of
class 707 (14:08; labels 1 2 2 3) W is the plane of class 595 in its own basis, and the image has 22 terms, the rank
of the class. Tested as a way to decide such leaves: `csolve --pairsym --gauge` refutes none of the eight images in
240 s (7 to 23 million nodes each), and `exp/oneleaf` on the image of the third leaf had 92.6 million nodes at 36% of
its tree, where the point leaf needs 115,259,531 nodes in all. The image has 63 functionals for the 255 of the point
leaf: it is the weaker problem and the larger tree. A table of refuted images would not pay either: two of the seven
leaves have one image, and among the 760 leaves of the first seconds of the job `1,2,2` the 398 with four terms in
that plane have 165 different images.

**Class 707 at 18:40** (9.7 hours): 2,210 of 2,216 jobs done by the search, 9,879,059 leaves written, 9,865,589
checked (7,390,511,567 nodes of the completion search), none with a completion. The job `1,2,2` ended after 9.2
hours with 87,957,613 nodes and 1,571,447 leaves. The six open jobs `1,2,3`, `1,2,4`, `2,2,3`, `2,3,4`, `2,4,5` and
`4,5,6` have written 8.2 million leaves so far, at 250 to 650 a second since 14:23, and nothing says how much of
them is left (the sampled estimates of 2026-12-22 gave 2e5 to 4.4e5 leaves for the whole search: the leaves sit in
few subtrees that a sample of sub-jobs does not meet). 14 leaves ran over the limit of an hour, all by 16:14: twelve
in the job `1,2,2` (the ones with the label 2 twice) and two in the job `1,2,3`. The eleven decided so far have no
completion (`exp/oneleaf` on 5 threads beside the search: 314,443,209, 309,503,954, 115,259,531, 324,526,285,
229,118,090 and 141,348,380 nodes without the rule of the next paragraph, then 153,506,804, 76,243,827, 69,061,285,
121,226,719 and 169,311,878 with it; 11 to 87 minutes each). Such a leaf is searched twice, by its checker thread
for an hour and then from its root again. In the two hours with five such leaves an hour they took about as much
of the machine as all other leaves together. No leaf written between 15:15 and 17:40 ran over the limit, and the
leaves of 17:01 to 18:17 cost 311 nodes each, where the average of the run is 749.

**The rule for equal first factors on the costly point leaves (16:38).** Twelve of the 14 leaves over the limit of
class 707 have a label twice (the label 2). The rule `--gauge` keeps one of the three equivalent pairs of second and
third factors of such two terms. It needs that no decomposition with fewer than 26 terms exists, which is Tomar's
bound 26 for the two point classes (`cert_lb` in his `table_v2.tsv`). With it `exp/oneleaf` refutes the sixth leaf
with 51,599,469 nodes for 141,348,380 without, and the seventh with 153,506,804 nodes, where the run without the
rule had 172,811,374 nodes at 27% of the tree (the run with it: 68,111,964 at 28%). From the seventh leaf on
`mopup_open.sh` runs with `--gauge` (its log says so for each leaf), so the verdicts of these leaves rest on that
bound too. For the checker of the point search the rule stays off: on ordinary leaves it changes the tree both
ways (14% fewer nodes on the 760 leaves of the morning, 28% more on 1,734 of the 17,403: 1,033,919 to 1,320,074,
with the same verdicts on all 1,741).

**Measured, and an option since the evening** (the next section): a third level of the
completion search on the GPU (`leafcheck --levels 3`: the nodes of the second level that are not dead are expanded
on the CPU and their children tested on the GPU) and the rule for equal first factors in the GPU kernel. On the 64
costly leaves: 6.02, 3.23 and 3.03 CPU-seconds for two levels, three levels, and three levels with the rule; the
same verdicts and node counts, and no node that the GPU ends and the CPU keeps, at all three levels on four sets.
**Tried and dropped:** a test of all unassigned terms of a group at once that also reads the functionals with one
unit of slack (the rank of [[R, B], [C^T, I]] is the rank of R plus the rank of a small matrix, so at most one
direction of the b and c lies outside): 24% fewer nodes on an early test set, 5% on the real costly leaves, 19% more
time. The rule for equal first factors on point leaves: 14% fewer nodes, the same time.

**Estimate for 192 Graviton cores** (RUNBOOK.md, section 10): about 10 hours for the 13 finished plane raises again,
5 to 30 hours for class 619, 1 to 10 hours for the two point searches. Basis: about 575 core-hours and 35 GPU-hours
of the Mac for the 13 raises, a GPU node counted as 8 microseconds of a Mac core, 1.9 Graviton cores for a Mac core.

## The completion search with less work for the same tree, and a third level on the GPU (2026-12-24, night)

**Result.** The completion search of `csolve`, `leafcheck` and `exp/oneleaf` (`ccore.rs`) has the same tree and the
same node counts as before and needs a third of the CPU time on the leaves of a point search. Measured on one
thread in CPU cycles, each set with the same verdict and node count for every leaf:

| Leaves | Nodes | Cycles before | Cycles now | Factor |
|---|---|---|---|---|
| 7,839 leaves of two jobs of the point search of class 707 | 16,725,592 | 671.6e9 | 209.0e9 | 3.2 |
| A large point leaf, the first 2,000,000 nodes | 2,000,001 | 74.2e9 | 14.9e9 | 5.0 |
| The 14 leaves over the time limit of class 707, 300,000 nodes each, `--gauge` | 4,200,014 | 259.9e9 | 132.0e9 | 2.0 |
| 64 costly leaves of class 619, `--gauge` | 1,514,678 | 33.3e9 | 16.9e9 | 2.0 |
| 22,499 hard leaves of plane 658 | 478,624 | 16.3e9 | 10.9e9 | 1.5 |

`exp/oneleaf` decides the large point leaf of 2026-12-23 in 50 to 60 s on 4 threads, with the known 52,249,798
nodes (192.7 s before). The record with the gates is `runs/gate/ccore_fast_2026-12-24.txt`.

**Why.** At 21:44 the point search of class 707 had used 63.0 CPU-hours for the search and 43.6 for its leaf
checker, and the 13 decided leaves over the time limit had 3,453,330,539 nodes of `exp/oneleaf` on 5 threads. Two
profiles of the running programs showed where the time went. In the checker, 55% was the count of the candidate
pairs of a term. In `exp/oneleaf`, 47% was the eliminations that give a child its ranks and kernels, and 14% the
update of the residuals. Counts on the large leaf showed why this is waste: 97% of the nodes end at the test of one
term, and of the counts with the result 0, nine in ten can be decided before any b is tried.

**What changed.** M is the residual of a functional at a node, and a child adds b c^T to it.

1. The pair of a child goes into the residuals only when the child has children itself.
2. The rank of M + b c^T follows from the node's information for M without an elimination. It is rank M + 1 when
   b is outside the column space and c outside the row space. It is rank M - 1 when b = M v and c are inside and
   c . v = 1. It is rank M otherwise.
3. The first test of a child reads the kernels of the functionals of one term. These follow from the kernels of M
   in the same cases, and so do the solutions x of (M + b c^T) x = b'. A child that ends at this test has no
   elimination at all. A child that lives on gets its information by eliminations, as before.
4. The count of the candidate pairs of a term ends with 0 when the left kernels of its tight functionals leave no
   b, or their right kernels no c. Then it reduces the equations of the tight functionals once: each equation
   c . x(b) = 1 is a bilinear form in b and c, and a combination that gives the zero form with right side 1 means 0
   for every b. Only the independent equations go on to the loop over the b.
5. The pair symmetry is applied while the candidates are listed: an element of the group that lowers b ends all
   pairs with this b before their c are made.
6. A count reads the functionals with slack 1 for each b itself during its first 16 b, and builds its table for
   them only in a longer run. Most counts end after a few b.
7. The choice of the branching term made every count twice at a node that lives on: a pass that only looks for a
   term without a candidate, then the exact counts. At a depth where the last four nodes all lived on, the first
   pass is left out. This matters on the leaves with equal first factors, where one node in eleven has children.

The tree is the same because the counts depend only on the kernels as spaces and on solution sets, and each
change keeps those. `CSOLVE_CHECK=1` compares every rank, every kernel and every solution of the new rules with
eliminations on the true residual.

**Gates.** Against the `csolve` of commit 2774723, every output line (the verdict and the node count of each leaf,
and the pairs of a found completion) is equal on 24 runs: 28,499 plane leaves, 70 costly leaves of class 619,
7,868 point leaves, and 100 leaves with a known completion from each of five classes, with and without
`--pairsym` and `--gauge`. The check mode passes on 11 sets. `gate/run_gates.sh` passes with the GPU, and so do
the gates of the three GPU levels (`runs/gate/ccore_fast_2026-12-24.txt`, sections 4 to 6).

**The third level on the GPU** (`leafcheck --levels 3 --gpugauge`, `run_plane4.sh` with `LEVELS3=1`, default off):
the option of the paragraph "Measured" above is in `leafcheck.rs` and `lcgpu.rs` now. One test item had failed in
the morning: the test mode `--gputest` sent all nodes of one depth of a leaf in one request, which is more than the
kernel's capacity of 2^20 nodes for a leaf with a completion. The test mode sends pieces now, and no answer of the
GPU was wrong. Gates: `runs/gate/levels3_2026-12-24.txt` (the gate script with a new case of `test_plane4.sh`; on
six leaf sets the GPU ends no node that the CPU keeps, with 50 and 33 million nodes at the third level).

**In use.** The leaf script of class 707 was stopped in its last leaf at 22:36 (655 million nodes after 72
minutes) and went on with the new `exp/oneleaf` from the record of finished subtrees. It ended at 23:11 with
1,228,354,466 nodes and no completion, so all 14 leaves over the time limit of class 707 are refuted (4,681,685,005
nodes in all; the first six without the rule for equal first factors, the others with it). Class 708 will start with the
new programs: its leaf checker has changes 1 to 5 (the queue `pt3`, frozen at 22:59 after the gate script had
passed with them), its leaf script all seven.

**Class 707 at L = 26: every leaf refuted, under one condition** (2026-12-25 03:24; the record with all numbers is
`runs/gate/point707_L26_2026-12-25.txt`). The point search of class 707 ended after 18.4 hours: 2,216 jobs,
4,533,586,018 nodes, 21,877,161 leaves. No leaf has a completion: 6,491,800 are refuted at the root of the
completion search, 15,385,347 by the completion search of `leafcheck` (9,917,801,354 nodes), and the 14 leaves over
the time limit by `exp/oneleaf` (4,681,685,005 nodes). So T mod v2 has no decomposition with 26 terms, and class
707 has bound 27, **if class 619 has bound 25**: the IP takes the 18 planes at 25, and class 619 is the one of
them whose raise has not ended (paused at 198 million leaves checked, none with a completion). Two jobs of the
2,216 hold 70% of the nodes and 73% of the leaves; they ran alone for the last 7.2 hours.

**Class 708 at L = 26 started, and a gap in the time limit of a leaf is closed** (2026-12-25;
`runs/gate/leafcheck_limit_2026-12-25.txt`). Class 708 started at 03:24 with the new leaf checker (1,349 jobs under
its group of order 336). After 6 minutes 1,210 jobs were done, and the search was stopped as planned to cut the open
jobs into pieces. The leaf checker did not end: one leaf held a thread for over seven minutes at a limit of 300 s.
Cause: on the CPU path `leafcheck` searches the children of the root of a leaf one after another, and the solver
tests its time limit only at every 1,024th node of one such call, so a leaf whose subtrees are all smaller had no
limit (its verdict was never wrong; it ran to its end). `leafcheck` now tests the time of the leaf before every
subtree. With a limit of 0.002 s a leaf, the old program ends none of 600 point leaves and the new one 45; without
a limit the node counts are the same, and `test_plane4.sh` passes. Class 708 went on at 03:44 in the queue `pt4`
with this checker and `SPLIT=2`: its 529 open jobs became 57,649 sub-jobs, 58,469 jobs in all.

## 2026-12-25: class 708 has leaves with a completion, and a finer last step

**Completions in class 708** (10:33; `runs/gate/point708_completions_2026-12-25.txt`). After 49,140 of its 58,469
jobs, the point search of class 708 found four leaves with a completion. These are four decompositions of T mod v3
with 26 terms (v3 = 84, the anti-diagonal 3 x 3 matrix, rank 3). A second script, which builds T from its trace
form, multiplies all four out. So T mod v3 has rank exactly 26: Tomar proved 26 as its lower bound, and this does not
depend on the assumed plane bounds. The planned last step needs rank 27 for both point classes, so it cannot give
rank >= 28. The completions give no new upper bound either. Over all 2^26 lifts of each one, the least rank of the
remainder is 3, which gives a decomposition of <3,3,4> with 29 terms, the known bound.

**The finer last step.** A decomposition of <3,3,4> with 27 terms has a first factor of rank 2 or 3 (Tomar's Lemma
3.1: the ranks of the first factors sum to at least 36). Class 707 excludes rank 2, if class 619 is raised. For rank
3, a symmetry makes the first factor v3. Then the other 26 terms are a completion of a leaf of class 708, and the
lift with these first factors leaves a remainder v3 (x) b c^T of rank 1. So rank(<3,3,4>) >= 28 over F2 follows if:
- the raise of class 619 ends with every leaf refuted, and
- no completion of any leaf of class 708 at L = 26 has a lift whose remainder has rank 1 or 0.

The symmetries of the point IP fix v3 and keep the rank of every remainder, so the leaves that the search lists are
enough.

**Every completion and every lift** (`runs/gate/allcomp_708_2026-12-25.txt`). The completion search has an
all-completions mode, off by default (`ccore.rs`): a completion goes to a callback, and the search goes on.
`exp/allcomp.rs` (new) lists every completion of each leaf and gives each to the lift test of `exp/lift.rs` (new).
The lifts give exactly the matrices of an affine space M_0 + S, where S is spanned by the 26 matrices b c^T. A rank
of 1 or less in that space is found by 4,095 small linear systems, and a rank of 2 by 2,794,155. Each lift that the
test finds is checked, and its decomposition of <3,3,4> is multiplied out. Results on the four leaves:
- each leaf has 2 classes of completions under GL4, with stabilizer 1, so 20,160 completions a class;
- each leaf takes less than 0.1 s, and every remainder has rank 3 or more;
- so no decomposition with 26, 27 or 28 terms comes from these leaves.

The checks:
- with the new mode off, the solver gives the lines of the installed `csolve` on three test sets;
- the lift test agrees with a Gray code over every lift on 840 random cases;
- without the symmetry rules, each leaf has exactly 40,320 = 2 x 20,160 completions in the same two classes;
- Tomar's own completion search, with a small patch that lists every completion, gives the same 1,840 completions
  in the same order, with the same node counts;
- a count by the SAT solver CaDiCaL found no solution in 30 minutes, so it checks nothing.

**Class 708 to its end, then class 619** (Greg, 2026-12-25 13:11). `run_plane4.sh` has a new switch `NOSTOP=1`: the
leaf checker gets no stop file, so a completion does not stop the search. `test_plane4.sh` passes with and without
it. `exp/allcomp_run.sh` (new) sends every leaf with a completion of a point search through `exp/allcomp` and writes
the verdict to `allcomp_result.txt`. A local chain script runs three steps one after another:
1. When the started jobs of the stopped run end, class 708 goes on in the queue `pt5` with `NOSTOP=1` and `SPLIT=1`.
2. When it ends, `exp/allcomp_run.sh` checks every leaf with a completion.
3. If no lift has rank 1 or 0, the raise of class 619 goes on in the queue `q7` (`LEVELS3=1`, `SPLIT=2`).

**The end of class 708** (22:55; `runs/gate/point708_L26_2026-12-25.txt`). The point search of class 708 at L = 26
ended after 19.5 hours (211 CPU-hours) with 128,174 jobs and 11,872,558 leaves. Only the four leaves of 10:33 have a
completion. Every other leaf is refuted, and none ran over the time limit. The lift test of `exp/allcomp_run.sh`
found 2 classes of completions under GL4 in each of the four leaves, 8 in all. No lift of any of them leaves a
remainder of rank 2 or less. So the second condition of the finer last step holds, and rank(<3,3,4>) >= 28 over F2
follows IF the raise of class 619 ends with every leaf refuted. Both point results rest on that raise, and the
programs are not formally verified. Two lessons for the run on a larger machine:
- The 11 jobs that had started before the stop at 10:33 took 7.4 hours more. Of the 48,331 sub-jobs of that run,
  the largest held 30% of the nodes and the largest 10 held 81%.
- `SPLIT=1` cut the 9,318 jobs that had not started on one thread, in 31 minutes, while the other cores waited.

**A fix of `exp/allcomp_run.sh`** (23:35; the record above, section 7). A test of the runbook's command on the
results of class 707 gave ERROR where NONE was due: the script took a leaf over the time limit as undecided unless
`exp/oneleaf` had decided it SAT. It also had no cosets for such a leaf when it was SAT, because an `ABORT` line
has only the labels. Now an `ABORT` line decided UNSAT has no completion, the cosets come from the labels (and are
checked so on every SAT line), and a failure of its awk program is an ERROR, not NONE. Class 708 had no leaf over
the time limit, so its result does not change.

**Class 619 again** (from 22:56). The chain ended the paused run of class 619 (1,378 of 2,598 jobs done, 198,223,792
leaves checked, none with a completion) and started it again in the queue `q7`. `SPLIT=2` cut its 1,220 open jobs
into 39,288 sub-jobs. The checker has the third level on the GPU (`LEVELS3=1`), and the leaf script decides the
leaves over the time limit with `exp/oneleaf --gauge` on 5 threads.

## 2026-12-26 to 2027-01-01: the raise of class 619 on the Mac (stopped without a result), and the verified run

**The verified run has proved the bound.** The agent on the AWS machine reports that the Verus-verified search of
`verus334/` ended with PROVED at 00:05 UTC on 2027-01-01 (Greg passed its summary on at 22:00 on 2026-12-31). So
rank(<3,3,4>) >= 28 over F2, given Tomar's table of class bounds [1]. The record files of that run are not in this
repository at this commit; they belong in `verus334/`. Its leaf counts of the classes 707 and 708 are those of
the Mac: 21,877,161 and 11,872,558. Its raise of class 619 took 96 h 12 min on 192 cores and found 15,539,124,101
leaves, none with a completion.

**The Mac's raise of class 619 was stopped on 2027-01-01, without a result.** Greg (2027-01-01): "let's stop the
run as we found out that our result is not new." The raise was a repeat, with programs that are not formally
verified, of a step that the verified run has done. It had gone on after 12-31 because Greg wanted the CPU and GPU
time of the complete run on the Mac. `runs/gate/class619_mac_final_2027-01-01.txt` is the final record, and
`runs/gate/class619_mac_2026-12-31.txt` is the snapshot of 22:32 on 2026-12-31. The records of the run are in
`runs/gate/class619_mac/data` and its tools in `runs/gate/class619_mac/tools`.

- At the stop, at 13:05:58, 38,611 of its 40,666 jobs were done. Its three runs checked 198 million, 3.44 billion
  and 2.67 billion leaves, none with a completion. So this run did not raise class 619, and the bound 25 of that
  class rests on the verified run.
- 749 leaves ran over the time limit of 900 s. `mopup_open.sh` decided 682 of them with `exp/oneleaf`, all without
  a completion (4.8e11 nodes in all, the largest leaf 2.2e10). 67 have no verdict.
- The search stopped cleanly at its time limit of 48 hours on 12-28, with 22,950 jobs done, and was started again.
  The limit of that run, 72 hours, passed at 21:36 on 12-31. From then on it started no new job. Its ten large jobs
  were still running at the stop, and a resume would start them again: 1.2 billion of the leaves that the last run
  checked belong to them.
- `endphase.sh` waited for the end of the search, to decide the leaves over the time limit that were left. It
  never ran its passes. Its gate passed 12 cases.
- My dates for the end failed more than once. A few large jobs hold most of the work, and the cost of a leaf
  differs by a factor of 500.

**CPU and GPU time of the Mac's route up to the stop**: about 3,370 CPU-hours, 2,455 of them measured, and about
156 GPU-hours, 13.4 of them measured by a logger (mean load 90.2%) and the rest estimated. The final record has the
table. This is not the cost of a complete route on the Mac, because class 619 is not done. The verified run took
about 21,285 core-hours on Graviton cores.

## 2027-01-01: what the bound gives for <3,4,4> and <4,4,4>, and Wu and Peng's counting with our bounds

**The consequences are not new.** Tomar's substitution lemma ([1], Lemma 3.3) adds 4 for each step from <3,3,4> to
<3,4,4> and from there to <4,4,4>. So rank(<3,3,4>) >= 28 over F2 gives rank(<3,4,4>) >= 32 and
rank(<4,4,4>) >= 36 over F2, one more than his 31 and 35. Wu and Peng [3] claim 32 and 39 over F2. Their paper is a
preprint of 5 December 2026 with a proof on paper and script checks, and it records 36 and 37 for <4,4,4> from
Tomar's bounds 27 and 26 alone. A second preprint of theirs [4] claims 26, 32 and 37 for the three formats over
every field (I read its abstract only). Neither preprint claims 28 for <3,3,4>.

**The bound 28 has an earlier claim.** W. Sun [5] put a manuscript and a Lean 4 proof of rank(<3,3,4>) >= 28 over
F2 into a public GitHub repository on 3 December 2026 (11 commits on that day; its citation file names him and
Shanghai University). His argument is another one. It assumes a decomposition with 27 terms, which gives two binary
codes of length 27, and it reaches a contradiction between two counts. It builds on Tomar's Lean proof for <3,3,3>
and uses no large search. His README gives 32 for <3,4,4> and 36 for <4,4,4> as corollaries. So the route of this
folder is a second proof of the bound, by an exhaustive search given Tomar's table, and not the first. The first
version of this section (commit 94b2c1a) called the bound the new result of this work. That was wrong: I had looked
at the papers that I knew, and I had not searched GitHub by the statement. The session that prepares the paper
found the repository on 2027-01-01, and I then read its README and its citation file. Nobody here has checked his
proof or built his Lean files.

This folder has more than the bound: the bounds of 57 classes of quotients above the values of Tomar's table (the
quotient by a point of rank two at 27, 18 classes of dimension 3 at 25, 35 classes of dimension 4 and 3 of
dimension 5), the result that no decomposition of the quotient by a point of rank three with 26 terms has a small
lift, and decompositions of that quotient with 26 terms. I know no earlier claim of these, and I have searched
only the sources that this README names.

**Their counting with our bounds gives no new bound.** Their proofs count pairs of tests with disjoint supports and
take the class bounds of Tomar's table for <3,3,4> as input. Greg (2027-01-01) asked for a test of that counting
with the bounds of our route in the place of the table. 58 classes are higher: the whole tensor at 28, the point of
rank two at 27, 18 classes of dimension 3, 35 of dimension 4 and 3 of dimension 5. `exp/wupeng/test_ours.py` reads
their verifier as a module (their repository at commit 82f799d, outside this repository) and computes their two
counts one length higher. The record is `runs/gate/wupeng_counting_2027-01-01.txt`.

- Control: their verifier, unchanged, gives their numbers: 1136 > 900 at length 31 of <3,4,4>, and 33696 > 6750 at
  length 38 of <4,4,4>.
- <3,4,4> at length 32: the lower count is -128 plus 16 for each rectangular coefficient of rank two, so it is at
  most 384. The upper count is 16,200, with Tomar's table and with our bounds. There is no contradiction.
- <4,4,4> at length 39: the lower count is 14,688 and the upper count is 1,134,000, with Tomar's table and with our
  bounds. There is no contradiction.
- Their rational witnesses at the lengths 32 and 39 pass every check of their verifier with our bounds too. A
  witness is a feasible point of their relaxation, and it shows that the relaxation cannot exclude a length. Their
  witness for <3,3,4> at length 27 fails with our bound 28, as it must.
- The bound 28 adds one constraint. A decomposition of <3,4,4> with 32 terms has no rectangular coefficient of
  rank one: such a coefficient and four pivots beside it would leave 32 - 5 = 27 terms for <3,3,4> (the first step
  of their proof, one length higher). Their checks do not contain this constraint, and their witness at length 32
  has 3.41 such coefficients in each rectangular slot. So that witness is not a feasible point of the relaxation
  with this constraint added. The first version of this section called the point open. The relaxation with the
  constraint has a feasible point too (next paragraph).

**The linear program: length 32 stays feasible.** Greg (2027-01-01): "yes, write the linear program and test
length 32". The program that made their witnesses is not in their repository. `exp/wupeng/wp_lp.py` writes their
relaxation for <3,4,4> again as a linear program, from the checks of their verifier on the entries of one slot and
of two slots: 2,028 variables and 21,750 rows at length 32. `exp/wupeng/wp_exact.py` makes a feasible point exact.

- Control: their witness at length 32 fits every row, and the program with their constraints is feasible there.
- Control: at length 31, which their paper proves impossible, the program has no feasible point. Without the
  constraint on the coefficients of rank one it has one.
- The test: at length 32, with our bounds and with no rectangular coefficient of rank one, the program is
  feasible, also when no entry may need the three-slot part of their check.
- A vertex of that program, solved again over the fractions, satisfies every row exactly. Written as a witness, it
  passes their own check with our class bounds. Each rectangular slot of it has 32 coefficients of rank two and
  none of rank one.

So their counting does not exclude 32 terms for <3,4,4> with our bounds, and there is no bound 33 from it. The
test covers the constraints that I could derive from our bounds; another use of the class bounds in their method
is not excluded. `exp/wupeng/run_lp.sh` runs every case in 2 minutes. The outputs and the witness are in
`runs/gate/wupeng_counting/`, and section 5 of the record has the details.

Nothing of this test is a proof, and nothing of it is formally verified. The programs of [3] have the MIT license.
The test needs a copy of their verifier with one changed line (the limits on equal projected coefficients as a
variable); `exp/wupeng/mk_mod.py` makes it, and it is not in this repository.

## References

1. T. S. Tomar. "The rank of 4x4 matrix multiplication over F2 is at least 35." 2026.
   [hexagonmath.org/2611.00372v2](https://hexagonmath.org/2611.00372v2); programs and Lean proof:
   [github.com/tejasvi/rank444-f2](https://github.com/tejasvi/rank444-f2), doi:10.5281/zenodo.23761132.
2. M. Kauers and J. Moosbauer. "Flip graphs for matrix multiplication." ISSAC 2023.
   [arXiv:2212.01175](https://arxiv.org/abs/2212.01175).
3. P. Wu and Q. Peng. "Lower bounds of 32 and 39 for binary matrix multiplication." Version 1.1.0, 2026.
   [hexagonmath.org/2612.00461v1](https://hexagonmath.org/2612.00461v1); programs:
   [github.com/zxcipo753/binary-matmul-lower-bounds](https://github.com/zxcipo753/binary-matmul-lower-bounds),
   doi:10.5281/zenodo.24816417.
4. Q. Peng and P. Wu. "All-field lower bounds for three small matrix multiplication tensors." 2026.
   doi:10.5281/zenodo.24979806.
5. W. Sun. "A lower bound of 28 for binary 3 x 3 by 3 x 4 matrix multiplication." 3 December 2026. Manuscript with
   a Lean 4 formalization: [github.com/Lotus-in-Igne/rank334-f2](https://github.com/Lotus-in-Igne/rank334-f2).
