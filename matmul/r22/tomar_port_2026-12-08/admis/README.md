# admis: an independent model of his admissible sets, and a cheaper search for them (2026-12-09)

Tomar's search at r = 22 (rank333-f2/cpp/search/prof7R3.cc) enumerates, up
to the group G of order 56,448, the sets F of 22 distinct nonzero 3x3
matrices over F2 that respect a capacity |F n S| <= cap(S) for every
subspace S of a family K, case by case on the number k of rank-one
matrices in F.  That search is the largest cost of his proof on this
machine: 7,500 to 9,400 CPU-hours for case II (doc/matmul_plan.md, entries
of 2026-12-09).

`admis.rs` is a second, independent implementation, written from the paper
(arXiv:2610.11823, Section 6) and his data files.  **It reproduces his
count of admissible sets in all three cases, and case II costs it 54
CPU-hours.**

- the rows of `kept_*.txt` (dimension, capacity, the nonzero matrices of
  the subspace as 9-bit integers) are K; the 511 hyperplanes are among
  them with capacity 22 - 3 rk, which is condition (b) of his Definition;
  for case II the file also holds the 441 lines of class 479 at capacity 1;
- the class table `tab_*.bin` (24-byte records: basis rows of a subspace,
  its class bound, its dimension) gives the capacity 22 - bound of every
  subspace.  Every table subspace of dimension >= 5 is decided by a kept
  row (itself, or a superspace with a capacity at most its own), so the
  table adds nothing: no set that respects the kept rows broke a table
  subspace in any check.  Both tables: 4,141,728 subspaces of dimension
  >= 5, none left open.  Control: with every 100th kept row of dimension
  >= 5 taken away (24,232 rows) the same check leaves 28,882 open;
- his order (by rank, then by the integer) and "canonical" (the smallest
  set of its orbit);
- the type condition of case II (his `--typecut 95`, Corollary 4.6);
- his root test (cpp/include/rootcut.h): a set is dropped when some term
  has no pair (b, c), both nonzero, that meets the tight and slack-1
  conditions of the functionals through its first factor.

Build: `rustc --edition 2021 -O -C target-cpu=native admis.rs -o admis`
(`ckern_lib.rs`, the library part of ../kernel/ckern.rs, is included).
The runs of gates 1 to 5 below used the source of commit 9db4b459.  The
source here is faster; see "Faster since the full run".

## What his numbers are

His "leaves" are the canonical sets that respect the kept rows (and, in
case II, the type condition; there his count is also cut by a look-ahead
of the root test).  His "profiles", which his paper counts as admissible
sets, are the leaves that pass the root test.

## Gates

1. `admis check` (case I file): his 3,580 sets respect all 3,781,613 kept
   rows, are canonical under a test that tries all 56,448 group elements,
   and the family of rows is invariant under 11 group elements (the
   transpose among them).
2. Case I (k <= 12): `admis search --order 321 --kmax 12 --root-test`
   finds 20,880 sets that respect the kept rows, his number of leaves;
   3,580 pass the root test, and they are his 3,580 sets, none missing,
   none extra.
3. Case I' (k = 13): 939,185 sets, his number of leaves; 146,319 pass the
   root test, his number of profiles.
4. The canonicity test inside the search agrees with the definition on
   every 2,000th of 18.8 million tests (case I).
5. Case II (k >= 14): `admis search --order 321 --kmin 14 --typecut
   --split 5 --root-test` on the row file with the 441 lines: all 4,670
   jobs finished, 403,070,475 sets respect the kept rows and the type
   condition, and **75,177,701 pass the root test: his number of
   admissible sets** (runs/caseII_full.log, runs/caseII_full.jobs; check
   value 7b8c9ae8ac2810ab).

What gate 5 shows: a count, found by a second program that takes the
matrices in another order.  The canonical sets differ from his, set by
set; the number of orbits must agree, and it does.  Equality set by set
was shown in case I only.

## The search

Orderly generation as his, with three things kept per level: the
candidates (a 511-bit mask); the rows that can still bind, with what is
left of their capacity (a row leaves the list when it is full, when it
holds no more candidates than it has room for, or when it has room for
everything still to come); and the group elements that can still make a
completion non-canonical, each with the first element where its image of
the set differs.  A child is rejected by the count of candidates left, by
canonicity, or by a row that would have to take more than its capacity.
There is no independent-set bound and no LP.  A node costs 3 to 20
microseconds.

**The order is the lever.**  His search takes rank-one matrices first in
case II.  Here every case runs with rank 3, 2, 1: the few matrices of
higher rank first, then the rank-one matrices, of which there are only 49,
so the lists of rows that can bind stay short (hundreds) where the nodes
are.  With rank one last, the type of a set is known when its first
rank-one matrix is taken, and an excluded type cuts the subtree there.
Canonical sets differ with the order; orbit counts do not.

## Results

| case | his nodes | his CPU on this machine | nodes here | CPU here |
|---|---|---|---|---|
| I (k <= 12) | 629,424 | 664 s | 6,975,195 | 147 s |
| I' (k = 13) | 19,547,416 | 17,600-24,000 s (from a 240 s run) | 224,292,661 | 2,541 s |
| II (k >= 14) | 3,377,202,242 | 7,500-9,400 h (two finished jobs) | 30,371,573,877 | 54.2 h |

(His program runs here through plain-loop stand-ins for its AVX-512
intrinsics, ../README.md.  No certificates on either side.)

Case II, with his order (rank one first): this search is slower than his
(about 160 nodes a second on his jobs 1201 and 4326; the lists hold 10^5
to 10^6 rows at depths 14-16).

Case II, with rank one last, the full run: 15,970 s on 14 threads (10
performance and 4 efficiency cores), 194,941 s user and 197 s system time,
peak memory 2.8 GB.  Other jobs ran on the machine: mine on 4 to 8 threads
for the first 2 h 10 min, and other load near the end (the 15-minute load
average stood at 127 when the run ended).  Nine times his nodes at about
6.4 microseconds each.  Most nodes are at depths 13 to 18, where 120 to
390 rows can still bind.

The frontier at depth 5 is heavy at its head: jobs 0-99 hold 53,013,163 of
the final sets, jobs 100-499 hold 12,386,514, the other 4,170 jobs
9,778,024.  A sample of 200 jobs taken uniformly had estimated 3.1e7 sets
and 37 CPU-hours (runs/caseII_sample200_typecut.*); before the type cut at
the first rank-one matrix another had estimated 1.1e8 (runs/
caseII_sample200_v5.log).  Sample such a frontier by part, not uniformly.

## Faster since the full run (2026-12-09, evening)

Three changes, each with the same sets:

- **The rank-one phase in one word.**  With rank one last, all 49
  rank-one matrices lie in the last 64-bit word of a set.  From the first
  rank-one matrix on, the rows are restricted to that word and rows with
  the same restriction are merged.  4.8 -> 3.2 microseconds a node.
- **The root test by the kernel** (`--fast-root`): the 512-bit sets of
  ../kernel/ckern.rs in place of my port of rootcut.h, which took 177
  microseconds a leaf.  2.1 microseconds a node in all, against 6.4 in
  the full run.
- **The completion search inside** (`--complete`): every set that passes
  the root test is refuted on the spot.
- A bound from several rows (`--dual`, best row first): half the nodes at
  twice the cost a node, 5% less time.  An option; a version that sorts
  the rows by saving cut the nodes 3.1 times and cost as much as it saved.

Gates of this source: case I again 6,975,195 nodes, 20,880 sets, 3,580
final, the same check value (102 CPU-s, was 147); case I' 939,185 sets
and 146,319 final (1,085 CPU-s, was 2,541; 217,399,436 nodes, fewer than
before because a set whose first rank-one matrix comes too late for
k = 13 is now cut there); 16 jobs of case II (jobs 900-915) with nodes,
sets, final sets and check values equal to the full run, job by job, and
all 29,093 final sets refuted by the completion search inside
(`runs/bench_16_jobs_2026-12-09_evening.txt`).  At 2.1 microseconds a
node the 30.4e9 nodes of case II cost about 18 CPU-hours.

## The completion search on the sets of case II

The 75,177,701 sets found here are other representatives than his, so a
proof built on this search has to refute them again.  30,000 sets from
each of the three parts of the frontier named above (runs/strata_*,
runs/comp_strata.out): all 90,000 UNSAT, none over the node limit, and
20.8, 19.5 and 18.9 nodes a set, 20.3 weighted by the parts.  On 3,000 of
them his tsolve4 takes 1.34 ms a set on one thread (64,060 nodes; the
program of ../leafreasons takes 2.38 ms, with the same node total).  The
75,177,701 sets then cost about 27 CPU-hours with his program.

Search and completion of case II: about 81 CPU-hours here.  Cases I and I'
add less than one.

## Case II without the 441 line-cap rows

Theorem 5.1 of the paper enters the search only as condition (d): at most
one element of a set on each of 441 lines.  The row file of cases I and I'
is the family without those rows.  Proving the theorem costs his proof two
plane-cap enumerations with 2.7e10 leaves; with the kernel of ../kernel
those leaves still cost about 830 CPU-hours.  The other way is to leave
(d) out and refute the extra sets one by one.

- A first look (small samples, loaded machine): `split_by_linecap.py`
  splits sets by (d); of 82,168 final sets 93.3% break it; the completion
  search refutes those as cheaply as the others (20.5 nodes a set against
  13.3, 500 each).  `runs/nocap_shuffled150_*`, `runs/nocap_completion_500_500.log`.
- **Sized by part of the frontier** (5,406 depth-5 jobs; 8 of the first
  100, 16 of the next 400, 80 of the other 4,906), twice.  With the old
  code and time limits, 15 jobs were cut off: at least 337 thread-hours
  (`runs/nocap_sizing_old_code*`).  With the source here and
  `--complete`, the same jobs: nodes, final sets and check values equal in
  the 82 jobs that finished in both, and every final set refuted inside
  (`runs/nocap_sizing_new_code*`).  Scaled: at least 255 CPU-hours, likely
  about 300; 2.7e11 nodes, 2.4e9 sets before the root test, about 4e8
  final sets.  With the line cap: 3.0e10 nodes, 4.0e8 sets, 7.5e7 final.
- A final set costs about 275 microseconds to refute in the same process.

So leaving the line cap out costs about 275 CPU-hours more in the search
and saves the plane caps.  **A gate for the full run:** `--count-rows
runs/lines441.txt` counts the final sets that respect the 441 rows; over
the whole run that count must be 75,177,701.  The job log carries this
count and the completion counts, so a run can stop and resume.

## The root test in two programs

His root test was first added to ../leafreasons/leafreasons.rs
(`--root-only`, which writes the flag `rz` for a set the test drops); on
the 939,185 sets of case I' it leaves 146,319.  admis.rs has its own copy
(`--root-test`), which gives the same counts inside the search.

## What this does not include

Certificates and their checking: his proof records every discard of his
search and checks it in Lean.  Each discard here has a small witness (a
group element, a row, a count), but no such record is written yet.  The
completion search was run on samples of the sets of case II, not on all
of them.
