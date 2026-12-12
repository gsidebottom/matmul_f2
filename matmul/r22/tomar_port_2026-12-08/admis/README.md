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

Case II also ran in full without the line cap of his Theorem 5.1, with the
completion search on every final set (2026-12-10): 289.3 CPU-hours,
470,028,396 final sets, every one refuted, and among them exactly his
75,177,701.  See "The full run without the line cap" below.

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
- **A bound from two rows in the rank-one phase** (`--dual2`, added
  2026-12-09 at night).  The slack of a node is the number of candidates
  less the number of elements still needed.  A row that holds more
  candidates than it has room for loses the difference, and the
  look-ahead rejects a child when one row loses more than the slack.  The
  two-row bound takes the row that loses most, adds the largest loss of
  another row on the candidates outside the first row, and rejects the
  child when the sum passes the slack.  It is tried only when twice the
  first loss passes the slack.  On two jobs without the line cap it more
  than halves the nodes (50.5e6 to 22.7e6 and 142.5e6 to 66.4e6) and
  saves 14% of the time, with sets, final sets, check values, line-cap
  counts and completions equal; the 16 benchmark jobs of the capped
  search equal the full run job by job (`runs/two_row_bound_check.txt`).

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
add less than one.  The full run without the line cap, below, refuted all
75,177,701 sets inside the search.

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

### The full run without the line cap (2026-12-09 23:56 to 2026-12-10 21:03)

`runs/nocap_full/` holds `run.sh`, the source of the binary (equal to
`admis.rs` and `ckern_lib.rs` here), the job log and the run log.  The
command, on 14 threads (10 performance and 4 efficiency cores):

    admis search kept_C3eDc4d.txt --order 321 --kmin 14 --typecut --split 5 \
        --complete --dual2 --count-rows runs/lines441.txt --job-stats nocap_full.jobs

| | |
|---|---|
| jobs at depth 5 | 5,406, all finished |
| nodes | 157,628,740,607 |
| sets that respect the kept rows and the type condition | 2,896,155,411 |
| final sets (they pass the root test) | 470,028,396 |
| final sets that respect the 441 line rows | 75,177,701 |
| completion search on the final sets | 470,028,396 refuted, 0 satisfiable, 0 over the node limit |
| completion nodes | 11,177,262,594, or 23.8 a set |
| wall time | 76,030 s (21 h 07 min) |
| CPU time | 1,040,511 s user + 1,048 s system = 289.3 CPU-hours |
| peak memory | 3.15 GB |

**The gate passes** (`runs/nocap_gate.sh` reads the job log): every job
is done once, the final sets that respect the 441 rows number 75,177,701,
his count, and no final set is satisfiable or over the node limit.  The
check value of those 75,177,701 sets, 7b8c9ae8ac2810ab, is the check value
of gate 5, so this search and the search with the line cap found the same
sets there.

The three parts of the frontier:

| jobs | thread-hours | nodes | final sets | of them respecting the 441 rows |
|---|---|---|---|---|
| 0-99 | 43.8 | 2.04e10 | 234,044,394 | 52,043,855 |
| 100-499 | 66.0 | 3.84e10 | 109,529,323 | 13,001,352 |
| 500-5,405 | 185.0 | 9.88e10 | 126,454,679 | 10,132,494 |

1,743 of the jobs have no node; the longest job took 4.35 hours on its
thread.  84.0% of the final sets break the line cap: 6.25 final sets for
each of his.  The sizing had said at least 255 CPU-hours, likely about
300.  During the last 45 minutes other jobs of this work took 4 to 8
threads on the machine.

What the gate covers: his count exists only for the final sets that
respect the line cap, 16.0% of them.  For the other 394,850,695 sets the
evidence is the verdict of the completion kernel, which is gated on his
node counts on samples (../kernel/README.md).

## On the GPU (`--gpu`, 2026-12-11)

`admis search ... --gpu` searches the rank-one phase on the GPU of the
Apple M4 Pro with Metal (`gpu_lib.rs`; the prototype and its measurements
are in ../gpu/).  The CPU threads search the top of each job.  A node of
the rank-one phase whose list of live group elements has at most 64
elements (`--handoff-live`) is not searched below on the CPU: it goes to a
queue of subproblems.  In 15 sampled jobs of the run without the line cap
every node of the rank-one phase lies below such a node.  One thread feeds
the GPU with batches of subproblems; the GPU returns every set it finds;
the CPU threads do the work of a leaf on each set (root test, completion
search, counted rows, check value), as they do without `--gpu`.  A job's
line in the job log is written when its top, its subproblems and its sets
are all done; it has the same fields as without `--gpu`.

The GPU does what `dfs_tail` does: the candidates a child forbids, the count
test, the look-ahead, the two-row bound (`--dual2`).  Canonicity is tested
against the live group elements as permutations of the bits of the last
word, from scratch for every child; admis's step-by-step test with first
differences rejects the same children.  One SIMD group (32 GPU threads)
takes one node; its lanes go over the node's rows, 32 consecutive rows at a
time, and each row is read once for all the children of the node.

Options: `--gpu-arena-mb N` (the rows of the nodes on the GPU, default
12288), `--gpu-chunk N` (nodes in one dispatch, default 2^20),
`--gpu-steal` (a CPU thread with nothing else to do searches a subproblem
itself), `--jobs a,b,c` (only these jobs).  A batch that fails on the GPU
(a node that does not fit in the arena) fails its jobs: they get no line in
the job log, and a later run can do them; the run goes on.

**Gates** (`runs/gpu_2026-12-11/`, `runs/gpu_gate.sh`): the job log of
`--gpu` equals the job log of the run without the line cap, line by line in
every field but the seconds, on 50 jobs: 4, 105, 515, 500-531, and 15 jobs
sampled from the three parts of the frontier (2.15e9 nodes, 66 million
sets).  The source here builds the binary of the last gates byte for byte.

**Times**, while a 14-thread job used the CPU, `--gpu` with 3 CPU threads:
jobs 500-531 in 575 s of wall time, 1,338 CPU-seconds and 197 s of GPU
time, where the run without the GPU spent 10,164 thread-seconds; the 15
sampled jobs in 1,973 s, 4,825 CPU-seconds and 214 s of GPU time, against
14,638 thread-seconds.  The GPU searched about 100 ns a node; the runs
waited for the three CPU threads and the work at the sets.  The full run
below is the measurement with all 14 cores.

### The full run of case II with `--gpu` (2026-12-11, records in `runs/gpu_full/`)

The run started on 2026-12-11 at 13:45:22, when the class run had ended,
and it ended at 21:03:25.  It ran the command of the run without the line
cap (`runs/nocap_full/run.sh`) with `--gpu` and 14 CPU threads.  Its
binary was built from `admis.rs`, `gpu_lib.rs` and `ckern_lib.rs` of this
folder as they are now (the sha256 sums are equal); copies of the three
sources are in `runs/gpu_full/`.

**The gate passes** (`runs/gpu_full/gate.sh`):

- The 5,406 lines of its job log equal the lines of the run without the
  GPU in every field but the seconds.
- It has 470,028,396 final sets, every one refuted, and his 75,177,701
  among them.  No completion is satisfiable, and none passes the node
  limit.
- The nodes of every depth and the two check values equal those of the
  run without the GPU.  Only the columns of children tried and of
  rejections differ, because with `--gpu` they count only the work on the
  CPU.

| | without the GPU | with the GPU | ratio |
|---|---|---|---|
| wall time | 76,030 s (21 h 07 min) | 26,284 s (7 h 18 min) | 2.89 |
| CPU time, user + system | 1,041,558 s (289.3 CPU-h) | 202,487 s (56.25 CPU-h) | 5.14 |
| GPU time | | 18,171 s (5.05 GPU-h) | |
| seconds of the jobs on their threads | 1,061,610 | 205,518 | 5.17 |
| CPU cores busy, on average | 13.7 | 7.7 | |

- The GPU took 1,063,546 subproblems in 346 batches.  It returned
  2,881,300,047 of the 2,896,155,411 sets; the CPU threads found the
  others above the hand-off.  No subproblem was searched on the CPU, and
  no batch failed.
- The GPU ran 1,750,099 dispatches.  98,313 of them (5.6%) ran again with
  fewer nodes, because their states, rows or sets did not fit.
- The GPU was busy for 69% of the wall time.  At 13:48 the CPU threads
  used 13.7 cores, and the GPU was 80% busy (`ioreg`).  After 20:50 they
  used less than 0.2 cores, and the GPU was 94 to 97% busy.
- Memory: 15.3 GB resident at most, 21.7 GB peak footprint.  The arena on
  the GPU takes 12 GB of it.
- Other load on the machine was not logged.  This session ran only short
  commands and, from 20:56 to 20:58, a compression on the efficiency cores
  at background priority.

## The root test in two programs

His root test was first added to ../leafreasons/leafreasons.rs
(`--root-only`, which writes the flag `rz` for a set the test drops); on
the 939,185 sets of case I' it leaves 146,319.  admis.rs has its own copy
(`--root-test`), which gives the same counts inside the search.

## Cases I and I' with the completion search (2026-12-11)

The last stage of the chain `../runs_after_nocap.sh` ran cases I and I'
with `--complete` (`runs/small_cases_complete.sh`, records in
`runs/small_cases/`).  It used 14 threads, from 13:38:43 to 13:45:13.
Its binary is built from the sources of the GPU run (`runs/gpu_full/`).
Without their code signatures, the two binaries differ only in their
16-byte build ID.

| case | nodes | sets that respect the kept rows | sets that pass the root test | refuted | satisfiable | completion nodes | CPU-s | wall s |
|---|---|---|---|---|---|---|---|---|
| I (k <= 12) | 6,975,195 | 20,880 | 3,580 | 3,580 | 0 | 231,648 | 67 | 21.5 |
| I' (k = 13) | 217,399,436 | 939,185 | 146,319 | 146,319 | 0 | 3,144,573 | 991 | 368.8 |

Both gates pass.  The sets that respect the kept rows are his leaves,
and the sets that pass the root test are his profiles (Gates 2 and 3).
The completion search refutes every one of them.  None passes the node
limit.  Case I' spent most of its time with 2 or 3 of its 107 jobs of
depth 3 left.  A deeper split (`--split 5`) would cut that tail.

## Printing a found scheme (2026-12-11, records in `runs/scheme_print_2026-12-11/`)

Greg asked whether the search would construct a scheme with 22 terms if
one existed.  It would: the completion search finds b and c for every term
of a set that it completes.  Before this change, admis only counted such a
set (field 12 of the job log).  Now it also prints the scheme and checks it
twice.

**The line.**  For each scheme found, admis writes one line on stderr.  With
`--schemes-out F`, it also appends the line to F.

    SCHEME n LABEL terms R kernel-check ok IsDecomp-check ok: a:b:c a:b:c ...

- n counts the schemes found.  Only the first 100 are printed.
- LABEL is `job J` in the search and `line L` in the mode `complete`.
- Each term is a:b:c.  Each factor is a 3 x 3 matrix as 9 characters, and
  character 3r+s is entry (r, s).
- kernel-check is the kernel's own test (`Solver::sol_ok` in
  `ckern_lib.rs`): the sum of the terms equals the target tensor in the
  coordinates of the kernel.
- IsDecomp-check is a second test, independent of the kernel (`is_decomp`
  in `admis.rs`).  It is the definition `IsDecomp` of Tomar's Lean files
  (lean/RootSound/Tensor.lean): for all i, j, j', k, k', i',

      sum over s of a_s(i,j) b_s(j',k) c_s(k',i')  =  1 if j = j', k = k' and i = i', else 0   (over F2)

The kernel copies the terms when it finds the scheme (`sol` in
`ckern_lib.rs`).  The search and its job logs do not change, and the
regate below checks this.

**The mode `complete`.**  `admis complete SETS [--maxnodes N]
[--schemes-out F]` runs the completion search on given sets of first
factors, one set a line (9-bit codes in decimal).  It writes a verdict for
each set.  First it gates `is_decomp`: the test must accept Laderman's
scheme and refuse a copy of it with one bit changed.

**The test** (`laderman_sets.txt`, `laderman_test.out`):

- The gate of `is_decomp` passes.
- Laderman's 23 first factors (the list LA of Tomar's
  lean/R22B/Corollaries.lean) complete in 25 nodes, and the printed scheme
  passes both checks.
- `check_scheme_lines.py` reads the printed line and checks `IsDecomp` from
  the text alone.  The check passes, and the first factors of the scheme
  are Laderman's 23.
- The 23 sets of 22 first factors that drop one of them are all refuted:
  19 by a hyperplane count and 4 by the root test.

**The regate** (`regate_ab.sh`; `regate_ab.launches.txt` and the files
`*.jobs` and `*.log`).  The flags are those of `../nocap_full/run.sh`,
on 2 threads.  Job 515 without the GPU (twice for each binary) and jobs
515 and 5357 with the GPU give the lines of the run without the line cap
(`../nocap_full/nocap_full.jobs`) in every field but the seconds.  No
scheme was found, and the file of `--schemes-out` stayed empty.

**The cost.**  The binary with the print and the binary of the GPU run
(`../gpu_full/admis_bin`, built before the print) ran in turn.  The load
average from other work was 1.5 to 2.5.  Each run has about 17 s of top
before its jobs.

| run | binary | CPU seconds (user + system) | seconds of job 515 |
|---|---|---|---|
| job 515 without the GPU, first pair | with the print | 70.61 | 52.90 |
| | before the print | 72.68 | 54.42 |
| job 515 without the GPU, second pair | with the print | 73.07 | 54.58 |
| | before the print | 73.00 | 54.96 |
| jobs 515 and 5357 with the GPU | with the print | 21.30 | 2.41 |
| | before the print | 21.57 | 2.41 |

The differences are under 3% and go both ways: the print costs nothing
measurable.  With the GPU, job 515 took 2.4 s on its thread, against
53 to 55 s without it.

Later on 2026-12-11, ipenum got the same print, and
`../classes/ckern_lib.rs` got the record of the solution (`sol` and
`sol_ok`).  The two copies of `ckern_lib.rs` are now the same file
(../classes/README.md, section "Printing a found scheme").

## What this does not include

Certificates and their checking: his proof records every discard of his
search and checks it in Lean.  Each discard here has a small witness (a
group element, a row, a count), but no such record is written yet.  A
refutation by the completion search leaves no record either.
