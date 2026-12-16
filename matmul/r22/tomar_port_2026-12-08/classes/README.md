# The class raises with ipenum and ckern

A first measurement on 2026-12-09 at night, the 66 small classes on
2026-12-10, and the full run of the 21 large classes from 2026-12-10 21:32
to 2026-12-11 13:38 (the last section).

The 21 class enumerations of his kernel proof (rank333-f2-kernel,
inputs/e1g ip_classes: 18 plane classes and the line classes 485, 487,
490) have 2.9955e10 nodes and 6.181e9 leaves in his run
(inputs/classes/rootjobs.tsv; `runs/his_totals_per_class.txt`).  The line
classes hold 5.21e9 of the leaves.

`ipenum.rs` here is ../point/ipenum.rs with the kernel inside
(`ckern_lib.rs`, the library part of ../kernel/ckern.rs): with
`--complete --E <basis>` every solution goes to the completion search on
the spot.  Build: `rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o ipenum`.

## Gate

Plane class 460, his order, whole class
(`runs/class460_enumerate_and_refute.log`): 2,037,189 solutions, his
number of leaves, all 2,037,189 refuted inside, 50,551,201 completion
nodes, 138 CPU-seconds.  His enumeration with gen7 certificates took 594
CPU-seconds here.

## First measurement, his orders (`measure_classes.sh`, `runs/measure_his_order.out`)

600 random jobs a class, 30 s (150 s for the line classes), cost a leaf
scaled by his leaf counts: 18 plane classes about 38 CPU-hours, the three
line classes about 284 (485: 24, 487: 199, 490: 61).  Two warnings.  The
samples are small and stop at a time limit, so they are biased; and with
his order my enumeration, which has no LP, wastes nodes: 6 to 360
enumeration nodes a leaf against his 3.5 to 5.5.  One sampled leaf of
class 420 passed 3,000,000 completion nodes.

## The order again (`freq_order.py`, `runs/class487_two_orders.txt`)

Labels sorted by how often they occur in sampled solutions, the rarest
first.  Line class 487, 600 random jobs run to the end, enumeration only:
nodes cost 0.86 microseconds against 6.5 with his order (76 to 130 rows
can bind at depths 13 to 15, against 380 to 1,030), with 18 nodes a leaf
against 5.4.  Scaled by his leaf count: about 11 CPU-hours for the
enumeration of class 487.  With the completion search at 23 nodes a leaf
the class comes to about 54 CPU-hours, not 199.

## Estimate before the runs

Line classes about 92 CPU-hours (487: 54, 490: 32, 485: 6), plane classes
20 to 38: about 110 to 130 for the class raises.  None of this is a full
run; the machine is on the rank-22 search.  The full run (last section)
measured 152.6 CPU-hours: 487 took 52.9, 490 48.4 and 485 16.5.

## The 66 small classes (2026-12-10)

The paper raises 111 classes: 88 by enumeration (its Table 2: 1 point, 3
lines, 27 planes, 36 classes of dimension 4, 21 of dimension 5) and 23 by
monotonicity.  The 21 classes above are the large ones: their node and
leaf sums equal the table's row for lines and all but 1,040,154 nodes and
180,973 leaves of its row for planes, 6,180,960,325 of the leaves in all
(99.7%).  The other 66 enumerations are 9 planes, 36 classes of dimension
4 and 21 of dimension 5.  In his run they have 48,170,436 nodes and
16,528,928 leaves.

### Their instances (`decode_lean_ip.py`)

His repositories hold no instance files for the 66.  His first
repository, rank333-f2, holds them as Lean constants:

- the 57 classes of dimension 4 and 5: `lean/E1/IP_e<c>.lean` gives the
  size R of a solution, the vector and the bound of every label, and the
  group; `lean/RT/Tab_e<c>.lean` gives the rows;
- the 9 planes: `lean/HCap/IP_h<c>.lean` gives R, the vectors and the
  bounds; the rows and the group are two binary tables of his data
  archive (`rank333-f2-v1.0-data-lean.tar.zst`, Zenodo record 23236154).

An instance has one row for every subspace U with E < U < A, with the
capacity that his class table gives U: 65 rows over 15 labels in
dimension 5, 372 rows over 31 labels in dimension 4, 2,823 rows over 63
labels for a plane.  The bound of a label is the capacity of its
one-label row.

`decode_lean_ip.py` writes an instance in his text format, with the Lean
labels, which are in his order.  It checks what it reads:

- the labels are the nonzero cosets of E, each once;
- every row is a subspace that contains E;
- the bound of a label is the capacity of its one-label row;
- the group table is closed under composition and keeps the bounds and
  the family of rows;
- every file of the archive has the sha256 of his `data/lean/INDEX.tsv`;
- for the 57 classes, the rows equal the slot tables of his archive bit
  for bit: 14,757 slots (`runs/small/decode_66_small_classes.log`).

**Gate of the decoder.**  His 21 large classes exist in both forms.  For
each of them the decoded instance equals his text instance: the label
vectors, the label bounds, every row with its dimension and capacity, and
the group (`runs/small/decode_gate_21_large_classes.log`).  Class 460
through ipenum gives 10,989,005 nodes, 2,037,189 solutions and the same
check value from both instances
(`runs/small/decode_gate_class460_ipenum.txt`).

### The run (`run_small_classes.sh`, records in `runs/small/`)

For each class: ipenum with his order and `--complete`, with a limit of
1,000,000 nodes for the completion search inside; then the standalone
kernel on the solutions over that limit, with a limit of 2e9.

| dimension | classes | solutions | his leaves | enumeration nodes | completion nodes inside | over the limit inside | CPU-seconds |
|---|---|---|---|---|---|---|---|
| 5 | 21 | 349,120 | 349,120 | 1,357,024 | 663,499,754 | 60 | 1,438 |
| 4 | 36 | 15,998,835 | 15,998,835 | 59,887,210 | 5,207,172,360 | 151 | 11,557 |
| 3 | 9 | 180,973 | 180,973 | 3,073,452 | 3,860,202 | 0 | 16 |

**All three gates pass** (`runs/small/gates.txt`): each sum of solutions
equals his number of leaves, and every solution is refuted.  The kernel
refuted all 211 solutions over the limit; none is completed and none
passes 2e9 nodes.  `runs/small/results.txt` has one line for each class.

The cost is 13,011 CPU-seconds, 3.61 CPU-hours, on 4 threads beside
14-thread runs.  The cost is in the completion search, not in the
enumeration:

- in dimension 5 a solution needs 1,900 completion nodes on average;
- classes 303 and 321 hold 10,376,051 of the solutions and 76% of the
  CPU time (4,834 and 5,040 CPU-seconds).  In his route table
  (`data/classes/routes.tsv` of rank333-f2) they are the two classes of
  the tier `leaf-native`; the other 55 are of the tier `leaf`.

Classes 422, 438 and 445 have no solution.

What the gates show: three sums.  His leaf counts by class are not in his
repositories, so the sums alone do not exclude two errors that cancel
inside one dimension.  Class by class, the decoder is gated on the 21
large classes only, and those use the format of the 9 planes.  For the
format of the other 57 classes the evidence is the equality of his two
copies of the rows, the checks listed above, and the two sums.

## Leaves that the completion search does not refute (`--hard-out FILE`)

With a node limit (`--maxnodes`), a solution that passes it, or one that
the search completes, goes to FILE as a line of label vectors, the format
that ../kernel/ckern reads.  A job's lines are written before its line in
the job log, so a finished job has them in the file; a job that is run
again writes them again.  Gate on 150 random jobs of class 460 with the
limit at 40 nodes (`runs/hard_out_gate_460_*.log`): 1,227 solutions over
the limit, 1,227 lines, all refuted by ckern in 183,175 nodes; with the
116,494 nodes inside less 41 for each stopped search this is 249,362, the
node total of the same jobs without a limit.

`make_orders.sh` prepares the rarest-first order of every class from a
small sample and cross-checks the canonicity test with it.

## The 21 large classes, the full run (`run_classes.sh`, records in `runs/full/`)

The run started on 2026-12-10 at 21:32:07, after the point, and ended on
2026-12-11 at 13:38:41.  It used 14 threads.  For each class,
`run_classes.sh` does four steps:

1. It runs a short pilot of up to three label orders and keeps the order
   with the least CPU time a solution.
2. It runs the whole class with that order and `--complete`, with a limit
   of 1,000,000 nodes for the completion search inside.
3. It gives the solutions over that limit to the standalone kernel, with
   a limit of 2e9 nodes.
4. It writes one line in `runs/full/results.txt`.

The jobs are the nodes of depth 6 for the 18 plane classes and of depth 5
for the three line classes 485, 487 and 490.

**All 21 gates pass.**  In every class, the number of solutions equals his
number of leaves (`runs/his_totals_per_class.txt`), and every solution is
refuted.  Inside the runs, 56 solutions passed the node limit, and the
kernel refuted all 56.  No solution is completed, and none passes 2e9
nodes.  The 21 sums add up to 6,180,960,325, his number of leaves of the
21 classes.

| class | jobs | solutions = his leaves | refuted inside | over the limit, refuted by the kernel | completion nodes inside | thread-s | CPU-s | wall s | gate |
|---|---|---|---|---|---|---|---|---|---|
| 460 | 3,201 | 2,037,189 | 2,037,189 | 0 | 50,551,201 | 171 | 154 | 33 | ok |
| 420 | 10,226 | 1,876,295 | 1,876,265 | 30 | 978,417,127 | 3,898 | 3,164 | 404 | ok |
| 463 | 11,645 | 5,856,893 | 5,856,893 | 0 | 110,470,903 | 381 | 306 | 49 | ok |
| 469 | 26,855 | 18,655,763 | 18,655,763 | 0 | 475,048,887 | 1,380 | 1,245 | 265 | ok |
| 450 | 136,766 | 22,584,847 | 22,584,847 | 0 | 525,282,319 | 2,269 | 1,952 | 167 | ok |
| 451 | 298,268 | 24,688,377 | 24,688,377 | 0 | 712,596,791 | 2,870 | 2,563 | 219 | ok |
| 472 | 53,461 | 42,654,352 | 42,654,352 | 0 | 1,448,317,243 | 4,433 | 4,358 | 856 | ok |
| 475 | 239,513 | 51,779,481 | 51,779,481 | 0 | 2,667,901,981 | 9,161 | 8,942 | 661 | ok |
| 464 | 346,441 | 54,055,064 | 54,055,064 | 0 | 1,963,291,938 | 7,217 | 7,130 | 523 | ok |
| 455 | 245,423 | 56,698,002 | 56,698,001 | 1 | 2,706,877,180 | 9,840 | 9,729 | 2,166 | ok |
| 465 | 95,404 | 57,337,056 | 57,337,055 | 1 | 1,597,140,989 | 5,158 | 4,982 | 511 | ok |
| 471 | 112,786 | 63,611,371 | 63,611,371 | 0 | 2,266,361,630 | 7,272 | 7,023 | 521 | ok |
| 458 | 342,075 | 64,147,755 | 64,147,755 | 0 | 2,357,224,353 | 9,553 | 8,544 | 694 | ok |
| 473 | 91,020 | 68,068,182 | 68,068,182 | 0 | 2,160,641,452 | 6,597 | 5,678 | 473 | ok |
| 456 | 105,607 | 72,687,930 | 72,687,930 | 0 | 2,794,772,785 | 10,204 | 8,612 | 732 | ok |
| 470 | 342,652 | 81,491,544 | 81,491,542 | 2 | 4,094,133,131 | 17,706 | 14,473 | 1,280 | ok |
| 476 | 133,501 | 82,650,719 | 82,650,719 | 0 | 2,957,803,711 | 10,652 | 8,837 | 764 | ok |
| 454 | 852,065 | 198,184,074 | 198,184,074 | 0 | 7,570,502,714 | 30,045 | 25,575 | 2,179 | ok |
| 485 | 21,382 | 429,675,114 | 429,675,095 | 19 | 12,924,692,694 | 59,767 | 59,227 | 14,067 | ok |
| 490 | 38,166 | 2,323,373,706 | 2,323,373,704 | 2 | 37,489,539,950 | 177,163 | 174,225 | 15,554 | ok |
| 487 | 54,907 | 2,458,846,611 | 2,458,846,610 | 1 | 39,921,121,532 | 181,091 | 190,468 | 16,420 | ok |
| all 21 | 3,561,364 | 6,180,960,325 | 6,180,960,269 | 56 | 127,772,690,511 | 556,828 | 547,185 | 58,537 | |

"thread-s" is the sum of the seconds of the jobs on their threads.
"CPU-s" is user plus system time from `/usr/bin/time`.  "wall s" is the
elapsed time of the class run.  For class 487, CPU-s and wall s add the
run of job 639 in parts (below), which ran beside the class run.

**Cost: 549,378 CPU-seconds, 152.6 CPU-hours.**

- The class runs took 547,185 CPU-seconds, the 43 pilots 1,504 and the
  kernel on the 56 hard solutions 689.
- About 9,600 CPU-seconds (2.7 CPU-hours) of the class run of 487 went
  to its first run of job 639, which was stopped (below).
- The three line classes took 423,920 CPU-seconds (117.8 CPU-hours, 77%).
  They hold 5.21e9 of the 6.18e9 solutions.
- The cost is in the completion search: 127.8e9 nodes inside, 20.7 a
  solution.  A solution costs 89 microseconds on average.

**Elapsed time: 16 h 07 min.**  On average 9.5 of the 14 cores were busy.
In many classes, a few large jobs ran alone at the end: class 485 used
4.2 cores on average, and class 455 used 4.5.  With all 14 cores busy,
152.6 CPU-hours take about 11 hours.  A split that cuts large jobs again,
as for job 639 below, removes these tails.

The kernel ran each hard file of these classes on one thread, 689 s of
the elapsed time in all.  Since 2026-12-12 it shares the instances of a
file among its threads, and the 7 files take 233 s on 14 threads
(../kernel/README.md, section "One instance at a time").

**Job 639 of class 487** (`runs/full/j639/`, with its own README).  At
13:05, class 487 had finished 54,906 of its 54,907 jobs.  Job 639 had run
alone on one thread for about two and a half hours.  It was run again from
its 6,050 nodes of depth 9, on 13 threads, in 24 minutes and 18,362
CPU-seconds.  Before that run, the same cut gave exact counts on four
finished jobs.  The parts have 138,077,035 solutions, all refuted.  With
the other 54,906 jobs, this is his number of leaves.  One line with the
sums of the parts went into `runs/full/c487.jobs`, with a 12th field that
names its source.  Then the first run of job 639 was stopped, and
`run_classes.sh` wrote the gate line of class 487 from the job log.

**The job logs.**  `runs/full/cNNN.jobs` has one line for each job of
class NNN, 188.8 MB for the 21 classes.  The repository stores them
compressed with zstd, as `runs/full/cNNN.jobs.zst` (39.7 MB), and git
ignores the plain files.  `run_classes.sh` and the gates read the plain
files.  To write them again, run `zstd -d -k runs/full/c*.jobs.zst` in
this folder.

## Printing a found scheme (2026-12-11, records in `runs/scheme_print_2026-12-11/`)

With `--complete`, ipenum gives every solution of the IP to the
completion search.  Before this change, it only counted a solution that
the search completed (field 9 of the job log) and wrote it to the file
of `--hard-out`.  Now it also prints the scheme and checks it twice, as
admis does (../admis/README.md, section "Printing a found scheme").

**What a scheme is here.**  The target of the completion search is
<3,3,3> with the first factor taken modulo E.  E is the subspace that
the matrices of `--E` span.  A scheme is a decomposition of this quotient
whose first factors are the R matrices of the solution.  With `--E 0`,
E = {0} and the target is <3,3,3> itself.

In the runs of the point and the classes, a found scheme would show that
the quotient has a decomposition with R terms.  Then the bound of that
class would not rise.  Those runs completed no solution.

**The line.**  For each scheme found, ipenum writes one line on stderr.
With `--schemes-out F`, it also appends the line to F.

    SCHEME n LABEL terms R E e1,e2,... kernel-check ok IsDecomp-mod-E-check ok: a:b:c a:b:c ...

- n counts the schemes found.  Only the first 100 are printed.
- LABEL is `job J` for a job.  It is `top` for a solution that the top
  of the search finds before the jobs, as with `--split 0`.
- E lists the matrices of `--E` as 9-bit codes in decimal.
- Each term is a:b:c.  Each factor is a 3 x 3 matrix as 9 characters,
  and character 3r+s is entry (r, s).  The first factors a are the
  matrices of the solution, as the IP lists them.
- kernel-check is the kernel's own test (`Solver::sol_ok` in
  `ckern_lib.rs`): the sum of the terms equals the target of the kernel,
  in the coordinates of the kernel.
- IsDecomp-mod-E-check is a second test (`is_decomp_mod` in
  `ipenum.rs`).  It does not use the kernel or its coordinates.  It is
  the definition `IsDecomp` of Tomar's Lean files
  (lean/RootSound/Tensor.lean) taken modulo E.  Each equation of
  `IsDecomp` is weighted by a matrix P and summed over (i, j).  P must
  satisfy <P, e> = 0 for each e in E, where <P, a> is the sum of
  P(i,j) a(i,j) over F2.  For every such P and all j', k, k', i':

      sum over s of <P, a_s> b_s(j',k) c_s(k',i')  =  P(i',j') if k = k', else 0   (over F2)

  These equations hold exactly when the sum of the terms and <3,3,3>
  differ by a tensor whose first factors lie in E.  The test tries all
  512 matrices P.  With E = {0}, every P counts, and the 9 matrices P with
  one entry give `IsDecomp` itself.

**The gate of the check.**  Before a search with `--complete`, ipenum
tests `is_decomp_mod` on Laderman's scheme reduced mod 2 (the lists LA,
LB and LC of Tomar's lean/R22B/Corollaries.lean).  The test must accept
the scheme with E = {0} and refuse a copy with one bit changed.  The test
must also accept the scheme without its term whose first factor is the
matrix 1, modulo <1>.  It must refuse that shorter scheme with E = {0}
and with E = <2>.  If one of the five cases fails, ipenum stops.
Otherwise the log gets the line "gate of the check of found schemes ...:
ok".

**The test** (`make_laderman_ips.py`, `run_laderman_test.sh`,
`laderman_test.out`).  `make_laderman_ips.py` writes IPs from Laderman's
first factors.  Each label has the cap of its multiplicity, and there is
no group.  When R is the sum of the caps, the one solution is the list
of first factors.  Each test ran the new binary and the binary built
from `ipenum.rs` before the print (`ipenum_old_bin`), on 2 threads.

| test | IP | E | R | solutions | completed | completion nodes |
|---|---|---|---|---|---|---|
| 1 | `lad_r23.ip`, `--split 0` | {0} | 23 | 1 | 1, label `top` | 25 |
| 2 | `lad_r23.ip` | {0} | 23 | 1 | 1, label `job 0` | 25 |
| 3 | `lad_r22.ip` | {0} | 22 | 23 | 0 | 4 |
| 4 | `lad_e1_r22.ip` | <1> | 22 | 1 | 1 | 32 |
| 5 | `lad_e1_r22_cosets.ip` | <1> | 22 | 1 | 1 | 53 |
| 6 | `lad_e12_r21.ip` | <1, 2> | 21 | 1 | 1 | 4,516,450 |
| 7 | `lad_e124_r20.ip` | <1, 2, 4> | 20 | 1 | 1 | 39 |

Tests 2 to 7 used `--split 5`.  The IP of test 5 has the first factors
as cosets of <1>, as in the IP of the point.  Each coset is given by its
representative with entry (0,0) = 0.  The cap is 2 where two first
factors share a coset.

- In tests 1, 2 and 4 to 7, the new binary printed one scheme.  Both
  checks passed.  The schemes file of each test holds the same line.
- `check_scheme_lines.py` checks each printed line from the text alone,
  a third way.  It forms the sum of the terms plus <3,3,3> over F2.  For
  every (y, z), Gaussian elimination shows that the vector over x lies
  in E.  The first factors of each scheme are the solution of its IP.
  All six schemes pass.
- Test 3 holds the 23 sets that drop one of Laderman's first factors.
  All 23 are refuted, and no scheme is printed.
- The old and new binaries gave the same nodes, solutions, check value,
  completion counts and completion nodes in every test.
- Test 6 took 19.7 s, the others under 0.1 s.  A first version of the
  test used the subspace <161, 68, 10> of class 460, which holds none of
  Laderman's first factors.  Its 23 terms are 4 more than the 19 of the
  class.  The completion search did not finish in 2 minutes, and the test
  was stopped and replaced by tests 6 and 7.

**The regate** (`regate_ab.sh`, `compare_jobs.py`; records
`regate_ab.launches.txt`, `compare_jobs.out` and the files `*.jobs`,
`*.hard` and `*.log`).  The flags are those of the full runs
(`run_classes.sh`, `run_small_classes.sh` and
`../point/run_point_complete.sh`), on 10 threads.  The runs:

- class 460 in full, twice with each binary: 3,201 jobs and 2,037,189
  solutions, his number of leaves;
- class 420, jobs 6756 to 6758: 10,068 solutions, 3 of them over the
  node limit;
- the small class e159 in full: 113 jobs and 986 solutions, 1 of them
  over the node limit;
- the point, jobs 0 to 99: 10,553 solutions.

In all 10 runs, each job line equals the line of the same job in the
full run, in every field but the seconds.  No solution was completed,
and the file of `--schemes-out` stayed empty.  The solutions over the
node limit are the same for both binaries.  Each of them is a line of
the hard file of the full run.  `compare_jobs.py` reads the job logs of
the full class runs from their copies `runs/full/c*.jobs.zst`, with
zstd, as git keeps only those.

A first start on the 4 efficiency cores, beside a timed run of another
session, was stopped after its first run.  The regate then ran again
from the start, when the machine was free.

**The cost.**  The binary with the print and the binary before the print
ran in turn.

| run | binary | CPU seconds (user + system) | instructions retired | cycles |
|---|---|---|---|---|
| class 460, first pair | with the print | 142.25 | 1.97096e12 | 5.546e11 |
| | before the print | 143.72 | 1.97098e12 | 5.595e11 |
| class 460, second pair | with the print | 143.32 | 1.97091e12 | 5.573e11 |
| | before the print | 147.44 | 1.97098e12 | 5.640e11 |
| class 420, 3 jobs | with the print | 30.65 | 3.83737e11 | 1.209e11 |
| | before the print | 31.05 | 3.83737e11 | 1.223e11 |
| small class e159 | with the print | 18.43 | 2.44510e11 | 7.299e10 |
| | before the print | 18.02 | 2.44519e11 | 7.140e10 |
| the point, jobs 0 to 99 | with the print | 116.27 | 1.20262e12 | 4.184e11 |
| | before the print | 117.46 | 1.20268e12 | 4.125e11 |

The instructions agree within 0.01%.  The CPU times differ by less than
3%, in both directions.  So the print costs nothing measurable.  During
the last five runs, a job of another session used one core
(`regate_ab.launches.txt`).

`ckern_lib.rs` here is now the same file as `../admis/ckern_lib.rs`.
`../kernel/ckern.rs`, the standalone kernel, takes the solutions over the
node limit.  Since 2026-12-12 it also prints each scheme that it finds,
with two checks (../kernel/README.md, section "Printing a found
scheme").

## The class of every row (`rowcls.rs`, `class_table.tsv`, 2026-12-15)

Stage R3 of the proof of premise 1 (`../verus_ckern/PLAN_reduction.md`)
needs, for every row of a capacity table, a reason for its capacity.
A row is a subspace U of the 3x3 matrices with a capacity.  Its reason is
the class c of U in Wang's table of 496 classes, and a group element g
with g(U) = K_c, the representative of the class: then a bound of the
class is a bound of U.  Tomar's Lean row table holds the same two things
for each row (lean/RT/Defs.lean of rank333-f2).  Here a separate
program finds them, and the verified ladder checks them
(`../verus_ckern/src/ladder.rs`).

**The class table** (`decode_class_table.py`, `class_table.tsv`).  His
Lean development holds the table of the search at rank 22 as one number
(RT.K3eD_Cls.CL): for each class, functionals that span the annihilator
of the representative, and his bound.  The decoder writes one line a
class, with the bound of Rudich and Rousseau (HC/RRData.lean) beside it.
- 496 classes: 1, 3, 14, 68, 162, 162, 68, 14, 3 and 1 of dimension 0
  to 9.
- 111 classes have a bound above RR's.  They are his 111 raised classes
  (HC/Asm.lean), and the bounds equal those of his route table for the
  110 classes that it lists.
- For each of the 87 class IPs here, the span of the vectors of `eb` is
  the representative of its class, and the table's bound is R + 1.  The
  point's E, {0, 1}, is the representative of class 492.

**The search** (`rowcls.rs`, not verified).  For a subspace U it tries
the classes with the dimension and the rank counts of U.  It takes an
element u of U and writes g = h_k s h_u^-1: h_x sends the base matrix of
the rank of u to x, k is an element of K_c of that rank, and s is in the
stabilizer of the base matrix (1,152, 192 or 336 elements).  It checks
each g that it returns from the definition.

**Results** (`run_rowcls.sh`, records in `runs/rowcls/`).

| table | rows | with a class | classes | bound at most RR's | needs a raise | above the table's bound |
|---|---|---|---|---|---|---|
| kept table of the search at rank 22 | 3,781,613 | all | 231 | 2,278,167 | 1,462,454 | 40,992 |
| the 88 IPs | 595,806 | all | | 539,013 | 56,793 | 0 |

- The bound that a row needs is 22 minus its capacity in the kept table,
  and R minus its capacity in an IP.  One row of an IP needs the bound 0.
- The 40,992 rows above the table's bound are the rows of five classes:
  363, 375, 400, 409 and 452, with the capacities 3, 4, 2, 3 and 1.  They
  are the five classes of his paper for which the capacity comes from the
  capacities of the subspaces inside, for distinct first factors
  (Section 6.1).  His Lean table calls them the closure classes 496 to
  500, with the same capacities.  Stage R4 proves them.
- 29 of the 88 IPs need no raise: all their rows have RR's bound.  The IP
  of class 487 needs the most, 81 raised classes.
- `rowcls mono`: 23 raised classes lie in a class of larger dimension
  with at least their bound.  They are his 23 classes raised by
  monotonicity, each with the larger class of his route table.  No class
  with an IP has such a larger class.
- The search takes 8 s for the kept table on 10 threads (44 CPU-seconds
  with the read), and 1 s for the largest IP, the point's 417,198 rows.
- `rowcls points` and `rowcls closure` write the witnesses of stage R4.
  The 511 points: 49, 294 and 168 of them in the classes 492, 493 and
  494.  The closure classes: the lines and planes inside each
  representative, with their classes.  These are 50 subspaces in each
  of the four classes of dimension 4 (35 lines and 15 planes), and the
  7 lines of class 452.
