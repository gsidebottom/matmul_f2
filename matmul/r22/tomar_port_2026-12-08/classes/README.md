# The class raises with ipenum and ckern: a first measurement (2026-12-09, night)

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

## Estimate, to be replaced by runs

Line classes about 92 CPU-hours (487: 54, 490: 32, 485: 6), plane classes
20 to 38: about 110 to 130 for the class raises.  None of this is a full
run; the machine is on the rank-22 search.

## What these 21 classes do not cover (found 2026-12-10)

The paper raises 111 classes: 88 by enumeration (its Table 2: 1 point, 3
lines, 27 planes, 36 classes of dimension 4, 21 of dimension 5) and 23 by
monotonicity.  The 21 classes here are the large ones: their node and
leaf sums equal the table's row for lines and all but 1,040,154 nodes and
180,973 leaves of its row for planes, 6,180,960,325 of the leaves in all
(99.7%).  The other 66 enumerations (9 planes, 36 of dimension 4, 21 of
dimension 5) have 48,170,436 nodes and 16,528,928 leaves: a few
CPU-minutes.  But there are no instance files for them here.  His first
repository holds 57 of them as Lean constants only
(`lean/E1/IP_e<c>.lean`, written by enum/e1consts.py from `c<c>/ipns`),
among them 303 and 321, the "crowns" of the kernel proof.  They need a
decoder or a generator from the table.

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
