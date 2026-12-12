# The point: his 7,409,768 coset profiles in 3.8 CPU-hours (2026-12-09)

Theorem 3.1 of Tomar's paper (arXiv:2610.11823): if S is spanned by a
matrix of rank one, then R(S) >= 21.  His proof enumerates the coset
profiles of size 20, up to the stabilizer of S (order 1,152), and refutes
each by the completion search.  His enumeration (lineenum9qe, with a
linear program at every node) has 809,336,049 nodes and 7,409,768 leaves.
On this machine it costs 400 to 2,700 CPU-hours by the samples of
../enum/ (2.6 to 40 ms a node; the node LPs are the cost).

`ipenum.rs` is the search of ../admis/admis.rs for his instance format
(`inputs/e1g/ip_core.tar.zst` of rank333-f2-kernel, file `ip/ipns`:
R 20, 255 labels = the nonzero cosets of S, 416,943 rows, the group as
1,152 permutations of the labels).  **It finds 7,409,768 solutions, his
number of leaves, in 3.8 CPU-hours.**  With the completion search on every
solution the point costs 4.75 CPU-hours, and every solution is refuted
(the full run of 2026-12-10, below).

Build: `rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o ipenum`.
The binary of every run below is byte-identical to a fresh build of this
source, except the full run with the kernel inside, which uses the ipenum
of ../classes.

## The instance

A solution is a multiset of 20 labels with m(U) <= cap(U) for every row
U; a row is a subspace of A/S given by its nonzero cosets.  The labels
fall into six orbits under the group (`inspect_ip.py`):

| orbit | labels | ranks of the two matrices of a coset | how often a label can occur |
|---|---|---|---|
| 0 | 36 | 3 and 3 | 1 |
| 1 | 9 | 2 and 2 (the lines of the orbit of L_0) | 0 |
| 2 | 72 | 2 and 2 | 1 |
| 3 | 96 | 2 and 3 | 1 |
| 4 | 36 | 1 and 2 | 1 |
| 5 | 6 | 1 and 1 | 2 |

His order of the labels (`ip/oP1_tighta`) is orbit 5, 4, 2, 3, 0.

## The search

As in admis.rs: per level the pool of elements that can still be taken,
the rows that can still bind with what is left of their capacity, and the
group elements that can still make a completion non-canonical.  No LP.
New here:

- a multiset is a set of copies of its labels: the copies of a label are
  neighbours in the order, and a copy can be taken only right after the
  copy before it.  The smallest sorted sequence of an orbit is then the
  smallest set, by the rule of the paper's Section 6;
- a group element leaves the list when no later element can have an image
  at or below its first difference (a table of suffix minima), so the
  order of the labels is free: it need not follow the orbits.

## What was measured, in order

1. **His program without the LP** (`runs/his_program_no_lp_36_light_jobs.txt`):
   on 36 of his light jobs the node count grows 2.2 times in all (1.0 to
   4.3 times a job, one job 17 times), and a node still costs about 1.1 ms.
   His estimator (`--estimate`, random dives) is useless here: 200,000
   dives never reach a leaf.
2. **Gate with his order** (`runs/gate_his_order_5_jobs.*`): five of his
   frontier jobs give his leaves (0, 1,878, 0, 1, 0) and node counts within
   1% of his program without the LP.  The canonicity test agrees with the
   definition on every 500th of 8.9 million tests.  But a node costs 0.17
   to 0.53 ms, because 10,000 to 50,000 rows can still bind where the
   nodes are, and the job with 1,878 leaves needs 2,802,101 nodes against
   his 162,692 with the LP.
3. **What a solution is made of** (`composition.py`,
   `runs/composition_*.txt`): 15 to 20 of its 20 elements come from orbits
   4 and 5 (42 labels), at most 5 from the other 204 labels (one or two in
   93% of 623,654 solutions drawn from 300 random jobs).
4. **The big orbits first** (`--orbit-order 0,3,2,4,5`): the few elements
   from the big orbits are chosen at the top of the tree, and the rest
   come from 48 copies, where the pool is small and the row lists are
   short.  A sample of 200 of the 5,693 depth-4 jobs estimated 3.4
   CPU-hours and 6.5 million solutions (`runs/big_orbits_first_sample200.*`).
5. **The full run** (`runs/big_orbits_first_full.*`): all 5,693 jobs,
   1,430,515,064 nodes, **7,409,768 solutions**, 1,395 s on 10 threads,
   13,618 s user and 19 s system time = 3.79 CPU-hours, peak memory
   188 MB.  That is 1.8 times his nodes at 9.5 microseconds each.  At
   depths 10 to 15, where the nodes are, 2,000 to 500 rows can still bind.

What the count shows: the number of orbits of solutions, found with
another order than his, so the representatives differ from his.

## The completion search on the solutions

`../leafreasons` with `--E 1` (the quotient by the point spanned by e11).
Positive controls (`runs/completion_positive_controls.txt`): for the two
rank-one first factors that a known 23-term scheme uses twice, the 21
other first factors are found satisfiable.  30,000 solutions drawn from
300 random jobs (`runs/completion_30000_solutions.log`): all UNSAT, none
over the node limit, 14.3 nodes a solution, 53% refuted at the root, 1.33
ms a solution.  The 7,409,768 solutions then cost about 2.7 CPU-hours
with that program.

Enumeration and completion of the point: about 6.5 CPU-hours by these
two programs.

### The full run with the kernel inside (2026-12-10)

`run_point_complete.sh` runs the enumeration of step 5 with the
completion kernel of ../kernel inside (the ipenum of ../classes with
`--complete --E 1`): every solution is refuted on the spot, and a
solution over 1,000,000 completion nodes would go to the standalone
kernel.  Records: `runs/full/`.

- 5,693 jobs; 1,430,515,064 nodes and the check value bbe4c191a5e71136,
  both as in the enumeration run of step 5;
- **7,409,768 solutions, his number of leaves; every one is refuted, none
  is completed, none passes the node limit** (`runs/full/results.txt`:
  GATE ok);
- 108,520,005 completion nodes, 14.6 a solution; 57% of the solutions
  need at most one node;
- 1,648 s on 14 threads (10 performance and 4 efficiency cores), 17,079 s
  user and 16 s system time = **4.75 CPU-hours**, peak memory 309 MB.
  A job of 4 threads ran beside it.

Since 2026-12-11, the ipenum of ../classes prints each scheme that its
completion search finds, with two checks (../classes/README.md, section
"Printing a found scheme").  Here a scheme would be a decomposition of
the quotient by the point with 20 terms.  The run above came before the
print, and it completed no solution.  Since 2026-12-12,
../kernel/ckern.rs prints such schemes too.  It takes the solutions over
the node limit, and the run above had none.

## A second instance: plane class 460

The IP of class 460 (`ip/hcap/run/c460/ipns`: R 19, 63 labels, labels
that can occur twice, a group of 48), with his order
(`runs/class460_gate.log`): 2,037,189 solutions, his number of leaves,
from 10,989,005 nodes in 3.7 CPU-seconds.  His enumeration of this class
has 7,248,463 nodes and takes 57 CPU-seconds here without its leaf
certificates (../enum/README.md).  The canonicity test agrees with the
definition on every 1,000th of 22.4 million tests.  So this program also
serves the class and cap IPs; there the cost is not the enumeration but
the completion search at the leaves.

## The principle, twice now

In the rank-22 search and here, the elements that make up most of a
solution lie in a small part of the ground set (the 49 matrices of rank
one; the 42 cosets with a matrix of rank one).  His orders take that part
first.  Taking it last puts the few other elements at the top of the tree
and leaves a small pool below, and the search needs no bound beyond the
rows themselves.

## Not included

Certificates for the discards and for the refutations of the
solutions.  The option `--dual` of the scratch copy
(a greedy bound over several rows) is not in this source: it was not
needed and is not tested.
