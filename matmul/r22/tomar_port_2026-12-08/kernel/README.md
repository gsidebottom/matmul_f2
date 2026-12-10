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

## Not included

Certificates: his gen7 writes a certificate for every leaf, which Lean
checks.  ckern writes none.
