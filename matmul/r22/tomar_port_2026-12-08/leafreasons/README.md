# Why does a leaf die?  Reasons of completion-search refutations (2026-12-09)

A leaf of one of Tomar's coset-profile enumerations (class raises, plane caps,
line cap) is a multiset of L cosets of a subspace E.  His completion search
(rank333-f2/cpp/tsolve/tsolve4.cc; gen7 with certificates) refutes each leaf
on its own, and those refutations are the larger part of the cost of the
enumerations (doc/matmul_plan.md, entry of 2026-12-09).

`leafreasons.rs` is the same search (same rules, same branching), with a
record of what each refutation USED: the terms it branched on (a multiset M
of cosets) and the functionals X whose count u_X = #{t : X(a_t) = 1} it
relied on (a set U).

**Claim.**  If a refutation of profile P used (M, U), then every profile P'
that contains M and has u_X(P') <= u_X(P) for all X in U is refuted by the
same tree.  Every rule gets stronger when a count drops: rank(Res_X) <= u_X
fails sooner, a tight X stays tight or fails, a slack-1 X becomes tight; the
residuals along the tree depend only on the terms of M.  So (M, U, counts)
is a reusable reason, and so is each image of it under the stabilizer of E.

The claim is checked, not assumed (gates below).  A reason is minimised
greedily: drop a functional, or allow one more on its count, or drop a term,
as long as a search restricted to the reason still refutes its own profile.

Build: `rustc -O -C target-cpu=native leafreasons.rs -o leafreasons`.

## Gates

1. Same search as his: on 20,000 leaves of class 460, verdicts and node
   counts equal tsolve4's on every leaf (203,610 nodes in all).
2. His 13 positive controls (rank333-f2/data/checks/controls, and
   Laderman's scheme) come out satisfiable with his node counts, and the
   solutions found verify against the tensor.
3. Every stored reason refutes its own profile from its premise alone
   (a search restricted to M and U, with each count set to the largest the
   premise allows): no failure in any run.
4. Covered leaves are refuted again from the covering reason alone, one in
   20 (one in 1 for cap 436): 13,856 + 11,011 + 7,731 + 283 replays, no
   failure.
5. Real satisfiable leaves: cap 436 has leaves with decompositions.  With
   reasons learned from the 1,146 refuted leaves of the two jobs that hold
   them, none of the 83 satisfiable leaves is covered
   (runs/c436_soundness.txt).  In every applied run, no covered profile is
   other than UNSAT.

## Results

| run | leaves | killed by a stored reason | search nodes saved |
|---|---|---|---|
| class 460 (plane), job 16, learning in file order | 293,008 | 94.6% | 63.9% |
| class 460, reasons of jobs 2 + 17 applied to job 16 | 293,008 | 89.3% | 52.9% |
| class 460, reasons of jobs 2 + 17 applied to job 0 | 556,427 | 87.8% | 40.7% |
| class 485 (line), reasons of job 328 applied to job 49 | 246,940 | 53.1% | 8.9% |
| cap 436, its two hardest small jobs, learning in file order | 1,146 | 24.7% | 3.8% |

- A reason is small after minimisation: 2 to 3 cosets and about 7
  functionals on average (20 to 24 before).
- The prefix tree of a job's leaves, with every subtree cut where all its
  leaves are covered by reasons whose cosets lie in the prefix (the best a
  propagator could do with them): class 460 job 16 keeps 28.6% of its
  874,829 nodes, job 0 keeps 29.6% of 1,436,850; class 485 job 49 keeps
  62.6% of 936,315.
- The limit: the leaves no reason covers are the costly ones.  In class 460
  job 0 they are 12% of the leaves and hold 59% of the search nodes; in
  class 485 job 49, 47% and 91%.  54 to 74% of the leaves die at the root of
  the search, but those hold only 2 to 10% of the nodes.
- The admissible sets of the rank-22 search (runs/main_search_leaves.txt)
  take 12 to 65 nodes each and none dies at the root; they are cheap in
  total (about 75 million of them), so leaf reasons are not the lever
  there.

Leaves come from `lineenum9qe ... --jobs J --threads 1 --out FILE`
(../enum/README.md); the scripts in runs/ carry the scratch paths of the
session that ran them.
