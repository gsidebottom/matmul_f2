# The rank of 3x3 matrix multiplication over F_2: working notes

*Working notes of the matmul_f2 repository, newest entry first, in the
dense style of the logic repository's doc/matmul_plan.md. The entries up
to 2026-12-10 were written there and copied from it (logic commit
865f0aa6 and its working tree); later entries are written here. "logic"
names that repository. Paths are relative to the root of this
repository; a path that does not exist here
(matmul/r22/exact_leaf_2026-12-08/, the Rust sources of the probe,
tools/) is a path of logic. The earlier history of logic's matmul track,
2026-07-02 to 2026-12-08 (scheme searches, the certified rank ladder,
the substitution game), stays in logic.*

---

## 0. Log

- **THE WORK MOVES TO THE matmul_f2 REPOSITORY (2026-12-10, 09:00;
  and_i_try session)**: Greg: "Can you factor the work we are doing on
  F_2 matrix multiplication out of logic into a new repo matmul_f2 that
  we can push to github. Leave a copy behind in logic for now, do all
  subsequent work in matmul_f2." DONE: ~/projects/matmul_f2, branch
  main, no remote, nothing pushed. As for and_i_try (copied from logic
  at 83a3e3a), the paths are kept and the history is not: FIRST COMMIT =
  matmul/r22/tomar_port_2026-12-08 of logic 865f0aa6, blob for blob (220
  files, 7 MB), the entries of logic's doc/matmul_plan.md on this work
  under a new header, and README.md, NOTICE, LICENSE (Apache 2.0 as
  logic), CLAUDE.md, .gitignore. SECOND COMMIT = what was not committed
  in logic: classes/, admis.rs with --dual2 and its check, the two
  entries of 2026-12-09 23:56 and 2026-12-10 08:00, and this one. SCOPE:
  the work on rank_F2(<3,3,3>) >= 23 after Tomar's proof, nothing else.
  NOT COPIED: the rest of logic's matmul track (573 commits since
  2026-07-02: scheme searches, other fields, fastmm, the papers, the
  older rank ladder and its CNFs under matmul/r22), the exact-leaf
  records (matmul/r22/exact_leaf_2026-12-08/) and the probe's Rust code
  they belong to, and the run in progress: admis/runs/nocap_full/ stays
  in logic until the run ends, then its records come here. PROVENANCE
  CHECK: no file here equals a file of Tomar's two repositories (sha256
  of 456 of his source, script and text files against all files here);
  NOTICE lists what is derived from them: his command lines, numbers and
  rows from his data used as gates, and the Rust programs written after
  his completion search. Both of his repositories are Apache 2.0. logic
  keeps its copy, with the same changes uncommitted in its working tree
  and a pointer to here at the top of its plan. BEFORE A PUSH, Greg's
  call: the visibility of the GitHub repository, and whether the plan
  entries keep their quotes of his instructions.
- **WHAT THE ROUTE WILL AND WILL NOT GIVE; THE 66 SMALL CLASSES ARE NOT
  COVERED YET (2026-12-10, 08:00; and_i_try session)**: Greg: "What will
  we have when this completes in 375 to 395 CPU hours? Is the fix
  running?" ANSWER GIVEN: a recomputation of the searches behind rank >=
  23 by our own programs that agrees with his counts, NOT a checked
  proof: no certificates, no checker; the main gate (75,177,701) covers
  only the final sets that respect the line cap, about a fifth of them;
  the paper's mathematics and the Rudich-Rousseau table are taken as
  given. COST LIKE FOR LIKE: his 478,076 vCPU-h is provisioned capacity
  and pays for search, certificates and the compiled Lean check; his
  search programs on this Mac extrapolate to 15,000-20,000 CPU-h; this
  route 375-395: about 1,200x under the published number, 40-50x under
  his search here. His compiled checker takes 1-2 ms a search node and
  our tree has 2.7e11 nodes: a checker for this route needs its own
  design, not sized. CORRECTION, FOUND WHILE ANSWERING: the paper raises
  111 classes, 88 by enumeration (Table 2: dim 1: 1; dim 2: 3; dim 3:
  27; dim 4: 36; dim 5: 21) and 23 by monotonicity. The route covers the
  point and the 21 large classes of the kernel repository (18 planes, 3
  lines: 6,180,960,325 of the leaves, 99.7%; their node and leaf sums
  equal the table's dim-2 row and all but 1,040,154 nodes / 180,973
  leaves of its dim-3 row). THE OTHER 66 ENUMERATIONS (9 planes, 36 of
  dimension 4, 21 of dimension 5: 48,170,436 nodes, 16,528,928 leaves, a
  few CPU-minutes) HAVE NO INSTANCE FILES HERE: his first repository
  holds 57 of them only as Lean constants (lean/E1/IP_e<c>.lean, written
  by enum/e1consts.py from c<c>/ipns), among them 303 and 321, the
  "crowns" of the kernel proof. They need a decoder or a generator from
  the table: programming, not CPU. STATE OF THE FULL RUN at 07:29: 450 of
  5,406 jobs (all 100 head jobs, 350 of the 400 middle ones), 5.33e10
  nodes, 321,725,116 final sets, all refuted, 0 satisfiable, 0 over the
  limit, 62,420,688 respect the line cap; 104 CPU-h; expect about 250
  and the end between 17:00 and 19:00. THE FIX (rarest-first orders) IS
  NOT RUNNING: all 14 cores are on the rank-22 run and background
  priority gets about 8% of a core. PREPARED meanwhile (scratch
  classes/prep, ipenum_h): --hard-out FILE writes the solutions that the
  completion search does not refute (over the node limit or completed),
  a job's before its line in the job log; gate on 150 jobs of class 460
  with the limit at 40 nodes: 1,227 written = the job log's count, the
  standalone kernel refutes all 1,227, and the node totals add up
  exactly (116,494 - 1,227 x 41 + 183,175 = 249,362 = a run without a
  limit). In class 420 one job of 600 holds almost all the hard leaves.
- **THE FULL RANK-22 RUN WITHOUT THE LINE CAP IS STARTED; THE CLASS
  RAISES MEASURED A FIRST TIME (2026-12-09, 23:56; and_i_try session)**:
  Greg: "Please commit, measure the class raises starting now, then
  launch the full run." COMMIT 865f0aa6 (kernel, faster admis, sizing).
  CLASS RAISES (records matmul/r22/tomar_port_2026-12-08/classes/): the
  21 class enumerations of his kernel proof have 2.9955e10 nodes and
  6.181e9 leaves (rootjobs.tsv), 5.21e9 of the leaves in the line
  classes 485 / 487 / 490. ipenum now carries the kernel (--complete --E
  basis: every solution refuted on the spot); gate: plane class 460
  whole, his order: 2,037,189 solutions = his leaves, all refuted
  inside, 50,551,201 completion nodes, 138 CPU-s (his enumeration with
  gen7 certificates: 594 here). FIRST MEASUREMENT WITH HIS ORDERS, 600
  random jobs a class with a time limit, scaled by his leaves: plane
  classes about 38 CPU-h, line classes about 284 (24 / 199 / 61): worse
  than my estimate of 70-175, and biased (small, time-limited samples).
  With his order my LP-free enumeration wastes nodes: 6-360 enumeration
  nodes a leaf against his 3.5-5.5. One sampled leaf of class 420 passed
  3e6 completion nodes. THE ORDER AGAIN: labels sorted by how often they
  occur in sampled solutions, rarest first (freq_order.py). Line class
  487, 600 random jobs run to the end, enumeration only: 0.86 us a node
  against 6.5, 76-130 rows that can bind at depths 13-15 against
  380-1,030, 18 nodes a leaf against 5.4; about 11 CPU-h for the class's
  enumeration, and with completions (23 nodes a leaf) about 54, not 199.
  ESTIMATE, to be replaced by runs: line classes about 92 (54 / 32 / 6),
  plane classes 20-38: class raises 110-130 CPU-h. THE FULL RUN
  (admis/runs/nocap_full/: run.sh, the binary, its source, the job log):
  case II without the 441 line rows, type condition, root test,
  completion search on every final set, --count-rows on the 441 rows, 14
  threads, resumable, 72-hour limit, caffeinate. Source = 865f0aa6 plus
  --dual2: in the rank-one phase, the row that saves most (found in the
  filter loop) and the row that saves most beyond it, tried only when
  twice the first passes the slack; checked on two jobs without the cap
  side by side (132 -> 114 s and 337 -> 290 s, nodes more than halved,
  sets / final sets / check values / line-cap counts / completions
  equal) and on the 16 capped benchmark jobs (equal job by job).
  EXPECTED: about 260 CPU-h, 19-21 h of wall time. THE GATE: the final
  sets that respect the 441 rows must number 75,177,701; no set may be
  satisfiable. BUDGET OF THE ROUTE, all estimates: search about 260, the
  point 4, class raises 110-130: about 375-395 CPU-h.
- **THE COMPLETION KERNEL: HIS TREE, A NODE 7-12x CHEAPER; THE PLANE
  CAPS MEASURED, AND THEY ARE THE WRONG PLACE TO SPEND IT (2026-12-09,
  and_i_try session; records
  matmul/r22/tomar_port_2026-12-08/kernel/)**: Greg's go "commit and
  start the kernel". WHERE HIS TIME GOES: tsolve4 is plain C++, no
  AVX-512, so a port gains nothing by itself. Profile on 20,000 leaves
  of plane class 460: 83% in the count of a term's candidate pairs
  (candidates + Sys::solutions), 8% in the kernels of the residuals, 3%
  ranks. An instrumented copy: 3.9 terms counted a node, each from 4.0
  tight and 6.7 slack-1 functionals by trying 28 vectors b; 94% of the
  nodes end at a term with no candidate. ckern.rs, THE SAME TREE: (1) a
  subspace of F2^9 is a 512-bit set (column and row space of a residual;
  intersection = AND, size = popcount, c.x = 1 = one table mask); the
  candidates are counted from the smaller side, b or c; (2) a dead node
  is found first: each term is asked only whether it has a candidate (a
  count with cap 0), the term that killed the last node of the depth
  first; (3) ranks, kernels and sets are computed on demand and kept per
  level (a functional changes only when a term through it is assigned;
  at the root they belong to the target). The term chosen and the pairs
  tried are his. GATES, per instance, node count equal on every refuted
  instance: plane class 460 (tsolve4; 20,000 leaves, 203,610 nodes; 5.47
  -> 0.47 CPU-s); full tensor (tsolve4; 3,000 sets, 64,060 nodes; 4.03
  -> 0.58); full tensor, line class 485, the point (leafreasons; 30,000
  / 50,000 / 30,000 instances; 12.6x, 18.1x, 13.7x faster than
  leafreasons, which is 1.8x slower than tsolve4); plane cap 436, two
  hard jobs (1,253 leaves, limit 300,000 nodes): 1,164 UNSAT with
  8,507,184 nodes, 83 SAT, 6 over the limit in both programs, 16x
  faster. His 13 positive controls are found and verified; on
  satisfiable instances the node counts differ by a few (another order
  of the candidates). THE PLANE CAPS WITH IT: ipenum on the IP of cap
  436 (his order, his frontier) gives his leaves in each of 500 random
  light jobs (1,958,908); the enumeration costs 1 us a node, about 3 us
  a leaf (so about 20 CPU-h for the 2.25e10 leaves, against 180 for
  his). ckern on those leaves: 29.7 nodes, 72.6 us a leaf, 14 over
  300,000 nodes. On 517,031 leaves taken one in 400 from the first
  minute of ten of the 343 HEAVY jobs: 42.5 nodes, 112 us a leaf. At 112
  us: cap 436 about 700 CPU-h, both caps about 830. CORRECTION: the
  estimate of 1,200-1,800 CPU-h for his own leaf work (entry of this
  morning) came from two easy jobs; at 42.5 nodes and 27 us a node his
  search needs about 7,000. So after a 10x kernel the plane caps still
  cost more than the whole 500-hour budget: 1.2e12 completion nodes. A
  faster node does not fix that; fewer leaves or fewer nodes would. THE
  OTHER ROUTE, NO PLANE CAPS AT ALL: Theorem 5.1 enters only as
  condition (d) of the rank-22 search; without it the search lists about
  ten times more sets, and ckern refutes a 22-term set in 193 us, so 1e9
  sets cost about 54 CPU-h. What decides is the enumeration without (d).
  SIZED BY PART OF THE FRONTIER (5,406 depth-5 jobs; 8 of the first 100,
  16 of the next 400, 80 of the other 4,906), twice: with the old code
  and time limits (15 jobs cut off): at least 337 thread-hours; then the
  same jobs with the faster search and the completion search inside
  (admis --complete): nodes, final sets and check values equal to the
  first pass in all 82 jobs that finished in both, 2.1-2.2x faster where
  few sets are final, 1.4x in the head (a final set costs about 275 us
  to refute in the same process). Scaled: head at least 24 CPU-h (its
  heaviest job still running after 3,600 s), middle at least 86 (two
  jobs unfinished after 2,800 and 3,000 s, each near 1e9 nodes), the
  rest 146 (all 80 finished; one job is a fifth of it). AT LEAST 255
  CPU-H, LIKELY ABOUT 300: 2.7e11 nodes, 2.4e9 sets before the root
  test, about 4e8 final sets, against 3.0e10 / 4.0e8 / 7.5e7 with the
  line cap. So the line cap saves about 275 CPU-h in the search and
  costs about 830 to prove by plane caps: the route without it is the
  cheaper one by about 550, and it is one job. BUDGET OF THAT ROUTE:
  rank-22 search without (d), completions inside, about 300; the point
  about 4 (3.8 + 0.2 with ckern); class raises 70-175 by estimate (line
  classes 5.2e9 leaves at 36 us or more, enumeration by ipenum), NOT YET
  MEASURED with the new tools: 375-480 CPU-h. Inside 500, without
  margin. A BUILT-IN GATE for the full run: admis --count-rows counts
  the final sets that respect the 441 line rows; over the whole run that
  count must be 75,177,701 (canonical sets do not depend on the rows).
  The job log carries it, and the completion counts, so the run can stop
  and resume. WHY THE CAP MATTERS: a rank-2 matrix lies on 3 of the 441
  lines and a rank-one matrix on 9, so every rank-2 matrix taken forbids
  3 of the 49 rank-one matrices; without the rows the rank-one phase has
  more candidates at every node. THE RANK-22 SEARCH MADE CHEAPER
  MEANWHILE (admis.rs, scratch; gates: nodes, sets, final sets and check
  values equal on 16 benchmark jobs of case II, and case I again
  6,975,195 nodes / 20,880 / 3,580 / d6b74fda408b99b5): (a) in the
  rank-one phase all candidates lie in one 64-bit word, so the rows are
  restricted to that word and merged: 4.8 -> 3.2 us a node; (b) the root
  test at the leaves by the kernel's sets instead of my port of
  rootcut.h (177 us a leaf before): 2.1 us a node in all, against 6.4 in
  the full run of this afternoon. (c) a bound from several rows, best
  row first, two rounds: half the nodes at twice the cost a node, 5%
  less time; kept as an option. NOT INCLUDED: certificates for the
  leaves (his gen7 writes them; ckern does not).
- **THE POINT (THEOREM 3.1) IN 3.8 CPU-H: HIS 7,409,768 COSET PROFILES
  REPRODUCED, AGAINST 400-2,700 CPU-H FOR HIS ENUMERATION HERE; THE SAME
  LEVER, THE ORDER (2026-12-09, and_i_try session; records
  matmul/r22/tomar_port_2026-12-08/point/)**: Greg's go "commit and
  start the point". THE PROBLEM: coset profiles of size 20 of the
  quotient by a rank-one point: multisets of 20 of the 255 nonzero
  cosets, 416,943 rows (subspaces of A/S with capacities), up to the
  stabilizer of order 1,152; his lineenum9qe with an LP at every node:
  809,336,049 nodes, 7,409,768 leaves, 2.6-40 ms a node here. THE LABELS
  fall into six orbits: 36 cosets of two rank-3 matrices, 9 of two
  rank-2 matrices that cannot occur (the lines of the L_0 orbit,
  capacity 0), 72 of two rank-2, 96 of rank 2 and 3, 36 with ONE
  rank-one matrix, 6 with TWO rank-one matrices (these six can occur
  twice). His order takes the last two orbits first. MEASURED IN ORDER:
  (1) his program WITHOUT the LP on 36 light jobs: 2.2x the nodes in all
  (1.0-4.3x a job, one 17x) and still 1.1 ms a node: his LP is not the
  only cost, every add touches the rows of a label. His --estimate
  (random dives) never reaches a leaf in 200,000 dives: useless here.
  (2) ipenum.rs = the admis search for his IP format; a multiset is a
  set of copies of its labels (copies are neighbours in the order, a
  copy only right after the one before it), and a group element leaves
  the live list when no later element can map at or below its first
  difference (suffix-minimum table), so ANY order of the labels is
  allowed. GATE WITH HIS ORDER: five of his frontier jobs give his
  leaves (0, 1,878, 0, 1, 0) and node counts within 1% of his program
  without the LP; canonicity agrees with the definition on every 500th
  of 8.9M tests. But 0.17-0.53 ms a node (10,000-50,000 rows can still
  bind where the nodes are) and 2,802,101 nodes against his 162,692 on
  the leaf-rich job: with his order this search is no gain. (3) WHAT A
  SOLUTION IS MADE OF: 15-20 of its 20 elements come from the two
  rank-one orbits (42 labels), at most 5 from the other 204 (one or two
  in 93% of 623,654 sampled solutions). (4) THE BIG ORBITS FIRST
  (--orbit-order 0,3,2,4,5): the few elements of the big orbits are
  chosen at the top, the rest come from 48 copies, the pool is small and
  the row lists short. 200 of 5,693 depth-4 jobs: estimate 3.4 CPU-h and
  6.5e6 solutions. THE FULL RUN: all 5,693 jobs, 1,430,515,064 nodes,
  7,409,768 SOLUTIONS = HIS LEAVES, 1,395 s on 10 threads, 13,618 s user
  + 19 s system = 3.79 CPU-h, 188 MB; 1.8x his nodes at 9.5 us;
  2,000-500 rows can bind at depths 10-15. The binary is byte-identical
  to a build of the recorded source. A count under another order: the
  representatives differ from his. (5) COMPLETION SEARCH on the
  solutions (leafreasons --E 1; positive controls: the 21 other first
  factors of a known 23-term scheme are found satisfiable for both
  rank-one factors it uses twice): 30,000 solutions from 300 random jobs
  all UNSAT, 14.3 nodes and 1.33 ms a solution, 53% refuted at the root;
  7,409,768 solutions cost about 2.7 CPU-h. POINT STAGE: about 6.5
  CPU-h. SECOND INSTANCE, PLANE CLASS 460 (R 19, 63 labels, group 48,
  his order): 2,037,189 solutions = his leaves, 10,989,005 nodes, 3.7
  CPU-s, against his 7,248,463 nodes and 57 CPU-s for the search alone;
  canonicity agrees on every 1,000th of 22.4M tests. So ipenum serves
  the class and cap IPs too, about 15x cheaper than his enumeration
  there. THE PRINCIPLE, TWICE NOW: the elements that make up most of a
  solution lie in a small part of the ground set (49 rank-one matrices;
  42 cosets with a rank-one matrix); his orders take that part first;
  taken LAST, the few other elements sit at the top of the tree, the
  pool below is small, and no bound beyond the rows is needed. REVISED
  BUDGET ON THIS MACHINE: rank-22 stage 82, the point 6.5, class raises
  590-780 (the three line classes 540-700 of it), plane caps
  1,400-2,000: about 2,100-2,900 CPU-h, was 10,000-15,000 this morning.
  WHAT IS LEFT IS LEAVES: 2.7e10 plane-cap leaves and 5.2e9 line-class
  leaves, each a completion search (a mean of 10 nodes on class 460;
  0.14-0.76 ms a leaf with his programs here); their IPs have small
  groups (4 and 8 for the caps; 24, 16, 12 for the line classes), so the
  number of leaves is not an artefact of the order. NEXT CANDIDATES: (a)
  a native completion kernel (his runs here through loop stand-ins for
  AVX-512; the node is rank work on 9x9 bit matrices over up to 511
  functionals: NEON, then the GPU), gated on tsolve4's verdicts and node
  counts; (b) ipenum on the plane-cap and line-class IPs for the 180 +
  250-300 h of their enumeration (class 460 says about 15x; not yet run
  on the caps or the line classes); (c) size again the rank-22 search
  without the line cap (it replaces the plane caps; 1e9 sets; estimated
  800-2,000 h before, with a faster kernel and a root-test look-ahead it
  could be far less). NOT INCLUDED: certificates; the completion search
  on all solutions. The scratch option --dual (a greedy bound over
  several rows) was not needed and is not tested.
- **A SECOND SEARCH FOR HIS ADMISSIBLE SETS REPRODUCES ALL THREE COUNTS;
  CASE II (75,177,701) IN 54 CPU-H AGAINST 7,500-9,400; THE ORDER IS THE
  LEVER (2026-12-09, and_i_try session; records
  matmul/r22/tomar_port_2026-12-08/admis/)**: Greg's go for "the first
  candidate" (learning on the capacity constraints of the rank-22
  search). Step one was a feasibility solver independent of his ordered
  search, and it turned into the result. admis.rs is written from the
  paper's Definition 6.1 and his data files: the 3,781,613 kept rows
  (dimension, capacity, the matrices of the subspace; the 511
  hyperplanes are among them, which is condition (b)), the group of
  56,448, his order and "canonical", the type condition of case II, and
  his root test (rootcut.h). WHAT HIS NUMBERS ARE: "leaves" = canonical
  sets that respect the kept rows; "profiles" = leaves that pass the
  root test = the admissible sets his paper counts. The class table adds
  nothing: every table subspace of dimension >= 5 is decided by a kept
  row or a kept superspace of at most its capacity (his log lists 30,184
  summed at leaves; none ever binds; both tables: 4,141,728 subspaces, 0
  open; control: without 24,232 of the kept rows the check leaves 28,882
  open). GATES: his 3,580 case-I sets respect every row and are
  canonical under a brute-force test; the row family is invariant under
  the group; case I (k <= 12): 20,880 sets = his leaves, 3,580 after the
  root test = HIS 3,580 SETS, none missing, none extra; case I' (k =
  13): 939,185 = his leaves, 146,319 after the root test = his profiles
  (a first count of 146,365 was my flag, not his rule: he also drops a
  set when a term's only candidate has c = 0). THE SEARCH: orderly
  generation with, per level, the candidate mask, the rows that can
  still bind (a row leaves when full, when it holds no more candidates
  than it has room for, or when it has room for all that is still to
  come), and the group elements that can still undercut (each with its
  first difference; dead once that lies in an earlier rank class).
  Rejections: count, canonicity, a row that would have to take more than
  its room. No independent-set bound, no LP; 3-20 us a node. COST: case
  I 6,975,195 nodes, 147 CPU-s, against his 629,424 nodes and 664 CPU-s
  on this machine; case I' 224,292,661 nodes, 2,541 CPU-s, against
  17,600-24,000 CPU-s for his (240 s of his run reach 7-9.6% of the
  leaves). CASE II WITH HIS ORDER (rank one first) is slower than his:
  about 160 nodes a second on his jobs 1201 and 4326, the row lists hold
  1e5-1e6 rows at depths 14-16. CASE II WITH RANK ONE LAST (every case
  as his cases I and I'): the lists stay at hundreds of rows where the
  nodes are, and the type is fixed when the first rank-one matrix is
  taken, so an excluded type cuts the subtree there (without that cut
  94% of the complete sets reached had an excluded type). THE FULL RUN
  OF CASE II (source of commit 9db4b459; --order 321 --kmin 14 --typecut
  --split 5 --root-test; runs/caseII_full.log, .jobs): all 4,670 depth-5
  jobs finished, 30,371,573,877 nodes, 403,070,475 sets that respect the
  kept rows and the type condition, 75,177,701 AFTER THE ROOT TEST = HIS
  NUMBER OF ADMISSIBLE SETS IN CASE II, exactly (check value
  7b8c9ae8ac2810ab). 15,970 s on 14 threads (10 P + 4 E cores), 194,941
  s user + 197 s system = 54.2 CPU-h, peak memory 2.8 GB; my side jobs
  took 4-8 threads for the first 2 h 10 min and other load ran near the
  end (15-minute load average 127 when it ended), so a quiet run would
  cost somewhat less. Against his 3,377,202,242 nodes and 7,500-9,400
  CPU-h on this machine: nine times the nodes at 6.4 us each, 140-175x
  less CPU. Most nodes sit at depths 13-18 with 120-390 rows that can
  still bind. WHAT THE MATCH SHOWS: a count, from a second program that
  takes the matrices in another order; the canonical sets differ from
  his set by set, the number of orbits must agree and does. Set-by-set
  equality was shown in case I only. SAMPLING LESSON: the frontier is
  heavy at its head (jobs 0-99 hold 53.0M of the final sets, jobs
  100-499 12.4M, the other 4,170 jobs 9.8M); a uniform sample of 200
  jobs had estimated 3.1e7 sets and 37 CPU-h, and one before the early
  type cut 1.1e8; sample such a frontier by part. THE COMPLETION SEARCH
  ON THESE SETS (they are other representatives than his, so a proof on
  this search refutes them again): 30,000 sets from each of the three
  parts, all 90,000 UNSAT, none over the node limit, 20.8 / 19.5 / 18.9
  nodes a set, 20.3 weighted; his tsolve4 takes 1.34 ms a set on one
  thread here (3,000 sets, 64,060 nodes; leafreasons 2.38 ms with the
  same node total), so 75,177,701 sets cost about 27 CPU-h. STAGE TOTAL,
  search and completion at r = 22: about 82 CPU-h here (I 147 s, I'
  2,541 s, II 54.2 h, completions about 27 h), against 7,500-9,400 for
  his search alone. REVISED BUDGET ON THIS MACHINE (his programs for the
  rest): rank-22 stage 82; plane caps 1,400-2,000; class raises 590-780;
  the point 400-2,700; total about 2,500-5,600 CPU-h, was 10,000-15,000.
  Greg's target is 500. WHAT IS LEFT, by where its time goes (next entry
  but one): the plane caps are leaves (the completion search,
  1,200-1,800 of the 1,400-2,000; 63 us a node in his tsolve4 here); the
  point is node LPs (2.6-40 ms a node, 95% of the samples in
  PackLP::solveF, 8.1e8 nodes for 7.4e6 leaves), which is the shape the
  rank-22 search had, costly nodes and few leaves, so a cheap-node
  search with a chosen order is the first thing to try there, gated on
  his 7,409,768 leaves (it needs multisets of cosets, not sets); the
  three line classes (540-700 of the 590-780) run at 32-41 us a node
  with leaves at 174-326 us. CASE II WITHOUT THE 441 LINE-CAP ROWS
  (kept_C3eDc4d.txt; Theorem 5.1 enters his proof only as condition (d)
  of Definition 6.1), first look, after the commit 9db4b459: the
  completion search does not need the theorem, the enumeration does. (1)
  Of 82,168 final sets from a shuffled job sample, 93.3% hold two or
  more matrices on one of the 441 lines (up to 10 such lines in a set).
  (2) The completion search (leafreasons_v5 on the full tensor) refutes
  500 of the sets that break the line cap in 20.5 nodes a set, and 500
  that respect it in 13.3; all UNSAT, none over the node limit. (3) The
  enumeration is much heavier: the frontier has 5,406 jobs; 11 jobs of
  its head took 15,019 thread-s (1.6e9 nodes, 4.8e6 final sets; the
  capped head jobs take about a quarter of that each); of 7 jobs in
  random order 2 were empty, 1 took 307 s and 4 were unfinished after
  378 s, two of them deep in the tail, where a capped job takes 14 s.
  Lower bound 250 CPU-h for the enumeration, likely 500-1,500, and about
  1e9 sets to complete at about 1 ms each (300 CPU-h at today's speed).
  So about 800-2,000 CPU-h against 1,400-2,000 for his plane caps: no
  clear gain, NOT PURSUED; both samples were small and ran on a loaded
  machine. The line cap pays for itself by cutting the number of sets
  tenfold, not by making any set easier. NOT INCLUDED: certificates (his
  proof records and checks every discard; each discard here has a small
  witness, a group element, a row or a count, but none is written yet),
  and the completion search on all 75,177,701 sets (samples only).
- **LEAF REASONS: WHY A LEAF DIES, AND WHAT A REASON BUYS (2026-12-09,
  and_i_try session; records
  matmul/r22/tomar_port_2026-12-08/leafreasons/)**: Greg's go for the
  experiment proposed in the entry below. leafreasons.rs is tsolve4's
  completion search again (same rules, same branching) with a record of
  what a refutation USED: the terms it branched on (a multiset M of
  cosets) and the functionals X whose count u_X it relied on (a set U).
  CLAIM: every profile that contains M and has u_X <= the refuted
  profile's u_X on U is refuted by the same tree (each rule gets
  stronger when a count drops; residuals depend only on the terms of M);
  the images of a reason under the stabilizer of E are reasons too.
  GATES: verdicts and node counts equal tsolve4's on every one of 20,000
  leaves of class 460 (203,610 nodes); his 13 positive controls
  satisfiable with his node counts; every stored reason refutes its own
  profile by a search restricted to (M, U) at the largest counts the
  premise allows; covered leaves refuted again from the reason alone,
  32,881 replays, 0 failures; and with reasons learned from the 1,146
  refuted leaves of the two cap-436 jobs that hold satisfiable leaves,
  0 of the 83 satisfiable leaves is covered. Reasons are small after a
  greedy minimisation: 2-3 cosets and about 7 functionals (20-24 as
  found). RESULTS. Class 460 (plane), job 16, 293,008 leaves, learning
  in file order with the 48 images: 94.6% of the leaves are killed by a
  stored reason, 63.9% of the search nodes saved. Reasons of jobs 2 + 17
  (15,622 kept from 235,857 leaves) applied to job 16: 89.3% covered,
  52.9% of the nodes; to job 0 (556,427 leaves): 87.8%, 40.7%. Class 485
  (line, 24 images), reasons of job 328 applied to job 49: 53.1%
  covered, 8.9% of the nodes. Cap 436, its two hardest small jobs
  (mean 5,002 nodes a leaf): 24.7% killed, 3.8% of the nodes. HOW HIGH
  THEY CUT: the prefix tree of a job's leaves with every subtree removed
  whose leaves are all covered by reasons with cosets inside the prefix
  (the most a propagator could get from them) keeps 28.6% of 874,829
  nodes (class 460 job 16), 29.6% of 1,436,850 (job 0), 62.6% of 936,315
  (class 485 job 49). THE LIMIT: the leaves no reason covers are the
  costly ones: 12% of the leaves and 59% of the search nodes in class
  460 job 0, 47% and 91% in class 485 job 49. 54-74% of the leaves die at
  the root of the search, with 2-10% of the nodes. READING: reasons are
  sound and reusable and would remove about two thirds of a plane
  class's tree and nine tenths of its leaf searches, but about half of
  the search WORK stays: 2.5-3x on plane classes, less on lines and on
  the hard part of cap 436; not the order of magnitude. THE RANK-22
  SEARCH: its admissible sets take 12-65 nodes each (none dies at the
  root) and are cheap in total, so leaf reasons are not its lever; its
  cost is dead-end nodes at depths 15-19. NEXT CANDIDATES, not started:
  (a) reuse inside the completion search, a table of refuted sub-states
  keyed by the residuals on the functionals a sub-refutation used, for
  the hard leaves; (b) for the rank-22 search, conflict learning on the
  capacity constraints themselves (case I as the gate: 629,424 nodes,
  3,580 admissible sets).
- **HIS ENUMERATIONS MEASURED, THE LP IN THE MAIN SEARCH, AND FOUR NEW
  PAPERS (2026-12-09, and_i_try session; records
  matmul/r22/tomar_port_2026-12-08/enum/)**: Greg's yes for HiGHS
  (Homebrew 1.16.1, 3.7 MB bottle, no dependencies). PORT: the
  enumeration program is lineenum9qe of the KERNEL repository
  (generators/e1g/cpp; the copy in rank333-f2 includes packlp_avx.h,
  which only the kernel repository carries, so it does not build as
  published). A second stand-in header gives its 84 AVX-512/AVX2/SSE
  intrinsics as loops over lanes (masked loads and stores touch only the
  selected lanes); his sources are unchanged. Inputs and per-job
  reference counts are in the kernel repository (inputs/e1g ip_core,
  ip_classes, cut; inputs/classes rootjobs.tsv). GATE: class 460 (plane
  class, 579 root jobs) gives his leaves in every job, 2,037,189 in all,
  in three runs; nodes 7,248,675 / 7,248,369 / 7,248,617 against his
  7,248,463 (the LP warm start follows the order in which a thread takes
  jobs, as his docs/e1g.md says; two runs here differ in 7 jobs). Over
  all samples, 361,012 jobs: leaves equal in every job. HiGHS IS NOT
  WHERE THE TIME GOES: his own simplex (PackLP) solved all 1.27e9 node
  LPs of these runs, 0 fails, 0 fallbacks to HiGHS, 14.7 pivots a solve.
  RATES HERE (M4 Pro, 10 threads; a job's seconds on its thread, the
  process CPU is 2-20% above their sum): plane caps 436 and 422, search
  only, 7-10 us/node in jobs over 1e6 nodes, 14-28 us in small jobs (his
  recorded job seconds are 2.1-4.4x ours); line classes
  485/487/490 (N = 127, 29,210 rows) 35 / 41 / 32 us/node in the giant
  jobs (budget 2e7 nodes a job), 30-120 us in small ones; the point (N =
  255, 417,198 rows): 2.6-40 ms/node in its light jobs, 12 ms on average,
  2.5x HIS recorded seconds, and 95% of the samples in PackLP::solveF
  (dense pivots on tableaus of up to 800 rows x 256 columns: the one
  place where the LP solver is the cost, and where plain loops lose to
  his AVX-512); nine of ten heavy point jobs ran their first 50,000
  nodes at about 1.7 ms/node, the tenth never reached 50,000 in 1,200 s.
  LEAVES ARE THE COST OF THE QUOTIENT ENUMERATIONS: with certificates
  (gen7 in the worker) class 460 took 594 CPU-s against 57 for the search
  alone. Per leaf: class 460 257 us; cap 422 226 and 225 us (small jobs,
  two jobs of 1.3e6 nodes); cap 436 759 us in small jobs (7 leaves over
  gen7's budget, 83 with decompositions, 106 with certificates over
  200,000 bits: rare hard leaves carry that mean) and 142 us in two jobs
  of 1.1e6 nodes with none of those; class 485 281 us (small) and 174 us
  (two jobs of 2e6 nodes); 487 326 us; 490 241 us. A profile of the
  certified run: g7::Tables::elim and count_cands lead, allocation ~10%,
  certificate minimisation ~5%: the time is the completion search, not
  the packing. tsolve4 without certificates is no faster: 0.30 ms a leaf
  on 20,000 leaves of class 460 (68% refuted with at most one node, mean
  10 nodes, max 3,299). ESTIMATES, CPU-hours on this machine, his
  programs as written: plane caps 180 for the enumeration (6.1e10 + 1.3e10
  nodes) plus 1,200-1,800 for 2.7e10 leaves (upper bound 5,100 if every
  leaf of cap 436 cost the small-job mean); class raises 590-780 (the
  three line classes 540-700 of it); the point 400-2,700 (not pinned
  down); the line cap of the compiled proof, extrapolated from the three
  line classes, 6,600-8,500 for 7.4e11 nodes plus 7,900-17,300 for
  1.9e11 leaves. With the rank-22 search (7,500-9,400): about
  10,000-15,000 by the plane-cap route of his kernel proof, 23,000-39,000
  by the line-cap route of his compiled proof. Greg's 500 is 20-80x below.
  THE LP IN THE RANK-22 SEARCH (prof7R3 relinked with the real HiGHS;
  production has --lp 99 99 = off): jobs 4326 and 1201 again, 10 threads.
  Off: 132,775 + 40,081 nodes, 797 leaves, 1,741 CPU-s. --lp 8 21: job
  1201 shrinks to 13 nodes (LP kills at depths 8-10), job 4326 to
  131,746 (LP prunes 5-15% of the nodes at depths 17-19 and none at 15),
  same 797 leaves, 9,176 CPU-s: about 64 ms a call, a loss. --lp 8 13:
  13 + 132,775 nodes, same leaves, 1,025 CPU-s: 41% less CPU. So the LP
  kills leafless subtrees near their roots, where the independent-set
  bounds do not, and does nothing for leaf-rich ones. WIDER, 26 jobs (24 picked by dive
  estimate, the giants 1848 and 94; 900 s a configuration): 23 jobs
  finish with and without the LP at 8..13; 22 of them are small (0-1,700
  nodes) and identical, job 1201 again goes from 40,081 nodes to 13; the
  three giants (117, 1848, 94) finish in neither, and at 845 s the run
  with the LP had found 17,133 leaves against 19,418 without: on
  leaf-rich jobs the shallow LP costs about 10% and gains nothing. Its
  effect on the whole tree is not measured: it depends on how much of
  the 3.4e9 nodes lies in leafless subtrees like job 1201. (The dive
  estimates were poor guides: 300-57,000 estimated nodes against 0-1,700
  actual for 22 of the 24.)
  PAPERS READ (Greg's links, 2026-12-09): (1) Tomar, "The rank of 4x4
  matrix multiplication over F2 is at least 35" (Hexagon 2611.00372v2):
  <3,3,4> >= 27 from the split flattening (rank sum >= 36) and two POINT
  quotient searches (rank-2 and rank-3 point, L = 25; 12.8M and 1.5M
  nodes, 0 and 1 leaves; half an hour each on 180 vCPUs; the Lean build
  about 120 core-hours), then substitution to 31 and 35. Its Section 4
  writes the pruning bound as: for EVERY y >= 0, rho <= sum_S y_S b_S +
  sum_gamma u_gamma max(0, 1 - sum_{S contains gamma} y_S); a y with the
  right side below rho prunes. That right side is convex and
  piecewise linear in y, any point of it is a certificate, and he takes
  y from a simplex solve from scratch at every node. THE SAME ROUTE DOES
  NOT GIVE 23 FOR <3,3,3>: it would need the quotients by a rank-2 and
  by a rank-3 point at 22, and the Kauers-Heule-Seidl database (17,376
  schemes, dbcache/all_schemes.txt) has 15 slot instances with a
  REPEATED rank-3 factor (first: i122w213c23ci-000), so the rank-3 point
  quotient has rank exactly 21; no rank-2 factor repeats in it. (2) Wu
  and Peng, "Lower bounds of 32 and 39 for binary matrix multiplication"
  (Hexagon 2612.00461v1): <3,4,4> >= 32 and <4,4,4> >= 39 by double
  counting pairs of tests in distinct slots with disjoint supports
  (weights of tests = weights of the code words of the [r, dim] code a
  slot defines), using Tomar's 710-class table for <3,3,4>; the
  contradictions are two integer inequalities checked by a Python
  script. Their Section 6: the unlabelled rank-and-weight LINEAR PROGRAM
  (Krawtchouk/character constraints) has exact rational feasible points
  for <3,3,3> at lengths 21 AND 22, so that convex relaxation cannot
  prove 22, let alone 23. Their Section 7: <3,3,3> >= 22 from proper
  quotient bounds capped at 20 by a meet-in-the-middle over 80,096,448
  candidate unions, and 22 explicit matrices that pass EVERY single-slot
  quotient capacity (so 23 needs cross-slot information, as his
  completion search uses). Their upper count needs r - R(smaller format)
  small: for <3,3,3> at 22 it is vacuous (22 - 3 - 2 = 17 >= R(<2,3,3>)
  = 15), consistent with their own feasible points. (3) Yang, arXiv
  2609.14393, and (4) Tsyganov et al., arXiv 2609.22054: structural
  bounds for <n,2,m> over every field by dimension counting in the kernel
  of the output map (no search); R(<3,2,5>) = 25. No direct use for
  <3,3,3> over F2. MathWorld (updated 2026-12-06) lists all of these and
  notes that several are AI-assisted and not yet reviewed. READING for
  Greg's questions of 2026-12-09 (a custom optimizer, a convex space, SIMD
  / SME / GPU): the convex object exists and is his own bound, the
  hinge function above; the gain is in not re-solving it from scratch
  (warm start from the parent's y, stop at the first y below rho), which
  matters where the LP is the cost (the point; the shallow LP of the
  main search). It does not replace the enumeration: 75 million sets
  pass every linear constraint. The leaves are the part that fits SIMD
  and the GPU (independent, bit algebra on 9x9 matrices); the larger
  lever there is to turn a leaf's reason for dying into a cut above it.
- **TOMAR'S SEARCH ON THE M4: MEASURED (2026-12-09, and_i_try session;
  records matmul/r22/tomar_port_2026-12-08/)**: both repositories cloned
  (~/projects/rank333-f2, ~/projects/rank333-f2-kernel). FROM HIS
  RECORDS: the 478,076 vCPU-hours are PROVISIONED capacity (139 cloud
  VMs, uptime x vCPUs over 20.95 h; data/run/run_summary.json), not CPU
  time, and no per-stage split is recorded. His generation speeds
  (data/RECIPE.txt, user CPU, with certificates): case I 629,424 nodes in
  1,793 s; a case II job 518K nodes in 3,985 s (7.7 ms/node); a heavy job
  1,701 nodes in 108-160 s; leaf certificates 1.15 ms. The production
  flags give --lp 99 99: no node LP; HiGHS serves the Farkas certificates
  and the profile enumerations only. PORT: his C++ wants AVX-512, GNU
  headers and HiGHS; five stand-in files (README there) let Apple clang
  build prof7R3 and tsolve4 unchanged — 22 intrinsics as plain loops
  (bit extract by the parallel-suffix method, cached per mask: the naive
  loop took 55% of the first profile), a HiGHS stub, 256 MB thread
  stacks (macOS gives 512 KB: SIGBUS). GATE: case I without
  certificates, 10 threads: 629,424 nodes, 20,880 leaves, 3,580
  admissible sets — his Table 3 exactly — in 664 CPU-s (1.06 ms/node).
  COMPLETION IS CHEAP: tsolve4 refutes all 138 drop-one sets of his six
  sample 23-schemes in 0 or 1 node (122 by the hyperplane count alone)
  and completes the six full sets in 25-98 nodes. CASE II: the depth-7
  frontier has 25,636 jobs and is all tail — a uniform sample of 60 has
  499 nodes in total (median 0); his built-in dive estimator on 3,000
  jobs puts 96% of the nodes in 2 of them. Two finished large jobs
  (4326, 1201): 172,856 nodes in 1,663 CPU-s = 9.6 ms/node; MIS bound
  138,118 calls at 7.8 ms = 65% of the time, pruning at depths 15-16
  only (477 times). A/B --mis 4 16 against 4 21 on the same jobs: job
  1201 same 40,081 nodes but 242 s against 166 s, job 4326 unfinished
  at 9,400 CPU-s against 1,663 s for both — the deep MIS feeds the
  child screens; stopping it is no saving. Profile (sample, 12 s):
  deficit recursion ~30%, residual-2 row scans ~27%, deficit tests 12%,
  compress 8%, kept-row tracker 6%; canonicity under 1%. ESTIMATE: his
  rank-22 search as written, no certificates, on this Mac: 3.38e9 nodes
  x 8-10 ms = about 7,500-9,400 CPU-hours for case II (his own 7.7
  ms/node gives 7,200 core-hours on his machines), a few hours for cases
  I and I'. Not measured: the line cap (7.4e11 nodes), the plane caps
  (7.4e10) and the class raises (3.1e10) — lineenum9qe needs the real
  HiGHS. READING: Greg's 500 CPU-hours (1000x below the published figure)
  is about 15-20x below what the main search costs as written; flags do
  not give it; it needs the MIS and deficit bounds to become an order of
  magnitude cheaper or the tree smaller. Compiled Lean checks of his
  certificates alone (1-2 ms/node, his paper) are 940-1,880 core-hours.
  Also: the one-hour run on orbit u=1,160 was stopped at 45 min to free
  the machine — 1.77M nodes, exact leaf 890,514 certified / 650,376
  refuted, no verdict (September's hour: CAP at 500-850K nodes).
- **STATUS, AND AN EXACT LEAF FOR SMALL TENSORS (2026-12-08, from the
  and_i_try session)**:
  STATUS: the F_2 rank of <3,3,3> is settled at 23 — Rudich-Rousseau
  >= 22 (arXiv:2610.01639, Lean, 11.1 h on one core) and Tomar = 23
  (arXiv:2610.11823, Lean; 478,000 vCPU-h with compiled checks, 530,000
  kernel-only). The "r=22 is open" lines above and every August-September
  entry below (band 21..23, "a new theorem at 21") predate them. Greg's
  goal since this day: the bound 23 with at least 1000x fewer CPU hours
  (about 500). Tomar in our terms: capacity lemma #{a_s in S} <= r - R(S);
  table = R-R's 496 bounds + 111 classes raised by COSET PROFILES (how the
  terms of a shorter decomposition of the quotient fall on the cosets,
  each profile refuted by a completion search; 3.1e10 nodes); a line cap
  (7.4e11 nodes) or two plane caps (7.4e10); then orderly generation of
  the admissible first-factor sets at r = 22 (3.38e9 nodes, 75,327,600
  sets) and a completion search on each. The paper gives no cost split;
  its compiled-checker speeds (1-2 ms per r = 22 node, 4-30 us per
  enumeration node) sum to ~6,000 h, so the search programs take most of
  the 478k, ~0.46 vCPU-s per r = 22 node if that stage has it all.
  EXACT LEAF: src/exact_rank.rs decides "rank <= t" for a small concise
  tensor. Slice along a longest side (s slices of p x q, span S): only
  e = t - s products are free (extenders); the others are whatever
  rank-one matrices S + <extenders> holds. Map each rank-one p x q matrix
  to its point of F2^(pq)/S, count per point; a space V spanned by <= e
  points needs s + dim V - s0 matrices over its nonzero points (s0 = the
  dimension the rank-one matrices inside S span), then a span check;
  prunings: the count still reachable, and the rich hyperplane (some
  hyperplane of V holds ceil((2^(e-1)-1) need / (2^e-1)) of the count).
  It is spansearch's idea turned on the leaves. Gates: breadth-first exact
  ranks of every tensor of 2x3x3, 2x2x5, 2x3x4, 3x3x3 (42,000 checks, 0
  mismatches); <2,2,2> rank <= 6 refuted in 0.3 ms. Measurements: the 113
  frontier_ab tensors (four SAT arms at 300 s decided 48): all decided,
  48 of 48 agree, the 65 open ones ALL rank >= target; 111 in 7.5 s on 12
  threads, the two 4x7x7 at rank <= 11 (4 extenders) 383 s and 363 s. The
  4,498 hard_residuals2 (SAT timed out at 120 s on every sample): all in
  26 s on ONE thread, median 1.3 ms; 2,181 of 2,181 Koszul-certified
  confirmed; of the 2,317 "hard" ones 2,107 have rank >= target and 210
  are below. So the oracle the 2026-09-02/03 entries say was not in
  sight exists for these shapes: target within 3 of the longest side,
  at most ~8,000 rank-one matrices on the two short sides.
  WIRED: probe.rs (--exact-leaf after the floors, also at the root; rank
  below the target is a definite failure at any depth; env EXACT_MAX_E,
  EXACT_MAX_R1, EXACT_BUDGET; a stats column) and subgame.rs
  (--exact-leaf after the other leaves; the refutation only for states
  without rank-profile constraints; no certificate support). Gates:
  --pool-known-gate (<2,2,2>: 7 at the root, 8 refused; <2,2,3>: 12
  refused, 11 not proved — four depth-1 children have rank below 10);
  frontier_probe_set at depth 0 (0 of 214 genuine certified, 52 of 52
  leaf-limited, 57 of 65 open, 2.6 s for the 331); subgame --n 2 ladder
  (7 PROVED, 8 FAILS).
  SIX ORBITS (Wang's dim-2 orbits with table 18, target 19; all six are
  lines through a rank-one point; NOT matched against R-R's table here,
  which sharpens 252 of the 496 entries — Tomar gives R >= 20 for the line
  <e11, e12+e21>, so for at least one of them 19 is true): pooled probe,
  depth 8: all six exhausted in
  0.01-3.8 s and 65-2,336 tasks (September: 60-63K tasks) — it tries one
  functional a side. subgame --wang-table --sides AB --sym --par 4, 180 s
  each (300 s for u=1,2), all CAP; exact-leaf calls certified / refuted /
  outside limits: u=1,2 0 / 52,587 / 37,237; u=1,10 40,150 / 42,836 /
  11,541; u=1,16 16,995 / 56,189 / 16,926; u=1,20 15,947 / 44,281 /
  14,018; u=1,84 32,771 / 52,824 / 13,957; u=1,160 50,271 / 48,825 /
  10,869 (at 120 s; 270 s for u=1,2). Node rate 600-850 a second against
  ~190 in the September campaign. Frontier dump of u=1,2 (120 s): 40,542
  exact refutations, most at depth 11-13 on (3,4,9), (2,4,9), (3,3,9)
  states whose flattening is 4-5 below the target — the adversary's kills
  remove more than one product each. READING: where the leaf can speak it
  mostly says the adversary is right; substitution with exact leaves does
  not raise these classes in minutes. Tomar's raises use profiles, not
  kills. A one-hour run at the September budget on u=1,160 was still
  going at this commit (781K nodes at 20 min, exact leaf 330,659
  certified / 329,526 refuted, no verdict); its log joins the records.
  Records: matmul/r22/exact_leaf_2026-12-08/.
