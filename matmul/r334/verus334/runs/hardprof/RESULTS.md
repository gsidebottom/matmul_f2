# Profile of the completion search on the hard leaves of class 619 (2026-12-28)

Greg (2026-12-28): "Yes, profile to see how much faster could save".  The hard leaves are the leaves of the raise of
class 619 (runs/raise4/c619_L24, the main session's run, read only) that went over the checker's limit of 900 s and
were decided by exp/oneleaf; their records (open_leaves/leaf<k>.log) give the node count of every subtree of 300
nodes or more down to depth 3.

## Method

- `ccore_orig.rs`: a frozen copy of matmul/r334/ccore.rs (sha256 6232ab62...).  `patch_*.py` add counters only (the
  tree and the node counts do not change); apply in the order prof, stage, share, group, root, hsym.
- `prof.rs`: runs pieces (the search below one recorded node) with --pairsym --gauge, as the raise runs; each piece's
  node count must equal the record.  `mkpieces.py` draws pieces with weight = nodes.
- pieces_a: 30 depth-1 subtrees of 1e5..2e6 nodes from 30 leaves (2.51e7 nodes); pieces_b: 12 of 2e6..2e7 nodes
  from 12 leaves (1.28e8 nodes).  All 42 node counts equal the records.  Up to 4 threads at nice 10.

## Findings

1. The trees are wide and shallow.  A piece root (one pair assigned) has 4,736 to 3.1 million children; nothing is
   more than 4 levels below it.  Internal nodes (with a branching term): 3.8% (a) and 5.8% (b) of the nodes.
   Nodes by depth (a): 30, 3.50e6, 1.93e7, 2.18e6, 1.65e5; (b): 12, 1.41e7, 9.01e7, 2.34e7, 5,728.
2. 94.1% (a) and 91.0% (b) of the children end at the test of one term (the last dead term of their depth).  How
   that test ends (a / b): the left kernels of the tight functionals span every b 40.9% / 37.7%; the bilinear
   equations are inconsistent 31.4% / 29.4%; the right kernels span every c 14.0% / 12.9%; no pair after
   enumerating the b 12.6% / 19.9%.
3. Stronger tests at internal nodes cut little: for every line {X, Y, X+Y} of functionals, the ranks of
   [M_X | M_Y] and [M_X ; M_Y] at most the unassigned terms with X(a) = 1 or Y(a) = 1: 1.58% (a), 3.44% (b) of the
   nodes; the same for all functionals at once: 0% (fewer than 12 unassigned terms never occurs).  Control: the
   search's own condition never fails at an internal node.
4. The child test cannot reuse the parent's work: of the tight functionals that it reads, 97.1% (a) and 95.8% (b)
   are changed by the child's pair.  The tested term has the first factor of the child's term in 21.4% (a) and 10.8%
   (b) of the tests.
5. Time (sample, one thread, pieces_a): count 46%, solve_of 15%, expand with the inlined child 15%, info 7%, a
   closure 4%, choose 4%, memset 2%.  About 4.7 us a node at nice 10 on the loaded machine.
6. An unused symmetry.  In all 42 pieces the root's pair has a stabilizer H in GL4 of order 4 to 168 (mostly 24),
   and the branching term below it has a repeated first factor (a group of 2 or 3), so the pair symmetry rule is
   off (it is for terms whose first factor occurs once; the gauge rule fixes the order inside a group).  Of the
   root's children (pieces_a), those whose pair is the least of its H-orbit (key b*4096+c) are 10.0% of the children
   and hold 19.8% of the nodes; those whose b is the least of its orbit are 27.8% and hold 69.8%.

## What it means

- Same tree, faster code: only the child test matters (91-94% of the nodes, about 80% of the time).  A faster
  implementation might give 1.5 to 2 times; not built.
- A smaller tree: a rule that joins the gauge rule and the pair symmetry for a group (one representative per orbit
  under GL_k x H, e.g. the least sequence of pairs in the order of assignment; at the group's first term its pair
  must be the least of its H-orbit, which is a valid necessary condition for that form) could cut the trees of these
  leaves to roughly a fifth (finding 6; the subtrees under a new rule are not the old ones, so this is an estimate).
  It needs a soundness argument, an implementation, and gates on known values (e.g. the leaves of class 708 at
  L = 26 with a completion).  Not known: whether the ordinary leaves branch the same way below their root.
- Correction to the cost split of 2026-12-28 08:33: the checker's 900 s limit counts a GPU node as 1 us, and the
  nodes of these leaves are mostly child tests that run on the GPU, so the checker's CPU spent on them is well below
  the 60 CPU-hours estimated then; oneleaf's part (about 220 to 250 CPU-hours of about 770) stands.

# The group rule (2026-12-28 evening)

Greg (2026-12-28): "Yes, build the symmetry rule and measure it".  All runs on up to 4 threads at nice 10.

## The rule

`patch_sym.py` makes `ccore_sym.rs` from `ccore_orig.rs` (its header has the rule and the argument; `set_grpsym`,
`set_grproot`); `symtest.rs` is the driver.  At a node below the root where no group of equal first factors is partly
assigned, let H be the elements of GL4 that fix every assigned pair (as --pairsym), and let the branching term l be in
a group g of k > 1 terms.  When H is more than the identity, l becomes the head of g, and in its subtree:

- (A) the pair (b_l, c_l) is the least of its H-orbit (key b * 4096 + c);
- (B) b_l is the least nonzero vector of the span V of the group's b: its leading bit is at most 12 - k, every other
  member has its leading bit above it, and the other members, in the order of the terms, are the reduced echelon
  basis of their own span U (not reduced at the leading bit of b_l);
- (C) c_l is the least of its coset modulo the span of the other members' c: c_l has a 0 at the leading bit of every
  nonzero vector of that span (checked as the other members get their pairs).

Why a completion survives (under the premise of --gauge: M_g = sum over g of b c^T has rank k).  Over h in H and G in
GL_k, take the least pair that term l has in h G S.  These pairs form an H-invariant set, so the least is the least of
its H-orbit (A); for fixed h they are the (b, c) with b in V \ 0 and c in the coset of c_l, so the least has
b = min(V \ 0) (B) and c least in its coset (C); then GL_{k-1} on the other members (it fixes b_l and c_l) makes them
the echelon basis of U, and the other untouched groups return to their echelon form.  h fixes the assigned pairs and
the GL act on unassigned groups only, so the result extends the node.  --set_grproot: the same at the root of a leaf
whose first factors all occur more than once (no root rule applies there), with H = GL4.

## Gates

1. Rule off: the 42 pieces give their recorded node counts, 152,667,663 nodes in all (pieces_off.txt).
2. The 15 completions of plane classes in the main session's runs/ub (copied to ub/, targets made with leafq.py): the
   leaf of each in the all-completions mode, the class of each completion being the least key over GL4 of (per group
   the matrix sum b c^T, per other term b * 4096 + c), which is the same on the whole orbit under GL4 x the GL_k of the
   groups.  Variants: old, new (the rule), root (also at the root), the same three in a test mode that branches on a
   group member whenever no group is partly assigned (CSOLVE_GSTRESS), and no GL4 rule at all (nosym, the reference,
   for the leaves whose old search has under 1,000 nodes).  In the 14 leaves that ended, every variant gives the same
   classes and the class of the known completion is among them (cmp_ub.py).  The rule fired at 1 to 420 nodes in 9 of
   them; the root variant cut classes 627 and 658 to 1/20 of their nodes (20,160 completions to 1,008, the same
   3 classes).  Class 20 (18 terms in three groups of 6) reached its limit of 900 s in both old and new, with
   24,231 classes found and the rule never applied: not a test.
3. Ordinary leaves: every verdict the same in all three variants (below).

## Measurement

- The 42 pieces of the hard leaves: 43,655,073 nodes with the rule against 152,667,663 (0.286); 272.8 against
  1,009.0 thread-seconds (0.270).  pieces_a 0.267 of the nodes, pieces_b 0.290; per piece from 0.08 to 1.0.
- Ordinary leaves: 32,000 leaves, 2,000 from each of 16 finished sub-jobs of the raise drawn with weight = leaves
  (ord/: the run's search program on each for 20 s; the leaves are from the start of each sub-job's search).  All
  refuted in all variants.  Nodes 637,524 against 904,799 (0.705); the rule fired in 377 leaves (1.2%); about half
  the leaves end at the root, so the time hardly changes (8.0 against 8.9 thread-seconds).  No leaf has all its
  first factors repeated, so the root variant changes nothing there.

## What it means

- The hard leaves of class 619 took about 220 to 250 of the Mac's 770 CPU-hours (oneleaf); at 0.27 of the time they
  would have taken about 60 to 70.  The ordinary leaves gain little.
- Not proved: the argument above is on paper; the gates test it on 14 leaves with completions, where the rule fires
  at few nodes.  A real run would want more leaves with completions (e.g. every leaf of some classes at their rank).
- The verified search would need the rule and its proof in Verus.

# The gates on plane classes (2026-12-28 night to 2026-12-29; not complete)

Greg (2026-12-28): "yes, run the stronger gates on the plane classes".  The gates of the evening test the rule on 14
leaves with a completion, where it fires at few nodes.  These run the all-completions mode on more leaves with a
completion: every leaf of a plane class at its rank (the search at the rank finds leaves with completions), and leaves
made from a known decomposition by random flips.  Everything is in `planes/`; at most 4 threads at nice 10.

## Method

- `mkip.sh C L`: the IP of plane class C at length L as the main session's run_plane4.sh makes it (with the
  transposition where the class is its own transpose).  `probe.sh`: its search for 75 s, the leaves to a file
  (`probe.txt`): only class 663 at L = 24 ended (826,473 leaves); classes 623, 625, 627, 637, 639, 644, 666 and 670
  wrote 1.1 to 9.2 million leaves in 75 s, at 0.4% to 99.7% of their jobs.  The search of class 621 at L = 22 ended
  before the probe (270 leaves).
- `run_leaves.sh` (a line a leaf) and `run_leaves_q.sh` (`symtest3 --quiet`: only the leaves that are not UNSAT):
  every leaf of a class in the all-completions mode, once per variant (old, new, root, s_old, s_new, s_root and nosym,
  as in gate 2 above).
- `flipsat.rs`: random flips from the known decomposition of a class at its rank (the main session's runs/ub); a
  decomposition whose leaf (its sorted first factors) is new is written after it is multiplied out and compared with
  the target.  100 leaves for class 595 (rank 22) and for class 639 (rank 24), 15 for class 637, and 1 for each of
  618, 621, 623, 627, 653, 663, 666 and 670 in 5 million flips.  `flipsat2.rs` (a walk with plus moves) gave 21
  leaves for class 621 and 1 for class 663 in 50 million flips; its leaves are not used.  `run_ubs.sh`: each
  decomposition through `symtest3 --ubs`, at most 300 s a leaf: the class of the known completion must be among the
  classes found.
- `cmp_leaves.py`: per leaf, the variants that ended must agree on SAT or UNSAT and, on a SAT leaf, on the set of
  classes of completions; a known class that a search that ended did not find is a difference; a result file without
  its TOTAL line is a run that did not end and is not compared.  Three faults planted on copies are each reported.
  `cmp_2026-12-31.txt` is its output on every run below.

## Results (no leaf differs)

1. Class 621 at L = 22, all 270 leaves, 7 variants: the same 7 leaves have completions, with the same classes (7,560
   completions; 107,520 with no GL4 rule).  The rule fired in 104 leaves (new) and 114 (root), among them 5 and 7 of
   the 7 leaves with completions.  Nodes: old 802,853, new 802,161, nosym 45,786,780.
2. Class 663 at L = 24, all 826,473 leaves: old, new and root find the same 8 leaves with completions, with the same
   classes.  Old left leaf 43273 undecided at its limit of 600 s (60,900,352 nodes); new and root refute it, and so
   does old with a limit of 2 hours (`c663_L24/a43273`: UNSAT, 164,879,646 nodes).  Nodes over the class: new
   36,233,997 and root 36,125,301 against 186,401,224 for old (its 82,421,930 less the 60,900,352 of the cut search,
   plus the whole search of that leaf): 0.19.  The rule fired in 246 leaves (new), 4 of them with completions.  The
   test mode over all leaves was stopped after 7 h 48 min with no line out; on the 8 leaves with completions
   (`c663_L24/sat8`) s_old, s_new, s_root and nosym give the classes of old on 7 leaves, and leaf 565427 went over
   its limit of 600 s in all four.
3. The 100 flipped leaves of class 595, 6 variants: the searches that ended (old 95, new 96, root 96, s_old 81, s_new
   94, s_root 93) agree on every leaf, and each found the class of the known completion.  The rule fired in 39 leaves
   (new, root) and in all 100 in the test mode.
4. The 100 flipped leaves of class 639, old and new only: 96 ended in each, they agree on every leaf, and each found
   the class of the known completion.  The rule fired in 82 leaves.

## Not done

- Class 639: the variants root, s_new and s_root.  Class 637: all five variants.  They were stopped at 09:28 on
  2026-12-29 (`flips/chain2.txt`): at background priority (Greg: "yes, move them to background priority") the search
  got about 1% of a core, and the limit of a leaf is wall-clock time.  Greg: "yes, stop them and rerun after the main
  run ends".
- The flips reach few leaves for most classes, so only classes 595 and 639 have 100 flipped leaves.
- The rule is not proved.  With these runs the variants agree on about 220 leaves with a completion (7, 8, 96 and 96,
  and the 14 of the evening); the rule fired in 5, 4, 35 and 82 of them with the search's own branching order, and in
  94 of the leaves of class 595 in the test mode.

# Files (2026-12-31)

- In the repository: the sources, the scripts, the result files under 300 kB and the small inputs (the targets
  `qS_c*.t`, the leaf files of class 621 and of the 9 leaves of class 663 that the results name, the flipped leaves).
- Only on the machine that ran it (`.gitignore` here): the built programs; `planes/tools/`; the IP files and the leaf
  files of the searches (up to 189 MB; `mkip.sh`, `probe.sh` and `ord/sample.sh` write them again, but a search on 4
  threads may number its leaves in another order); the results with a line a leaf of the 32,000 ordinary leaves
  (`ord/totals.txt` has their totals) and the 24,231 classes of class 20 (`ub/res_20_totals.txt`).
- `ccore_orig.rs` is ../../../ccore.rs as committed (sha256 6232ab62...); on 2026-12-31 the patch scripts gave
  `ccore.rs` and `ccore_sym.rs` again, byte for byte.
- Builds: the line at the head of each source.  `symtest2` is `symtest.rs` as it is here (built at 20:48 on
  2026-12-28) and `symtest3` is `symtest3.rs`, both with this `ccore_sym.rs`.  `symtest`, which ran `run_pieces.sh`
  (gate 1 and the measurement on the 42 pieces) and `run_ub.sh` (the variants old and new of gate 2), was built at
  20:36 from a state of `patch_sym.py` and `symtest.rs` 12 minutes older, which is not kept.  Not done: those two
  runs again with `symtest2`.
