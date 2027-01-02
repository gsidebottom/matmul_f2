# The <3,3,4> search verified with Verus: the plan (started 2026-12-24)

Greg (2026-12-24 18:42): "It might be a while before I fire it up in
AWS.  I'd like to have a Verus/Rust certified correct version when I
do.  Can we do that?"  This folder is that version: a Rust program
verified with Verus that replaces the unverified tools of `matmul/r334`
(`RUNBOOK.md` there) for a run on a Linux machine with many cores and
no GPU.  The model is the verified proof run of <3,3,3>,
`../../r22/tomar_port_2026-12-08/verus_ckern` (stage R6 of its
`PLAN_reduction.md`; "the <3,3,3> crate" below).

## The goal

One call of a verified function, `rank334_prove`.  Its contract names
only its inputs.  When it returns true, and

- **the premise T** holds: every class of Tomar's table of the 710
  classes of subspaces of the first factors has the bound of that table
  (`tomar_premise(reps, lb)`: for <3,3,4>, `lb_ok(ts, reps[c], lb[c])`
  for every class c), and
- the claims of a restart hold (a run without a stop has none),

then <3,3,4> over F2 has no decomposition with 27 terms or fewer
(`rank_ge_28()`).

The bound of a class is the column `cert_lb` of his `table_v2.tsv`
(the value that his Lean proof certifies).  Five classes have no value
there (594, 602, 689, 706, 709: his table marks them unused); they get
the bound 0, which is always true.  For every other class of dimension
4 or more `cert_lb` is the seeded bound; for 10 lines and 38 planes it
is one higher, and for the points 707 and 708 it is 26.  These are the
bounds that the unverified route takes (`mkipS9` with its `--raise`
list, `ip334`).

`lb_ok(ts, s, l)` is the statement of the <3,3,3> crate (quot.rs):
every decomposition of ts modulo the subspace with the nonzero elements
s, with first factors outside it and nonzero second and third factors,
has at least l terms.  His Lean statement says: every decomposition has
at least l terms with a first factor outside S.  The two are equivalent
on paper (a decomposition modulo S becomes one of the tensor by terms
with first factors in S).  A later stage can prove that step in Verus,
so that the premise is his statement word for word (stage S8).

## What the call does

| Phase | Content | Unverified run (RUNBOOK) |
|---|---|---|
| 1 | The ladder starts from the bounds of the table. | |
| 2 | Step A: the 38 classes of dimension 4 and 5 above plane class 619: 29 raises by their IPs and 12 steps by the transposition (42 raises without it). | 6.1 |
| 3 | Step B: 13 plane raises at L = 24, and 4 planes by the transposition (672, 660, 686, 684). | 6.2 |
| 4 | Step C: plane class 619 at L = 24, with the bounds of phase 2. | 6.3 |
| 5 | Step D: the points 707 and 708 at L = 26, with the 18 planes at 25. | 6.4 |
| 6 | Step E: every nonzero 3x3 matrix is of rank one or has a symmetry onto the point of class 707 or 708; a decomposition whose first factors all have rank one has at least 36 terms (the case of Tomar's Lemma 3.1 that the argument needs); so a decomposition with at most 27 terms has, after a symmetry, the first factor v2 or v3, and the terms outside that point are at most 26: against phase 5. | section 1, step E |

A raise of a class S from L to L + 1 is `Ladder::raise` of the <3,3,3>
crate with three additions (the LP certificates, the new completion
search, the premise of the rule for equal first factors):

1. the IP file is an input that is not trusted.  Verified code checks
   its labels against S, and every row against the ladder: the row's
   subspace has a class and a symmetry onto the representative, and its
   cap is at least L - lb(class) for the bound that the ladder has at
   that time;
2. the verified profile search lists every solution of the IP up to the
   group (each group element is checked as a symmetry of T mod S);
3. the verified completion search refutes every leaf.

Nothing in a raise depends on the order of the work, on floating point
or on the machine: the set of leaves is the set of the unverified run,
so every stage here is gated on a leaf count of that run.

## What is trusted, and what is not

Trusted:

- Tomar's table (premise T), as the driver reads it: 710 lines, each a
  basis and a bound.  Verified code builds the element list of each
  class from its basis, so the premise is stated on the bases.
- The statement itself: `is_mm334`, `decomp_of`, `rank_le`,
  `rank_ge_28` and `lb_ok`, about 60 lines to read.
- Verus (0.2026.11.22.1ce6a59, with `--no-cheating`: no `assume`,
  `admit`, `external_body`), the specifications of vstd, Z3, the Rust
  compiler, the operating system and the machine.
- With a restart: the record of the earlier process.

Not trusted (a fault in them can make the call slow or make it return
false, never true):

- the IP files (`mkipS9`, `ip334`, `iptr.py`) and the witnesses for
  rows, groups and points (new programs here, not verified);
- the LP oracle (below) and the lists of jobs;
- the driver, apart from reading the table and printing the result.
  The driver and the oracle are safe Rust (`#![forbid(unsafe_code)]`),
  so they reach the data of the verified call only through its
  interface.

Why the LP code is not verified (Greg's question of 2026-12-24).  The
solver computes in floating point, and Verus does not reason about
rounding.  A solver in exact integer arithmetic could be verified, but
it would run many times slower, and the theorem would gain nothing:
verified code checks every answer of the oracle by weak duality in
64-bit integers before the search uses it.  A wrong answer fails that
check, and the node is kept.  What a verified solver could save is the
check itself; its share of the run time is measured in S3.

## The design

**The crate.**  `verus334/src` is verified by `build.sh` and compiled by
cargo with the proofs erased, as the <3,3,3> crate.  The first factors
keep 9 bits (3x3 matrices, 512 functionals).  The second and third
factors have 12 bits (3x4 and 4x3 matrices: b < 4096, c < 4096).  The
target is 108 rows of 12 bits: row 12 x + y is row y of slice x.

**The profile search.**  The verified search of the <3,3,3> crate
(`ip_search.rs` and the modules around it: elements are the copies of
the labels, orderly generation under the group, jobs, threads inside
the proof) has no dimension of the tensor in it and is taken over.  It
has no LP bound, and without one the class searches are out of reach
(31 million nodes for a job that the LP ends at its root).  The LP
enters as an **oracle without a contract**: a trait, as `Report` is,
that the driver implements.  At a node the search gives the oracle
shared references to its state, and the oracle may answer with a dual:
rows with integer weights Y.  Verified code computes, in exact integer
arithmetic with overflow checks,

    B(Q) = sum_i Y_i (cap_i - count_i) + sum over e in Q of max(0, SC - T_e),
    T_e = sum of Y_i over the rows i with e,   SC = 2^30,

for a set Q of open elements, and proves from weak duality that every
solution below the node with all new elements in Q has
SC rem <= B(Q).  One lemma gives all four uses of the LP in
`lp/lineenum9vrf.cc`:

- B(Q) < SC rem with Q all open elements: the node has no solution
  (his prune);
- the same with Q the open elements above u: every solution takes an
  element up to u next, so the later children are not visited (the skip
  test, the lookahead cut);
- B - SC rem < T_e - SC: no solution has e (his fixing step);
- B - SC rem < SC - T_e: every solution has e (his required label).

The lookahead of his search is the case of one row with weight SC.  So
the search stays the verified search, and every bound that the oracle
finds is checked before it is used.  A wrong or weak oracle costs time,
not soundness.  The oracle itself is a port of the LP parts of
`lp/lineenum9vrf.cc` and `lp/packlp_warm.h` to safe Rust (rows by
separation, warm starts from the parent, kept duals of siblings).  No
HiGHS: where his search falls back to it, the oracle gives no answer
and the search goes on without a bound at that node.

**The completion search.**  New verified code that mirrors `ccore.rs`
node for node (the <3,3,3> kernel is another program: sets of 512
vectors, where `ccore.rs` has linear systems and a Gray code).  Its
theorem: when it returns "refuted", the instance has no completion.
Its parts and what each needs as a proof:

- Tomar's rules for a tight functional and for a functional with slack
  1 (the mathematics is in tight.rs, rank2.rs, dimgen.rs, rules.rs and
  filters.rs of the <3,3,3> crate, for 9 bits);
- the linear systems of b and of c, their solution sets, the Gray code
  over the solutions of the b-system (new);
- the root rule: a term whose label occurs once takes only the 15
  second factors that are the smallest of their orbit under GL4 (as
  sym.rs and symtab.rs for GL3);
- the symmetry of the pairs (`--pairsym`, 63 times fewer nodes), new.
  The proof needs no group: among all completions that extend the node,
  take one whose pair at the branching term has the least key.  A table
  element that fixes every assigned pair maps it to a completion that
  extends the node too, so it cannot lower the key: the pair passes the
  test.  What the run must check is only that every table element is a
  symmetry of the target (`sym_pair` of sym.rs).  A table that lacks
  elements, or is not closed under products, costs nodes, not soundness;
- the rule for equal first factors (`--gauge`), new, by the same kind of
  argument: elementary steps (b_j += b_i with c_i += c_j, and
  exchanges) keep the sum of the terms with one first factor; among
  the completions that these steps reach, one with the least sum of
  second factors and then the fewest exchanges left is in reduced
  echelon form in the order of the terms; a step that makes a factor
  zero gives a decomposition with fewer terms, which the premise
  excludes.  The premise is the bound L of the class itself, which the
  ladder holds at a raise from L.  So the rule is on in every raise,
  the points included, and Tomar's order of equal first factors is not
  needed.  The search then proves "no completion in this normal form
  extends the node", and the two arguments give the normal form back
  at each node where a rule is used;
- only the easy half of each rule is needed for soundness (a vector of
  the column space is orthogonal to the left kernel, not the converse),
  and the order of the candidates of a node is free: the node count of
  a leaf without a completion does not depend on it.
- A leaf over the node limit goes to a list and is searched again with
  its subtrees on all threads (the place of `exp/oneleaf.rs`).

No GPU.  The leaf checks run in the thread that finds the leaf.

**The last step** is new and small (phase 6 above).  The flattening
argument: with first factors u_t v_t^T, the 36 x 36 matrix with the
entries T[(i,j), y, z] at row (i, y) and column (j, z) is a permutation
matrix and a sum of r matrices of rank one, so r >= 36 by the
dimension lemma (dim.rs, for 36 vectors of r bits).

**Restarts.**  As stage R6: the driver hears of every finished step
through `Report` and writes a record; a new process starts the ladder
from the recorded bounds, and its theorem then rests on the record too.
Stage S7 adds the jobs of a long raise to the record (the model is
box_run.rs).

## Stage S2: the design of the completion search (2026-12-24)

The modules as built (all verified, 2026-12-24): `lsys` (linear
systems over F2, null basis, Gray walk), `ktab` (T(X) by rows and
columns, its information and rank, the functionals of each first
factor), `kstate` and `kinf` (the state, load, apply, unapply, the
information of the changed functionals with the stack that restores
it), `kcand` and `kcount` (the rules of a term, its two systems, count,
list), `gauge` (the normal form and its premise), `kgauge` (the rule
for equal first factors, and what a node states), `ksym` (the table of
GL4 and the tables of the root), `kroot` (the symmetric rules: the
argument by a least element, the counts and the list of the root),
`ksearch` (choose, the children, the search and its theorem).

**The state** mirrors `Solver` of ccore.rs: for every functional X
below xl the residual by rows and by columns (`resid_ok` of
filters.rs), the number u of unassigned terms that reach X, and its
information.  The information of X is valid when u >= 1: its rank
always, its families and kernels when u <= rank + 1 (ccore computes
them only then).  A term has its functionals in `tb.xs[a]`.  Between
two leaves the state is "at rest": the residuals and the information
are those of the tables, nothing is assigned.  The search restores
the state on every exit, also after a completion is found or the node
limit is reached, so a leaf costs no copy of the tables.

**The theorem of a node.**  NC(A): no completion that extends the
assignment A and is in normal form exists.  The search proves NC at
every node that it leaves without "found" and without "aborted".  A
completion is `completion_of(ts, a, b, c)` of top.rs.

**The normal form** (with the rule for equal first factors): for two
terms t1 < t2 with one first factor, the leading bit of b[t1] is below
the leading bit of b[t2], and b[t2] has no bit there.  (That b[t1] has
no bit at the leading bit of b[t2] follows.)  `gauge_of` of ccore.rs
tests exactly these facts against the assigned terms of the group.

**The premise** of the normal form: `short_free(ts, xl, r)`, no
instance of fewer than r nonzero first factors below xl has a
completion.  The raise theorem gives it from the bound of the class.

**The two arguments, as proved**:
- *Normalizing* (`lemma_normalize` of gauge.rs, a descent on the sum
  over the terms of (32 - t) b[t]).  Where two terms t1 < t2 of a group
  are not in normal form: if b[t2] has the leading bit of b[t1], the
  step b[t2] += b[t1], c[t1] += c[t2] keeps the decomposition and
  lowers b[t2]; otherwise b[t1] > b[t2], and the exchange of the two
  terms lowers the sum.  A step that makes a factor zero gives a
  completion of a shorter instance, against the premise.  The steps
  touch only the terms of a chosen set (the unassigned ones) and never
  a term that is alone with its first factor.
- *The symmetry of the pairs, and the root rule* (`lemma_sym_min` of
  kroot.rs; `lemma_argmin`: a nonempty set has an element with the
  least value of a measure in the naturals).  Among all that the search
  looks for at the node (in normal form when the rule is on), take one
  with the least key 4096 b + c at the branching term l.  A table
  element that keeps the target and fixes the assigned pairs maps it to
  a decomposition that completes the assigned terms; normalizing that
  again on the unassigned terms keeps the assigned terms and keeps l,
  when no other term has the first factor of l; and the result is in
  normal form on every group when no group is assigned in part.  So
  the image is again something that the search looks for, and its key
  at l is not lower.  The children may leave out every pair that such
  an element lowers.  At the root nothing is assigned, so this holds
  for every table element: b is one that no element lowers, and c one
  that no element fixing b lowers.
  No property of GL4 as a group is used.  The run checks, for each
  table element, that its two maps undo those of the inverse matrix on
  the unit vectors (so they keep nonzero vectors nonzero) and that
  they keep the target of the class.  The lists of the elements that
  fix a second factor need no proof: the search tests each element it
  takes.

**The rules of a term l** for a completion (b, c) (filters.rs), X in
the functionals of l:
- X tight (u = rank): b is orthogonal to the left kernel, c to the
  right kernel, and c . x = 1 for every x with R x = b;
- X with slack 1 (u = rank + 1): if b is not orthogonal to the left
  kernel, c is orthogonal to the right kernel.
ccore.rs tests "b outside the column space" at the root by its table
`xcol`; the verified search tests "b not orthogonal to the left
kernel" there too.  The two are equal (the kernel is the annihilator of
the column space), so the tree is the same, and the proof needs only
the direction that is easy.

**What count and list must give**: count(l) = 0 only if no pair
passes the rules; list(l) holds every pair that passes them.  The b run
over the solutions of the b-system by the Gray code over its null
basis (`lsys`), the c over a particular solution plus the null basis of
the c-system.  The order of the children is not that of ccore.rs (no
sort): on a leaf without a completion the node count does not depend
on it.  `choose` takes the term with the least count, ties to the
lowest term, as ccore.rs.

**The gates of S2** compare verdict and node count leaf by leaf with
`csolve --pairsym --gauge` and `leafcheck --gauge`.

## The brief's first reading, checked (2026-12-24)

1. *Dimensions.*  1,919 lines of the <3,3,3> crate have one of the
   literals 9, 81, 511, 512, 729.  The twelve IP modules have 12 of
   them.  The largest carriers (info.rs, target.rs, rules.rs: 402
   lines) belong to the old kernel, which is replaced, not ported.  In
   the modules that are ported each literal is the first factor (kept)
   or the second or third (12, 4096) or the target (108 rows): Verus
   rejects a wrong choice in a proof, but not in a statement, so the
   statements (`is_mm334`, `decomp_mod`, `lb_ok`) are compared by hand
   and tested against the unverified tools (gate S1).
2. *The LP bound.*  Confirmed, with more than the prune: the fixing
   step, the required label and the skip test of `lineenum9vrf.cc` are
   the same inequality (above).
3. *The completion search.*  Confirmed.  One change: the rule for equal
   first factors replaces Tomar's order everywhere (the unverified
   point searches ran without it; `csolve --gauge` gives the node
   counts to compare with).
4. *Symmetries.*  `sym_wit` of ip_sym.rs has the swap of the second and
   third factors already (<3,3,3> has the same transposition), and
   `Ladder::mono` moves a bound along a symmetry.  Both carry over,
   since b and c have the same length here too.
5. *The last step.*  Only the case "every first factor has rank one"
   of Lemma 3.1 is needed.
6. *The point IPs.*  417,198 rows each.  The <3,3,3> crate did its
   point IP with 416,943 rows and its kept table with 3.78 million rows
   (a class and a group element for each, checked in 7 s).  The rows
   need no witness under each group element when they are "semantic"
   (ip_sem.rs: the first factors of a decomposition keep every row
   whose subspace has its bound).
7. *One call.*  45 raises (29 + 14 + 2), 16 steps by the transposition,
   then phase 6.

A point that the brief does not have: his table has no certified bound
for five classes (above).  No IP of the route has a row of them.

## Stages

Each stage ends with Verus at 0 errors (`--no-cheating`), its gate, its
negative controls (planted faults that Verus must reject), and a record
in `runs/`.  The estimates are working days of this session on the Mac
while the unverified search has its cores (at most 4 threads here).

| Stage | Content | Gate (values of the unverified run) | Estimate |
|---|---|---|---|
| S1 | The base for (9, 12, 12): vectors, ranks, the dimension lemma, terms and residuals, the target of 108 rows, `is_mm334`, decompositions modulo a subspace, the cap lemma, padding, transport with the swap, `check_sym`. | The verified `check_sym` accepts generators of G0 and the transposition on <3,3,4> and rejects the transposition without the swap; the quotient target of verified code for the classes 619, 605 and 707 equals the files of `leafq.py`. | 1 day |
| S2 (done but for (d)) | The completion search: (a) Tomar's rules and the root rule; (b) the symmetry of the pairs; (c) the rule for equal first factors with its premise; (d) one leaf on all threads: moved to S7. | Verdict and node count of every leaf equal `csolve`: `gate/monster_c619.a` (64 leaves, 1,514,678 nodes with both rules), `gate/inst126_c619.a` (2,000 leaves: 615 refuted at the root, 297,683 nodes), `gate/open_c628.txt` (2,309,384 nodes), the 22,499 hard leaves of class 658 in each mode; `gate/sat_c605.a`: no leaf refuted, every completion found is checked by verified code. | 2 to 3 days |
| S3 (gate passed; the 14 leaf-rich jobs not run) | The profile search with certificates: the sets, the model and the canonicity test taken over; a new, small search (decision 6); the oracle trait; the weak-duality lemma; prune, cut, fixing, required element.  The oracle in Rust, first single rows, then the LP. | The 60 benchmark jobs of class 658 at L = 24: 78,165 leaves; the 14 leaf-rich jobs: 4,515,614 leaves, job by job. | 2 to 3 days |
| S4 (done but for the point gate, which waits for a faster oracle) | The raise and the ladder: the table as the premise, row witnesses, group witnesses with the transposition, the premise of the rule for equal first factors from the ladder, steps by the transposition.  The programs that find the witnesses. | Class 640 from 23 to 24: RAISED, 247,623 leaves; point 707 at L = 25 from a table with 25 for it: RAISED to 26, one leaf; two classes of step A (132 and 221: 1 and 6 leaves). | 1 to 2 days |
| S5 (verified; gate passed on a short route) | The last step and the one call `rank334_prove`; the driver with the record. | A short run of the whole call on a table with the route's bounds planted for the long steps returns true; without one of them false; 12 negative controls. | 1 day |
| S6 | Speed against the unverified tools on the same jobs (search alone, leaf checks alone, a whole raise, a point search), on the Mac and in the Linux container; the build on Linux; the runbook section. | Times of the 60 jobs, of class 640, of point 707 at L = 25, beside `run_plane4.sh` with GPU=0; all nine gates of `gate/run_gates.sh` that have a verified counterpart. | 1 to 2 days |
| S7 | Optional: (a) the jobs of a raise in the record, so that a stop inside class 619 or a point search loses minutes; (b) one leaf on all threads (the place of `exp/oneleaf.rs`).  Without (b) a leaf of 3e8 nodes holds one thread for about an hour and a half while the other threads go on; (b) is needed only if leaves of 1e10 nodes turn up. | (a) A raise stopped by SIGKILL and continued gives the leaf count of the run without a stop.  (b) The node count of `gate/open_c628.txt` from all threads. | 1 to 2 days |
| S8 | Optional: premise T in Tomar's words (every decomposition has at least l terms with a first factor outside S). | Verus. | 1 day |
| S7 as done (2026-12-25) | The port of `../ccore.rs` commit 30d90e0 into the completion search (parts g, d, c, b); (a) above stays open, (b) was done in S6 as the pieces of a hard leaf. | Every output line on the 14 leaf sets of that commit's gates. | done |
| S9 | The finer last step (see below): the lift test, the completion search and the point raise in lift mode, the last step from the bound 27 of class 707, the bound 26 of class 708 and its lift fact. | The completions of the four leaves of class 708 pass the verified lift test; planted lifts of rank 0 and 1 fail; random cases against a Gray code over all lifts; the four leaves in lift mode as `../exp/allcomp`. | 4 to 5 days |

In all 8 to 12 working days for S1 to S6, and about 30,000 lines of
verified code (the <3,3,3> crate: 31,371 lines, 1,182 items, Verus 12 s
a build).  About 17,000 of them are taken over with small changes.

## Stage S9: the finer last step (2026-12-25)

Why: commit 6c9a921 of the main session found four leaves of class
708 at L = 26 with a completion, so T mod v3 has rank 26 (v3 = 84, the
anti-diagonal 3 x 3 matrix) and the last step with both point classes
at 27 cannot hold: step D of the route stops at class 708.  Greg
(2026-12-25 15:00): "yes, commit it and start the finer last step".

The argument (the main session's `../runs/gate/allcomp_708_2026-12-25.txt`):

- A decomposition of <3,3,4> with r <= 27 nonzero terms has a first
  factor of rank 2 or 3 (`lemma_rank_one_36`), and a checked symmetry
  maps it to v2 or v3 (`check_matrices`, `lemma_transport`).
- v2: the bound 27 of class 707 excludes it (`lemma_cap`), as now.
- v3: with Tomar's bound 26 for class 708, `lemma_cap` gives r = 27
  and exactly one term with the first factor v3.  The other 26 terms
  decompose T modulo v3 with first factors outside {0, v3}, and with
  their own first factors as the lift, T minus the 26 terms is the one
  term v3 (x) x (x) y.
- So rank >= 28 follows from `lb_ok(v2, 27)`, `lb_ok(v3, 26)` and a
  new fact `no_lift(v3, 26)`: no decomposition of T modulo v3 with 26
  terms whose first factors avoid v3 has a lift (first factor a_t or
  a_t + v3 for each term) that leaves a remainder v3 (x) x (x) y.  The
  raise of class 619 stays a premise of both point searches.

The parts:

- **S9a, the lift test** (`src/lift.rs`).  `small_lift(ts, v, a, b,
  c, r)`: the lifted terms and one more term v (x) x (x) y (x or y may
  be 0) decompose T exactly.  With p the highest bit of v and M_0 =
  T(e_p) + sum over t of bit p of a_t times b_t c_t^T, such a lift
  gives M_0 = sum of lambda_t b_t c_t^T + x y^T.  A certificate for
  x != 0 is a 12 x 12 matrix W with x^T W = 0, b_t^T W c_t = 0 for
  every t, and <W, M_0> = 1: then no lambda and no y fit, and rank 0
  is the case y = 0.  An unproved elimination finds the 4,095
  certificates; verified code checks each one.  Gate: the 8
  completions of the four leaves pass (their least rank is 3);
  planted lifts of rank 0 and 1 fail; random affine spaces against
  the least rank by a Gray code over all lifts.
- **S9b, the completion search in lift mode.**  At a completion the
  search runs the lift test on the terms in the coordinates of T (the
  representatives of the cosets, by the map back of `src/qmap.rs`) and
  goes on when it passes; what it looks for becomes a completion with
  a small lift.  Its symmetry rules must keep that: the root rule and
  the pair symmetry use elements of GL4 that act on b and c only, and
  when they fix the full target (checked at run time) they keep the
  rank of every remainder; the order of equal first factors permutes
  terms with one coset, whose two lifts are the same; the rule for
  equal first factors (`--gauge`) stays off.  Gate: the four leaves
  give the 8 completions of `../exp/allcomp`, all passed; leaves
  without a completion as before; a planted leaf with a small lift is
  found.
- **S9c, the point raise in lift mode** (`src/raise_lift.rs`): the
  raise of class 708 at L = 26 proves `no_lift(v3, 26)`: no 26 terms
  modulo v3, with first factors outside {0, v3} and nonzero pairs, have
  a small lift.  The leaves are searched in lift mode, with the vector
  of the label of each element as the representative of its first
  factor (`mode_claim` of `src/kleaf.rs`).  Each group element of the
  IP has a witness as a symmetry of <3,3,4> itself (k = 9) that fixes
  v and maps the representative of each element into the coset of the
  representative of its image (`g_lift_with`, checked by
  `GroupCheckLift`).  Such a symmetry maps a small lift to a small lift
  (`lemma_lift_transport`), and the image instance is the instance of
  the image solution after a permutation of its terms
  (`lemma_lift_perm`) and other representatives of the same cosets
  (`lemma_lift_rep`): the descent `theorem_ip_lift`.  `theorem_raise_lift`
  then follows `theorem_raise`: R terms modulo v with a small lift give
  a solution of the IP by the labels of their first factors, and its
  instance has a small lift.  The rule for equal first factors is off,
  so the bound of v itself is not needed.  The ladder keeps the facts
  (`Ladder::nl`, `Ladder::raise_lift`).
- **S9d, the last step and the one call** (`src/last.rs`,
  `src/main_theorem.rs`): `theorem_last_fine` takes the bound 27 of
  v2, the bound 26 of v3 and `no_lift(v3, 26)`.  For v3, `lemma_cap`
  with the bound 26 leaves r = 27 and exactly one term with the first
  factor v3 (`lemma_ccount_ge2`), and the other 26 terms with that term
  as the last term v3 (x) x (x) y are a small lift (`lemma_drop_lift`,
  by `lemma_tsum_drop`).  `Ladder::last_step_fine` asks the ladder for
  the two bounds and the fact; the one call has the steps `RaiseLift`
  and `LastFine`, and its contract does not change.  The route
  (`runs/route/make_route.sh`): step D raises class 707 from 26 to 27
  and class 708 at 26 in lift mode, step E is `lastfine 707 708`.

## Stage S6: what is known to be needed (2026-12-25)

1. **The oracle on the point IPs.**  A point IP has 412,879 rows in
   the model.  The oracle separates by a pass over all rows at every
   round of an LP; the unverified search has four changes for these
   IPs that the port does not have yet (`SEPT`: the pass by bit
   planes, 64 rows at a time; `HOTX`: the 1,024 rows that entered LPs
   last are tried first; the Devex rule of the dual simplex; the
   lookahead in one pass for wide masks).  With them the whole point
   search of class 707 at L = 25 takes 232 CPU-seconds there.  None
   of this touches verified code.  (2026-12-25: all four are ported,
   and the drivers of raises take them, with the LP to depth R - 1
   (`LPBACK=1`), for an IP of more than 64 labels, as
   `../run_plane4.sh` does.  Measured so far: 1,289 CPU-seconds with
   the hot rows and the LP only to R - 4.)
2. **The tuned settings of the plane searches** (`WARMX`, `FREEX`,
   `SKIPX`, `LPBACK`): ported on 2026-12-25; the oracle takes 1.7
   times the cycles of the tuned unverified search on the benchmark.
   The unverified completion search became 3 times as fast on point
   leaves with commit 30d90e0 (the same tree with less work: rank
   updates without elimination, early ends of the counts of the
   candidates); the verified one mirrors the code before it.
3. **Uneven jobs on 192 threads** (done on 2026-12-25, in rounds; see
   the status entry of 09:10).  A design that stays verified and
   loses no work: the oracle may tell the search to *spill*.  From
   then on the search of a job does not go into a child; it gives the
   child's prefix to a second sink that keeps it as a job.  The
   statement of a job becomes: every canonical solution that extends
   it is accounted for by the leaf sink or extends a spilled job.
   The threads run in rounds: the spilled jobs of a round are the jobs
   of the next.  The oracles (not verified) share a count of idle
   threads and ask for a spill when a thread is idle.  Nothing is
   searched twice, and the proof is the proof of `refine`.
4. **The route.**  `rank334` takes a route file (a raise, a step by
   the transposition or the last step a line).  The route of the run
   has the 41 steps of step A, the 13 plane raises with 4 steps by the
   transposition, class 619, the two points and the last step; its IP
   files come from `mkipS9`, `iptr.py` and `ip334` with the bounds that
   the ladder has at that step.  A script that makes them in order is
   to be written, with a short version for a gate.
5. **Restarts.**  A run of `rank334` is one process.  The record that
   it writes is a log, not an input: a second process cannot take the
   bounds of the first.  For the long run that is stage S7 (a).
6. The build on Linux, the speed table against `run_plane4.sh` with
   `GPU=0`, the runbook section.

## Decisions taken at the start

Each is mine and can be changed; the reasons are measurable.

1. **The verified program is the search, not a checker of a trace.**
   Tomar's search can write a proof trace, and his `lechk9vr.cc`
   replays it.  A verified replay would need the trace of 3.7e10 nodes
   of one plane through a pipe and new records for our changes of his
   search.  The oracle gives the same separation of finding and
   checking inside one process.
2. **The rule for equal first factors in every raise** (above).
3. **The oracle in safe Rust**, not his C++ through a foreign
   interface: no code that can write to the memory of the proof.
4. **One build for all steps**, with sets of 576 elements (9 words: a
   point IP at L = 26 has 513 copies of its 255 labels).  The <3,3,3>
   crate measured 0.3% for the wider sets on a large class.  Measured
   again in S6; two builds if the planes lose more than a few percent.
5. **Static jobs**, cut deeper than depth 3, with the long jobs cut
   again (`split`, `heavy`, `split2` of ip_threads.rs, the long jobs
   found by their elements).  The unverified search shares work inside
   a job (`--donate`); a verified version of that is not in the first
   version.
6. **A new, small profile search, with every cut from the oracle**
   (2026-12-24, at the start of S3; it replaces "the verified search of
   the <3,3,3> crate is taken over").  The search of the <3,3,3> crate
   keeps its own lists of the rows that can still bind (1,400 lines of
   proof, 90 MB a thread for a point IP), and the oracle would keep
   Tomar's row counts beside them: the same work twice at every node.
   Instead the verified search holds only the prefix, the set of the
   open elements and the canonicity lists.  Every exclusion comes from
   the oracle as a dual and is checked by the one weak-duality lemma:
   a single row with the weight SC is his lookahead, a row that is
   full excludes its elements, an LP dual prunes, fixes or requires.
   A leaf with a violated row is dropped when the oracle names the
   row.  What the search proves is unchanged: every feasible canonical
   sequence that extends the prefix is recorded as a leaf.  The oracle
   is then a port of the whole state of `lp/lineenum9vrf.cc` (counts,
   lookahead, LP) to safe Rust.  The leaves do not depend on the
   oracle's cuts only if it finds every violated row at a leaf; the
   leaf counts of the gates test that.

## Dropped for a first version

- The GPU.
- Tomar's order of equal first factors (decision 2).
- Lemma 3.1 in full (the sum of the ranks is at least 36).
- Proof of the found side: a leaf with a completion makes the call
  return false; the completion is printed and checked by verified code
  (`is_decomp`), but "rank exactly L" is not a theorem of the call.
- Work sharing inside a job, HiGHS, NEON code written by hand.
- x86-64 is not tested (the code has nothing specific to ARM).

## Risks

1. **Speed.**  The run on 192 cores costs about $11.31 an hour.  Three
   places can lose time against the unverified tools: the verified
   search over elements against his search with one 64-bit word a mask
   and NEON; the oracle against his tuned LP code; and uneven jobs on
   192 threads without work sharing.  Target: at most twice the CPU
   time of the unverified run without its GPU.  Measured in S3 and S6
   before any long run; the 60 jobs of class 658 are the benchmark
   (26 CPU-seconds for his search with our changes).
2. **Rare, very large leaves** (class 619 and the points: 1e8 to 1e10
   nodes).  S2 (d) is for them; the size of class 619 is not known to
   a factor of 3 for any program.
3. **The new proofs** (pairs, equal first factors, Gray code).  If the
   rule for equal first factors resists, Tomar's order is the fallback
   (order.rs has its proof); class 619 then costs 2 to 4 times more on
   its costly leaves.  The symmetry of the pairs has no fallback: the
   route needs it.
4. **Memory** of a point search: the rows by depth are about 90 MB a
   thread (17 GB on 192 threads).
5. **This Mac is busy** until the unverified search ends: Verus and the
   gates run on at most 4 threads.

## Status

- 2027-01-01 18:35: **a route step for a containment in the driver,
  and the three raises with it** (`runs/mono`, `README.md` there;
  Greg: "yes, add the containment step to the driver").  The step
  `mono C C2` of `rank334`: class C gets the bound of class C2 when a
  map a -> P a Q, or a -> P a^T Q, sends the representative of C into
  the representative of C2.  48 lines in `oracle/src/route.rs`
  (`mono_sym` finds the map) and `oracle/src/bin/rank334.rs`; the
  driver is not verified, and no file of the verified crate changes:
  `Ladder::mono` took a containment before.  Verus after the runs:
  1,471 verified, 0 errors.
  - Gate (`runs/mono/gate.sh`, 8 checks passed): the classes 689, 690
    and 706 get 22, 22 and 24 from the classes 596, 601 and 691; a
    containment that needs the transposition; one that gives nothing
    new; three that do not hold stop the route with no bound; `tr`
    keeps its words.  The gates of S4 and S9d passed again with the
    changed driver (their records have the new date).
  - The route `mono 689 596`, `mono 690 601`, `mono 706 691` and the
    four raises of `runs/caps` (the same IP files), 4 threads: call A
    with Tomar's table and only `--set 690=0`, call B with the
    smallest table (605 classes of dimension 2 to 8 at their
    `cert_lb`, every other class 0).  Both: 689 and 690 RAISED to 23
    with no job, 412 RAISED to 22 (61,130 leaves), 706 RAISED to 25
    (one job, 4 nodes, no leaf).
  - So the three values that `runs/caps` set by hand are steps of the
    verified call, and the premise is Tomar's table without its value
    for class 690 (A), or 605 of its values alone (B).
  - Not done: the step in `raise_v`; a run on Linux with the changed
    driver; the 4 compiler warnings of `oracle/src/lpo.rs`, which are
    older than this change.
- 2027-01-01 16:50: **three raises without a leaf in the verified
  program, for the analysis of <3,4,4>** (`runs/caps`, `README.md`
  there).  The paper session asked for them; Greg's word to its
  question "Want me to ask the analysis session to build the exact
  certificate, and the Verus session to run the three raises in the
  verified program?": "Yes".  No file of the crate changes; Verus
  after the runs: 1,471 verified, 0 errors.
  - One call of `rank334` on 4 threads with Tomar's table and `--set
    689=22,690=22,706=24` (690 lowered from 23; 689 and 706 have no
    value in `cert_lb`; the three values follow by monotonicity from
    the classes 596, 601 and 691, on paper).  Every IP is made by
    `mkipS9` with `--raise` for every class: the bound of the ladder
    at that step.
  - Class 689 at L = 22 and class 690 at L = 22: RAISED to 23 with no
    job (the verified split returns no job).  Class 412 at L = 21, a
    raise of step A: RAISED to 22, 61,130 leaves as the unverified
    route, 488 s.  Class 706 at L = 24, with 689 = 690 = 23 and 412 =
    22: RAISED to 25, one job, 4 nodes, no leaf.
  - The contract gives: IF every class has the bound of the changed
    table THEN R(689) >= 23, R(690) >= 23, R(412) >= 22 and R(706) >=
    25.  `min.sh` ran each raise again in a call of its own with the
    bound 0 for every class that its IP does not name: the same
    results.  Together they use 608 of the 710 classes, and not the
    points 707 and 708, class 709, the 23 of class 690, or a raised
    bound of our route but 412 = 22.
  - Not done: a route step for a containment in the driver
    (`Ladder::mono` takes one; the driver offers it only for the
    transposition), which would make the three set values steps of
    the verified call.  Offered to the paper session, not made.
- 2027-01-01 14:30: **the gate runs of the group rule that waited for
  the end of the Mac's run of class 619, and the first runs again with
  the program of the recorded source** (`runs/hardprof`, `RESULTS.md`
  there, "The reruns of 2027-01-01"; unverified experiments, no file of
  the verified search changes, Verus did not run).  Why now: the main
  session stopped the Mac's raise of class 619 by hand at 13:05 on
  Greg's word ("let's stop the run as we found out that our result is
  not new"; the earlier claim of the bound 28 is in `../README.md`),
  and Greg had said on 2026-12-29 "yes, stop them and rerun after the
  main run ends".
  - Two scripts (`rerun_2027-01-01.sh`, 13:13 to 13:36, and
    `rerun2_2027-01-01.sh`, 13:39 to 14:12), every step with code 0,
    at nice 10 on the free machine; the flipped leaves on 8 threads
    (the limit of 4 threads of risk 5 was for the days of the raise).
  - The 42 pieces and the first gate (14 known completions, the
    variants old and new) with `symtest2`: every result line as in the
    first runs (`cmp_sym2.py`, which reports each of four planted
    faults): 152,667,663 and 43,655,073 nodes (0.286), 521.2 and 138.3
    thread-seconds on the free machine.  `rebuild_check.sh`: the two
    gate programs built again from the recorded sources equal the
    programs that ran in every byte of code and data (48 bytes of
    build identifier and signature differ).  This closes the gap of
    the entry below (a program 12 minutes older than its source).
  - The 100 flipped leaves of class 639, six variants on the free
    machine: 98 leaves ended in every variant, no leaf differs, the
    other two are over 300 s in every variant.  The 15 flipped leaves
    of class 637, six variants: every leaf ended, no leaf differs; the
    test mode changes no search there, so its three variants are no
    further test for that class.
  - The variants now agree on 238 leaves with a completion.  Not
    done: a proof of the rule, anything of it in the verified search.
  - No file of this folder calls the bound 28 new (searched on
    2027-01-01).  The records of the run on the AWS machine are still
    not on the Mac.
- 2026-12-31 22:45: **the profile of the hard leaves of class 619 and a
  group rule for the completion search, as unverified experiments**
  (`runs/hardprof`, `RESULTS.md` there; the work of 2026-12-28 and
  2026-12-29, committed on Greg's request of 2026-12-31 to the main
  session for every session: "Do we have anything outstanding that we
  should commit and push for safe keeping from this session or any of
  it's children?" and "Yes, and pass my request on to the
  sub-sessions").  No file of the verified search changes.
  - The profile (Greg: "Yes, profile to see how much faster could
    save"): 42 pieces of the leaves of class 619 that went over the
    leaf checker's limit in the main session's run, 1.53e8 nodes, every
    node count as recorded.  The trees are wide and shallow (at most 4
    levels below a piece root, 4% to 6% internal nodes); 91% to 94% of
    the children end at the test of one term; the pair at a piece root
    has a stabilizer in GL4 of order 4 to 168 that no rule uses,
    because the branching term below it has a repeated first factor.
  - The group rule (Greg: "Yes, build the symmetry rule and measure
    it"; `patch_sym.py` makes `ccore_sym.rs` from a frozen copy of
    `../ccore.rs`): at a node where no group of equal first factors is
    partly assigned and the stabilizer H of the assigned pairs is more
    than the identity, the branching term of a group becomes its head,
    with the least pair of its H-orbit, the least nonzero b of the
    span of the group's b and the least c of its coset.  Its argument
    is on paper (RESULTS.md), not in Verus.
  - Measured (4 threads, nice 10): the 42 pieces 43,655,073 nodes
    against 152,667,663 (0.286), 272.8 against 1,009.0 thread-seconds;
    32,000 ordinary leaves of class 619 637,524 against 904,799 nodes,
    every verdict the same; all 826,473 leaves of class 663 at L = 24
    0.19 of the nodes.
  - Gates, no leaf differs (`cmp_ub.py`, `ub/cmp_ub.txt`;
    `planes/cmp_leaves.py`, `planes/cmp_2026-12-31.txt`): the
    all-completions mode gives the same classes of completions in
    every variant (the rules of the raise, the group rule, the group
    rule at the root too, these three in a test mode that applies the
    rule far more often, and no GL4 rule) on 14 known completions of
    plane classes; on all 270 leaves of class 621 at L = 22 (7 with
    completions); on all leaves of class 663 at L = 24 (8 with
    completions; the test mode only on those 8); on 100 leaves with a
    known completion made by random flips for class 595 (6 variants)
    and for class 639 (two variants).
  - Not done: the other variants of class 639 and the runs of class
    637, stopped on 2026-12-29 (Greg: "yes, stop them and rerun after
    the main run ends"; the Mac's run of class 619 goes on); the
    pieces and the first two variants of the 14 known completions ran
    with a binary 12 minutes older than the recorded source, and those
    runs are not repeated; no proof of the rule; nothing of it is in
    the verified search.
  - The run on the AWS machine: the main session passes on, from
    Greg's paste of the summary of the agent there, that the verified
    run ended with PROVED at 00:05 UTC on 2027-01-01.  This session has
    not seen its records (`rank334.record`, `rank334_C.record`, the
    outputs of the Linux gates); they are on the AWS machine and
    belong in this folder when they are copied to the Mac.
- 2026-12-27 08:55: **the second pass over the hard leaves** (Greg:
  "Yes, add the second pass"; the AWS machine ran step C, class 619,
  for 10 h 25 min with the code of 9771917).
  - Why: a leaf over `--maxnodes` (2,000,000) in its first completion
    search is a hard leaf; the hard leaves waited for the end of the
    rounds and were then searched one after the other, each on all
    threads in pieces of `--hardmax` nodes, a few seconds a leaf while
    most threads wait for the largest piece of a round.  Class 619 has
    many: in 1.17e9 leaves of the main session's present run its leaf
    checker stopped 205 at 900 s (those decided: 1.4e8 to 2.6e9 nodes),
    and step A on the Mac had 30 hard leaves in 1.57e6 leaves; so about
    20,000 to 50,000 hard leaves (an estimate), one to four days of
    step C on 192 cores.
  - The change (`src/ip_par.rs`): the rounds are `run_pass` (the jobs
    with a node limit until a round gives no job back; true: every
    canonical solution that extends a job has the claim or extends a
    hard leaf of the pass).  `run_threads` runs the first pass with
    `maxnodes`; a hard leaf with a completion (answer 1) or not an
    instance (3) ends the run there (`only_limit`, no proof needed: it
    only returns false); when `secondmax` is greater than `maxnodes`
    the second pass runs the hard leaves as jobs (a sequence extends
    itself), each on one thread, all threads at once, with the limit
    `secondmax`; the leaves that are left go to the pieces as before.
    KShared, `ip_prove`, `Ladder::raise`, `Ladder::raise_lift` and
    RaiseIn have `secondmax`; the contract of `rank334_prove` does not
    change.  Drivers: `--secondmax N` in rank334 and raise_v (default
    300,000,000; a lift step gets 0) and in liftjobs_v (default 0); the
    step lines print the hard leaves after the second pass and its
    counts; rank334 says of a run with `--set` that its statement is
    about the changed table.  Verus: 1,471 verified, 0 errors.
  - Gate (`runs/second/gate_second.sh`, `gate_second.txt`), 8 of 8,
    4 threads: the raises of the S4 gate (132, 221, 640 from 22 and
    from 23) with `--maxnodes 40` keep their leaf counts (1, 6, 0,
    247,623); class 640 at L = 23 has 10,713 hard leaves: with
    `--secondmax 300000000` all refuted by the second pass, no piece,
    117.3 s; with `--secondmax 2000 --hardmax 50` 10,667 refuted there
    and 46 left for 207,283 pieces, 120.3 s; with no second pass all
    in 1,010,950 pieces, 383.2 s (the path of the record of 2026-12-25
    11:35); class 221 with `--secondmax 1` (not above `--maxnodes 1`):
    no second pass, 411 pieces; rank334 on `raise 132; raise 221` with
    `--maxnodes 1`: every leaf refuted by the second pass; the four
    leaves of class 708 at L = 26 (liftjobs_v, `--maxnodes 10`): lift
    mode, all refuted by the second pass with 3,434 nodes (the sum of
    the S9b gate); normal mode, the 4 completions found there, NOT ALL
    REFUTED; lift mode with `--secondmax 100`: 4 over its limit, each
    then refuted on one thread.  Tests 6 to 8 need the main session's
    files of class 708 and are skipped where they are missing.
  - Negative controls (`runs/second/controls_second.py`,
    `controls_second.txt`): 8 of 8 rejected (a pass that ends with jobs
    left taken as done; a failed round taken as done; the hard leaves
    of a round dropped; the jobs given back dropped; the first or the
    second pass taken as done when it failed; a hard leaf dropped
    before the second pass; the leaves that it left dropped).
  - Regressions with the new code (2026-12-27, 4 threads):
    `runs/s9/gate_last.sh` the same five lines; `runs/s4/gate.sh`
    passed (class 640 from 23 to 24: 247,623 leaves, 113.1 s);
    `runs/s9/gate_hardlift.sh` 5 of 5; `runs/route/gate_tr.sh` 5 of 5
    (plane 621 at L = 22 now ends after the first pass with its 7
    leaves with a completion as open leaves, no second pass, no piece);
    the Linux test with a new line for the second pass
    (`runs/linux/test_2026-12-27.txt`): passed, the build 37 s.
  - Not done: a run on more than 4 threads; the number of hard leaves
    of class 619 is an estimate.
  - The test of one real leaf of class 619 in pieces (2026-12-26 22:28;
    `runs/m619/hardleaf_test.txt`): leaf 34 of `open_leaves`, refuted
    by `exp/oneleaf` with 143,558,114 nodes: UNSAT with 157,558,099
    nodes, 3,670,184 pieces, 15 cut, 2 rounds, 440.5 s on 4 threads.
  - RUNBOOK.md: the option, the run from step C on (section 5), the
    estimate of the hard leaves of class 619 (section 6).
- 2026-12-26 11:25: **checks before the run on the AWS machine** (Greg:
  "I'd like to try what we have on the AWS machine if it is ready.
  Please commit and push the latest"; the lift-limit work committed and
  pushed as 89e880b).
  - `runs/route/make_route.sh` made the whole route on the Mac in 81 s:
    57 raises, 1 raise in lift mode, 4 steps by the transposition and
    the finer last step; 58 IP files.  Its log shows that `../iptr.py`
    adds the transposition t(a) = P a^T Q to the group of 12 of the
    IPs: 9 of the 13 planes of step B (for four of them P and Q are not
    the identity, e.g. class 680: P = (1, 6, 4), Q = (1, 2, 6)), class
    619 and both points.  No verified raise had run such an IP: the
    gates made their IPs with mkipS9 and `../ip334` alone.
  - Gate (`runs/route/gate_tr.sh`, `gate_tr.txt`), 5 of 5, on IPs made
    as the route makes them, through `raise_v`; in each the verified
    group check covered every group element, the transposition too:
    point 707 at L = 25 (P = Q = 1; 191 of 191): RAISED 25 to 26 with
    its 1 leaf, and NO LIFT in lift mode; plane 688 at L = 22 (P = (1,
    3, 7), Q = (1, 2, 5); 293 of 293): RAISED 22 to 23; plane 621 at
    L = 22 (P = Q = (2, 1, 4); 15 of 15): NOT RAISED at stage 5 (7
    leaves with a completion: Tomar's bound 22 is its rank); point 708
    at L = 25 in lift mode (335 of 335): NO LIFT, 0 leaves, in 1,204 s
    on 4 threads against 1,849 s without the transposition.  A point
    IP at L = 24 has no element, so it checks no group element (a first
    version of the gate used one).
  - Linux (`runs/linux/test.sh` in the container `rust:1.94-bookworm`,
    aarch64 like the Graviton cores, no network, the dependencies
    vendored): the code of 89e880b builds in 29 s and gives the lines of
    the test of 2026-12-25 (`runs/linux/test_2026-12-26.txt`).
  - Still not done: a run on more than 4 threads, and the whole route.
- 2026-12-26 09:45: **the node limits of lift mode, and a measurement
  of lift mode on class 708 at L = 26** (unverified drivers only; Greg:
  "yes, fix the limit, add the gate and measure"; S9d committed as
  63c3677 and pushed with 520b4e0, 5a65720 and ed1a717 on his "commit
  the S9d work ... and push if there is no reason not to").
  - The fault: in lift mode `src/ip_par.rs` searches every hard leaf
    again after the rounds, one after another, on one thread, with the
    node limit `hardmax` (lift mode cannot cut a leaf into pieces).  The
    drivers gave a lift step `--maxnodes` (2,000,000) for the first
    search and `--hardmax` (1,000,000, the size of a piece in a normal
    raise) for the second, so no hard leaf of a lift step could be
    refuted: the real run would have ended with NOT PROVED at class 708
    on its first hard leaf.  Sound, but no gate had a hard leaf in lift
    mode.
  - The fix (`oracle/src/bin/rank334.rs`, `raise_v.rs`): a lift step
    takes `--liftmax` (default: none) for both limits, so every leaf of
    a lift step is searched to its end in its job, in the rounds, and
    no leaf waits for the phase of one thread; a leaf over `--liftmax`
    ends the step with NOT PROVED.  `liftjobs_v` keeps `--maxnodes` for
    the first search and takes `--liftmax` for the second, so that the
    path of the hard leaves can run.  The verified code is unchanged:
    the limits are arguments of `Ladder::raise_lift`.
  - Gate (`runs/s9/gate_hardlift.sh`, `gate_hardlift.txt`), 5 of 5:
    the four leaves of class 708 at L = 26 with a completion in lift
    mode with `--maxnodes 10`: 4 hard leaves, all refuted on one thread,
    3,474 nodes (the 3,434 of the whole searches and 10 for each first
    search); with `--liftmax 100`: an open leaf at the node limit;
    `rank334` on the route `lift 707 P` (class 707 at L = 25) with
    `--maxnodes 1`: NO LIFT, no hard leaf, the leaf refuted in its job
    with its 14 nodes; with `--liftmax 5`: NOT PROVED, an open leaf at
    the limit; `raise_v` with `--liftmax 5`: NOT PROVED.
  - Measurement, first part (`runs/s9/measure_lift708.sh`, `.py`,
    `.txt`; not a gate), on the main session's run of class 708 at
    L = 26 (read only): only 225 of its 128,174 jobs have a leaf, and
    the three largest (5794, 6204, 5795) hold 93% of the 11.87 million
    leaves and took about 10 hours of one thread each; its leaf checks
    ran without the rule for equal first factors, as lift mode does,
    and took 6.8 of its about 210 CPU-hours.  On 1,310 leaves (50 small
    jobs with a leaf; 90 random sub-jobs three levels below the three
    largest jobs held 1 leaf): lift mode gives the node count of the
    normal mode on every leaf, the verified total equals that of the
    unverified leaf checker (74,445 nodes), lift mode takes 1.03 times
    the CPU of the normal mode (1.20 times its cycles), and no leaf
    passes 2,000,000 nodes (the largest 21,910).  A first try drew 600
    jobs at random: 5 leaves; and the search program wants the jobs of
    its job file numbered from 0.
  - Measurement, second part (`runs/s9/measure_lift708_big.sh`, `.py`,
    `.txt`): 2,880 random sub-jobs of the three largest jobs in 48
    batches of 60, each on one thread with 240 s (9 batches over the
    limit, with the first of their leaves only): 69,948 leaves, of them
    6,445 at random (at most 500 a batch) in the completion searches:
    again the node count of the normal mode on every leaf in lift mode,
    the verified total equal to that of the unverified leaf checker
    (214,972 nodes), lift mode 1.08 times the CPU of the normal mode
    (1.04 times its cycles) and 1.34 times that of the unverified leaf
    checker; in lift mode the median leaf needs 5 to 12 nodes and the
    largest 19,344; none passes 2,000,000.  The batches over the limit
    hold most leaves, so these leaves are no uniform sample of the jobs'
    leaves (the ended batches scaled up give far fewer leaves than the
    jobs have).  The profile searches were compared only on 24 sub-jobs
    of about 1 s each, mostly start-up: no ratio from them, so the
    estimate of step D keeps the ratio 2.0 of class 707 at L = 25.
  - What the run's own data bound: its leaf checker's limit of one hour
    a leaf was never reached, and the most its node total grew in one
    interval (32 s on 12 threads) was 108.9 million nodes.

- 2026-12-25 23:45: **stage S9d, the finer last step and the one call**
  (the crate verifies with 1,468 items, 0 errors; Greg: "yes, commit
  it and go on with S9d"; S9c committed as ed1a717, not pushed).
  - `src/last.rs`: `theorem_last_fine`: with the bound 27 of v2, the
    bound 26 of v3 and `no_lift(v3, 26)`, no decomposition of <3,3,4>
    has 27 terms or fewer.  For v3, `lemma_cap` with the bound 26 leaves
    r = 27 and exactly one term with the first factor v3
    (`lemma_ccount_ge2`); without it the other 26 terms avoid v3, and
    with it as the last term v3 (x) x (x) y they are a small lift
    (`lemma_drop_lift`, by `lemma_tsum_drop`), which `no_lift`
    excludes.  `Ladder::last_step_fine` asks for the bound 27 of the
    class of v2, the bound 26 and the fact `no_lift` of 26 terms of the
    class of v3.
  - `src/main_theorem.rs`: the steps `RaiseLift` (`Ladder::raise_lift`)
    and `LastFine`; the contract of `rank334_prove` does not change.
    `oracle/src/bin/rank334.rs`: the route lines `lift CLASS IP_FILE`
    and `lastfine C2 C3`; `runs/route/make_route.sh`: step D raises
    class 707 and searches class 708 in lift mode, step E is
    `lastfine 707 708`.
  - Gate (`runs/s9/gate_last.sh`, `gate_last.txt`) on a planted table,
    Tomar's with the 17 plane classes 689 to 705 at 26 and class 707
    at 27 (every statement there is about that table): the planes at 26
    give every label of the point IP of class 708 at L = 26 the cap 0
    (`../ip334 --assume-classes`), so the model is empty and the raise
    in lift mode takes 6 s.  The route `lift 708; lastfine 707 708`:
    NO LIFT, then PROVED; the finer last step without the raise in lift
    mode, the old last step after it, and the finer last step with 707
    at its bound 26: NOT PROVED; the old last step with both points
    planted at 27: PROVED.  The first run of the script failed before
    any search: macOS `seq -s,` ends its list with a comma, which made
    an empty class in the planted list.
  - Negative controls (`runs/s9/controls_last.py`, `controls_last.txt`):
    10 of 10 rejected: the finer last step without `no_lift` or with
    the bound 25 of v3; the ladder step without the check of the fact,
    with a fact of 25 terms, with the bound 25 of the class of v3 or 26
    of the class of v2; the term of v dropped without the premise that
    it is the only one; the entries without term t one off; a sum
    without its term t taken as the sum of the others; the one call
    taking the finer last step as passed.
  - Not run: the finer last step on Tomar's table.  It needs class 707
    raised from 26 to 27 (its search at L = 26 is done unverified, under
    the condition on class 619) and class 708 at L = 26 in lift mode,
    each about twice the CPU of the unverified search (RUNBOOK.md,
    section 6: step D about 850 CPU-hours), and the raise of class 619
    before them.
- 2026-12-25 23:15: **stage S9c, the raise of a point in lift mode**
  (the crate verifies with 1,461 items, 0 errors; Greg: "yes, commit
  it and go on with S9c"; S9a and S9b committed as 5a65720, not
  pushed).
  - `src/raise_lift.rs` (new): `no_lift(ts, v, l)`: no l terms modulo
    v, with first factors outside {0, v} and nonzero pairs, have a
    small lift.  `g_lift_with`: a group element of the IP with a
    witness as a symmetry of <3,3,4> (k = 9) that fixes v and maps the
    representative of each element (the vector of its label) into the
    coset of the representative of its image.  `theorem_ip_lift`: the
    descent of `theorem_ip_sel` with small lifts in the place of
    completions.  `theorem_raise_lift`: with the bounds of the spaces of
    the rows, `ip_proved_lift` gives `no_lift(ts, v, R)`; the bound of
    v itself is not needed, since the rule for equal first factors is
    off.  `GroupCheckLift` and `element_reps` are the checks at run
    time.
  - `src/lift.rs`: y < 4096 in `lift_dec`; a small lift as r + 1 terms
    modulo the empty list and back (`lemma_lift_mod`, `lemma_mod_lift`,
    and with the last term zero `lemma_lift_mod0`, `lemma_mod0_lift`);
    P is linear (`lemma_qval_xor9`); a symmetry with P(v) = v keeps
    small lifts (`lemma_lift_transport`, by `lemma_transport`); other
    representatives of the cosets (`lemma_lift_rep`), the terms in
    another order (`lemma_lift_perm`), a small lift is a decomposition
    modulo v (`lemma_lift_decmod`) and gives a decomposition of the
    quotient (`lemma_lift_quot`).
  - `src/raise.rs`: the permutation of `lemma_inst_perm` is its own
    lemma (`lemma_inst_sigma`), used by both raises.
  - The search: `KernSink` and `KShared` have the lift mode
    (`LiftIn`, `mode_claim`; the key of the threads has the full target
    and the representatives); a hard leaf in lift mode is searched again
    on one thread with the node limit hardmax (the pieces stay in the
    normal mode); `ip_prove(.., lift)` checks a point, no rule for equal
    first factors and at most 31 terms, and its contract in lift mode
    is `ip_proved_lift`; `GroupWit` has the full P (`fprow`), which
    `group_wits` of the oracle crate fills.
  - The ladder: `Ladder::nl` (the facts `no_lift` by class, in the
    invariant under the premise) and `Ladder::raise_lift`;
    `raise_v` has the step `lift:IP_FILE:CLASS`.
  - Gate (`runs/s9/gate_raise.sh`, `gate_raise.txt`, in a clean copy
    of the commit): class 707 at L = 25 RAISED from 25 to 26 in the
    normal mode without the rule for equal first factors and NO LIFT at
    R = 25 in lift mode, with the same leaf and the same counts of the
    completion search (1 leaf, 14 nodes); a wrong full witness for one
    group element: NOT PROVED at stage 3 (the group check); lift mode
    with the rule for equal first factors: NOT PROVED at stage 2.
    Class 708 at L = 25 (`gate_raise_708.txt`, 31 minutes a run on 4
    threads): RAISED and NO LIFT, no leaf in either mode.  The first
    version of the script compared the nodes of the profile search too,
    and failed on 8,525,445 against 8,534,319: the spill gives jobs back
    by timing, so the nodes differ from run to run of one IP; the
    script now compares the leaves, the failed cuts and the completion
    search.
  - Gate of the threads (`runs/s9/gate_liftjobs.sh`,
    `gate_liftjobs.txt`, through `oracle/src/bin/liftjobs_v.rs` and the
    verified `run_threads`): the four leaves of class 708 at L = 26 with
    a completion, as jobs of full length: in lift mode all 4 refuted,
    3,434 nodes, the sum of the counts of the S9b gate; in the normal
    mode all 4 have a completion and the run fails.
  - Negative controls (`runs/s9/controls_raise.py`,
    `controls_raise.txt`): 14 of 14 rejected: the group check without
    P(v) = v, without the cosets of the images, without the symmetry of
    the full target, or with a symmetry of the quotient by eight
    functionals; the representatives one bit off; the statement without
    first factors outside the point; the witness of a group element
    without P(v) = v; the transport of a small lift by a symmetry that
    need not fix v; the lift mode of ip_prove for a zero vector; the
    representatives of a leaf taken from the values; the claim in lift
    mode with the values as representatives; the key of the threads
    without the representatives; a hard leaf in lift mode searched in
    the normal mode; the ladder records a lift fact for a class that is
    not a point.
  - Not done: the pieces of a hard leaf in lift mode (a hard leaf runs
    on one thread with the node limit hardmax); the raise of class 708
    at L = 26 itself (the unverified search took about 160 CPU-hours
    for 49,000 of its 58,469 jobs, `../runs/raise4/c708_L26/times.txt`).
- 2026-12-25 15:46: **stage S9b, the completion search in lift mode**
  (the crate verifies with 1,428 items, 0 errors; `dfs` with
  `rlimit(60)`).
  - The search state has `lift: LiftData` (on, the full target, v, and
    the representatives of the first factors of the leaf), in every
    frame beside the instance.  What the search looks for (`inp`) gets
    the conjunct: in lift mode, no rule for equal first factors, at
    most 31 terms, a full target of 108 rows, and a small lift of the
    pairs (`src/kgauge.rs`).  At a completion `dfs` runs the verified
    lift test; when it passes, the node has nothing to look for
    (`lemma_leaf_nolift`, by `lemma_lift_agree`: the only completion of
    a full node is its own pairs).  The root rule and the pair symmetry
    keep their proofs: in lift mode `syms` asks every element of GL4 to
    keep the full target too (`keeps_full`, checked at run time), and
    `lemma_sym_min` carries the small lift through the element
    (`lemma_lift_sym`).  `solve` in lift mode refuses the gauge rule and
    more than 31 terms, and its answer 0 says `!has_lift_completion`
    (`lemma_root_nc_lift`).  The pieces of a hard leaf stay in the
    normal mode for now (`solve_piece` asks for it).
  - Gate (`runs/s9/gate_search.sh`, `gate_search.txt`, through
    `examples/ksolve_v.rs --lift`): the four leaves of class 708 are
    refuted in lift mode with the node counts and completion counts of
    `../exp/allcomp`: with the pair symmetry 269, 2,459, 370 and 336
    nodes and 2 completions each, with the root rule only 58,081,
    567,953, 45,097 and 36,365 nodes (those of Tomar's own search) and
    1,440, 104, 104 and 192 completions; 600 point leaves of class 707
    (no completion) give every line of the normal mode (98,755 nodes);
    leaf 1 with a planted full target where its first completion has a
    lift of rank 1, and one of rank 0, is not refuted (SAT, after 1,344
    completions that passed, with the symmetry rules off because GL4
    does not keep such a target).
  - Negative controls (`runs/s9/controls_search.py`): 9 of 9
    rejected (`runs/s9/controls_search.txt`): the lift test ignored,
    run on the quotient first factors or by another vector, the lift
    mode with the gauge rule or with 32 terms, the claim of a leaf as
    no completion at all, the tables not asked or not checked to keep
    the full target, and what the search looks for without the lift.
  - Next, S9c, the point raise in lift mode.  The orbit argument of the
    raise (`theorem_ip_sel`) moves a solution to the canonical one of
    its orbit by an element of the group of the IP, which is checked as
    a symmetry of the quotient only (`g_good_sel`: `sym_wit` with k = 8
    for a point).  A small lift lives in the full target, so in lift
    mode every element needs a witness as a symmetry of <3,3,4> with
    P(v) = v (k = 9) whose image on the quotient is the element's action
    on the values; then a lift moves with it (`lemma_transport` on the
    decomposition with the extra term; the swap turns M into M^T).
    Also needed: a small lift does not depend on the order of the terms
    (`lemma_inst_perm`) nor on the representative of a coset (a and
    a + v give the same two lifts).  The leaf sink in lift mode sets
    the representatives from the labels of the solution's elements.
- 2026-12-25 15:35: **stage S9a, the verified lift test** (the crate
  verifies with 1,418 items, 0 errors; Greg: "yes, commit it and start
  the finer last step"; stage S7 committed as 520b4e0, not pushed).
  - `src/lift.rs`: `small_lift(ts, v, a, b, c, r)` says that some lift
    of the first factors (a_t or a_t + v) and one more term v (x) x (x)
    y decompose the target exactly.  `check_no_lift` computes M_0 (the
    rows of T(e_p) plus b_t c_t^T for the terms with bit p of a_t, p
    the lowest bit of v), and for each of the 4,095 vectors x != 0 a
    certificate W from an unproved elimination (`find_cert`: the dual
    system in rows of 144 bits, back substitution), which it checks:
    x^T W = 0, b_t^T W c_t = 0 for every term, <W, M_0> = 1.
    `lemma_no_lift`: the certificates exclude every small lift, rank 0
    included (y = 0).  The proof reads the slice p only, so it holds
    for any first factors with these pairs, not only for lifts.
  - Gate (`runs/s9/gate_lift.sh`, `runs/s9/gate_lift.txt`, through
    `examples/lift_v.rs`): the 8 completions of the four leaves of
    class 708 that `../exp/allcomp` lists with the pair symmetry and the
    1,840 without it all pass (1.8 ms a completion); 12 planted targets
    (each of the four completions with a lift that leaves rank 0, 1 or
    2): every answer agrees with the least rank over all 2^26 lifts by
    a Gray code, and the 8 of rank 0 and 1 are rejected; 600 random
    cases with 16 terms and 240 with 20 agree with the Gray code (least
    rank 0, 1: rejected; 2, 3 or more: passed).
  - Negative controls (`runs/s9/controls_lift.py`): 9 of 9
    rejected (`runs/s9/controls_lift.txt`): each check of a certificate
    left out, the last x left out, a wrong M_0 (no terms, the wrong
    bit, a row short), rows of more than 12 bits, and the statement of
    a certificate without x^T W = 0.
  - Also verified (for S9b): a lift as r + 1 terms slice by slice and
    back (`lemma_lift_slices`, `lemma_slices_lift`), a lift reads only
    the first r pairs (`lemma_lift_agree`), and an element of GL4 that
    keeps the target keeps small lifts (`lemma_lift_sym`).
  - Next, S9b: the completion search in lift mode.  What it looks for
    gets the conjunct "a small lift on the full target, with the
    labels of the leaf as first factors"; a completion that passes the
    lift test ends its node like a dead one; the gauge rule stays off;
    in lift mode the tables of GL4 are checked to keep the full target
    too.  Without the gauge rule the verified search has no order of
    equal first factors either (Tomar's search has one), so its trees
    on point leaves can be larger: to be measured on leaves of class
    708 before the run.
- 2026-12-25 14:40: **stage S7, parts c and b** (the crate verifies
  with 1,383 items, 0 errors, `dfs` with `rlimit(30)`; Greg: "yes, go
  on with c then b").
  - c (`src/kvirt.rs`, `update_virtual` in `src/kinf.rs`, `update_sel`
    and `fill_info` in `src/ksearch.rs`): a functional that the first
    test of a child reads gets its information from the parent's,
    without an elimination.  The case of the rank-one rule comes with
    its certificates (y0, k0, v, w; `find_case`), each one checked
    against the parent's residual M = R + b c^T.  The kernels of R come
    from those of M by the case, and each vector is checked
    (`push_checked`), so the information has its facts (`info_kok`) by
    the checks alone.  The families stay the parent's: a solution of
    R x = b is made from them by the case (`solve_v`) and checked where
    the count reads it (`prep_x`).
  - The invariant (`inf_ok`) asks nothing at a stored slack of 2 or
    more, except for a full information (`kf`, the families and kernels
    of an elimination) up to slack 3: a child derives its information
    from it.  So the wait moved by one: a functional waits from parent
    slack 5 on, where ccore waits from slack 4.  A functional that
    waits keeps the parent's information with the old rank, and the
    invariant cannot excuse it at a stored slack of 3.  A full
    information is made for every functional of the branching term
    before the children of a node with 4 or more (`fill_info`, ccore's
    expand), and for a derived one when the child lives on (ccore's
    materialize).
  - b (`src/rank1.rs`, 67 items): rank(M + b c^T) is rank M + 1 in
    case 1, rank M - 1 in case 5 and rank M in the others, from the
    certificates; every matrix has a rank witness (`src/rankex.rs`, by
    recursion, since Verus has no loops in proof code).  The rank of a
    child's functional comes from the parent's stored rank when the
    certificates pass, else from `rank12`.  The parent's rank is a fact
    (`pinf_ok`) that `branch` proves after `apply` and that `dfs` and
    `update_sel` carry with the flag pv; the first node of a piece has
    no such fact and uses `rank12`.
  - Why the full information at slack 2 and 3 (scratch copies with
    counters, the first 300,000 nodes of the large point leaf): the
    unverified search derives 11.8 million functionals there, 9.7
    million of them with parent slack 2 or 3, and eliminates 5,774; the
    verified search with the derivation at slack 0 and 1 only derived
    2.2 million and eliminated 9.6 million.  Now it derives 11.8
    million and eliminates 1.5 million (those with parent slack 4).
  - Gate (`runs/s7/gate.txt`): the 14 sets, every output line as before
    the port.  CPU cycles against the verified search before the port
    (3 processes beside the machine's load): 7,839 point leaves 1.62
    times as fast, the large point leaf 1.64, 64 costly leaves of class
    619 1.43, the 14 leaves over the limit 1.40, 3,000 plane leaves
    1.58 (1.25 with the gauge rule), 100 leaves with a completion of
    each of five classes 1.07 to 1.22.  Part b alone gave 1% to 8%; the
    full information at slack 2 and 3 a further 10% to 26% on refuted
    leaves, and 2% to 7% more cycles on leaves with a completion.
  - Against the unverified csolve of commit 30d90e0 (its record): the
    7,839 point leaves 445.6e9 cycles for 209.0e9 (2.1 times), the
    large leaf 47.3e9 for 14.9e9 (3.2), the costly leaves of class 619
    23.5e9 for 16.9e9 (1.4), the leaves over the limit 184.4e9 for
    132.0e9 (1.4).
  - Profile now (`sample`, the large leaf): the list of candidate
    pairs 18%, the case search and the update 21%, the counts about
    25%, the copies of the information (190 bytes) on every update and
    in the undo about 10%.  Not ported: a (the pair goes into the
    residuals only for a child with children), e (the pair symmetry
    while the candidates are listed), f (the functionals of slack 1 read
    per b), the cache of y0 and v per b.
  - Negative controls (`runs/s7/controls.py`): 24 of 24 rejected
    (`runs/s7/controls.txt`): the checks of part d, the checked
    solutions, the derived kernels, the wait, the invariant, the full
    information, the five cases, the ranks and the flag pv.
  - The route of the one call needs the point classes 707 and 708 at
    27.  Commit 6c9a921 of the main session reports leaves of class 708
    at L = 26 with a completion (T mod v3 has rank 26), so step D stops
    at class 708 and `rank334_prove` cannot return true on that route.
    The finer last step of that commit (every completion of the leaves
    of class 708, and a test of every lift) has no verified counterpart
    yet.
- 2026-12-25 13:25: **stage S7, the port of ../ccore.rs commit
  30d90e0 into the verified completion search, parts g and d** (the
  crate verifies with 1,287 items, 0 errors; Greg: "port the 30d90e0
  speedups into the verified completion search").
  - Gate (`runs/s7/gate.sh`, record `runs/s7/gate.txt`): the leaf sets
    of that commit's gates (copied from
    `../runs/scratch_keep_2026-12-25/night2/set` into `runs/s7/set`),
    every output line (verdict, node count, completion) equal to the
    verified search before the port (`runs/s7/vbase`); on the sets
    without a completion that is also csolve's line.  The 14 sets
    pass after each step.
  - Profile before the port (`sample`): on the large point leaf
    `update_info` 57% and the counts about 20%; on 7,839 ordinary
    point leaves `update_info` 51% and the counts 34%.
  - g (ksearch.rs): a run counter per depth beside the dead-term hint;
    after four nodes in a row that lived on, `choose` leaves out its
    pass of capped counts.  No proof reads hints.  Cycles: 0 to 18%
    fewer (8% on the 14 leaves of class 707 over the limit with the
    gauge rule, 18% on 100 leaves of class 605).
  - d (kcount.rs, kcontra.rs, kcand.rs): the count ends at once when no
    b is left, and before the walk looks for an odd set of tight
    equations whose bilinear forms add up to zero (then no pair obeys
    the rules: `lemma_contra`).  The elimination that finds the set is
    not proved; `check_contra` checks the set.  The table of the
    functionals with slack 1 is made only before a walk
    (`prep_x`, `prep_m`).  g and d together: 3% (costly leaves of class
    619) to 15% (100 leaves of class 706) fewer cycles, 9% on the large
    point leaf, 11% on plane leaves.
  - Next, the large part: c (the information of the functionals that
    the first test of a child reads, derived from the parent's without
    an elimination) and b (the rank by the rank-one rule).  `update_info`
    is half the time.  c needs two relaxations of the invariant: a
    functional whose stored rank gives slack 2 or more needs no facts
    (no rule reads it), and the information without the families of
    the column and row spaces, with every solution of `prep_x` checked
    at run time.  b needs a proof that rank(M + b c^T) is rank M + 1,
    rank M or rank M - 1 in the five cases, from certificates found at
    run time; the crate has no proof yet that every matrix has a rank
    witness.
- 2026-12-25 11:35: the pieces inside a raise: class 640 from 23 to
  24 with `--maxnodes 40 --hardmax 50` on 3 threads: 236,910 leaves
  refuted by the first search and 10,713 hard leaves, each refuted in
  pieces of 50 nodes on all threads: RAISED, 247,623 leaves, no failed
  cut, 420 s.  The drivers printed the leaves less the hard leaves (a
  rule of the old last round, where a hard leaf was counted twice);
  they print the leaves now, checked on the classes 132 and 221 with
  every leaf hard (1 and 6 leaves; 10 and 1,611 pieces).
- 2026-12-25 11:15: **the gates of S4 and S5 pass with the present
  code, the point search included** (`TH=4 FULL=1 bash
  runs/s4/gate.sh`, record `runs/s4/gate.txt`; the crate verifies with
  1,249 items, 0 errors): the seven steps of the ladder with their
  leaf counts (class 640 from 23 to 24: 247,623 leaves, all refuted,
  no failed cut), the three refusals, the one call PROVED with the
  bound 27 planted for both points and NOT PROVED without one, and the
  point search of class 707 at L = 25 from a table with 25 for it:
  RAISED to 26 with its one leaf, 1,199,743 nodes, 1,233 jobs in 4
  rounds (2,615 jobs given back by the spill), 271 s on 4 threads.
  Step A of the route (42 raises through the one call, 3 threads, 79
  minutes; `runs/route/`, record in the scratchpad): every leaf count
  is that of the unverified record, the largest 820,835 (class 465 at
  L = 22); the call ends NOT PROVED there, as it must on a route
  without the last step.  The plane benchmark again with the final
  oracle (`runs/s3/bench60.txt`, S3 BENCHMARK PASSED): plain 0.926,
  tuned 1.727 times the cycles of the unverified search, the same
  78,165 leaves.  The Linux test again with the final code
  (`runs/linux/test_2026-12-25b.txt`, LINUX TEST PASSED); its two
  benchmark jobs have exactly the Mac's node and cut counts (7,238 and
  61,689 nodes; they moved from 7,266 and 61,645 with the fused
  multiply-add in the LP, the leaves did not).
- 2026-12-25 11:10: **one hard leaf on all threads** (verified; the
  crate verifies with 1,249 items, 0 errors).  Why: a hard leaf was
  searched by one thread; class 707 at L = 26 had a leaf of 1.2e9
  nodes in the unverified run, about 5 hours on a Mac core and 9 on a
  Graviton core, while the other threads wait.
  - `src/kpiece.rs` (new): a piece of a leaf is a path from the root of
    its completion search, a list of steps (term, b, c).  The search of
    a piece (`Kern::solve_piece`) assigns the steps one after the other
    as `branch` assigns a pair (`branch_path`, `dfs_path`, each step
    checked: a term assigned already or a pair out of range gives the
    answer 3 and no claim), then searches the node at the end with the
    unchanged `dfs`.  The expansion (`expand_node`) lists the children
    of that node instead: the pairs of the term that `choose` picks, as
    `children` lists them.  What a piece looks for (`piece_inp`): a
    completion of the instance, in normal form under the premise of the
    rule when it is on, with the pairs of the path.  Claims: a search
    that answers 0 says the piece has none; an expansion that answers 0
    says that a piece that has one has a child that has one; a leaf
    with a completion has a root piece with one (`lemma_leaf_piece`).
  - `src/ip_hard.rs` (new): `refute_leaf_par` expands the root one level
    on its own thread, then runs the pieces in rounds on all threads; a
    piece over `hardmax` nodes is expanded and its children go to the
    next round.  A round proves: when a piece of the round has
    something to look for, a piece of the next round has.  So when a
    round gives no piece back, the leaf has no completion.
  - `src/ip_par.rs`: after the ordinary rounds, the hard leaves are
    searched one after the other, each with `refute_leaf_par` on all
    threads (no more last round with one leaf a thread).  The drivers
    take `--hardmax` as the size of a piece, default 1,000,000 nodes.
  - Gate (`runs/s6/pieces.sh`, record `runs/s6/pieces.txt`, 3
    threads, pieces of 2,000 nodes): **S6 PIECES GATE PASSED**.  The
    64 costly leaves of class 619 and the 2,000 leaves of
    `gate/inst126_c619.a` are all refuted; the 200 leaves of class 605
    with a completion (pieces of 20,000, at most 2,000,000 nodes a
    leaf): none refuted, 176 completions found (the S2 gate: 159 with
    its limit of 300,000 nodes); the leaf of class 628 is refuted with
    2,627,224 nodes in pieces for 2,309,384 in one search (14% more),
    8.4 s on 3 threads.
  - Two changes the gate asked for, both outside the claims: a thread
    that finds a completion sets the shared piece counter to its end,
    so the round ends at once; and `refute_leaf_par` takes a limit on
    its nodes (a raise passes none).  The pieces run round by round, so
    a completion that one search meets early can come late with small
    pieces (`sat39` of class 605: 7,134 nodes in one search; not found
    in 120 s with pieces of 2,000; 0.12 s with pieces of 20,000).  A
    refuted leaf has every piece searched, so there the order does not
    matter.
  - Negative controls (`runs/s6/controls.py`, record
    `runs/s6/controls_2026-12-25_1125.txt`): 16 of 17 rejected; the one
    accepted ("a piece over the limit that is not expanded") is no fault
    (such a piece goes to the failure branch and the thread claims
    nothing); it is replaced by "a piece over the limit, counted as
    refuted", which Verus rejects.  The S4 and S5 controls on the code
    before the pieces: 49 of 49 rejected
    (`runs/s4/controls_2026-12-25_1050.txt`); the script has 48 now
    (the last round of the hard leaves is gone).
  - A cost: a piece over the limit is searched in vain up to the limit
    before it is expanded.  On a large leaf that can double the nodes;
    on 192 threads the wall time of a leaf of 1.2e9 nodes falls from
    hours to minutes.
- 2026-12-25 10:05: **the Linux test passes**
  (`runs/linux/test.sh`, record `runs/linux/test_2026-12-25.txt`):
  the container `rust:1.94-bookworm` (aarch64, rustc 1.94.1, no
  network; the dependencies vendored from the local cargo cache with
  `cargo vendor`) builds both crates in 1 minute 15 seconds on one CPU;
  two benchmark jobs give the Mac's node counts (7,266 and 61,645) and
  leaves; the raises of the classes 132 and 221 and the one call on a
  short route (true with the bound 27 planted for both points, false
  without one) behave as on the Mac.  The point search: the rank-one
  step of a pivot is two thirds of the dual simplex and is vectorized;
  a fused multiply-add there gives 757.5 CPU-seconds for 768.3, within
  the noise, so the tuning of the point search stops at 2 times.
  `RUNBOOK.md` (draft) is brought up to date: the options of a raise,
  the restart from the step lines of a record, what is missing.
- 2026-12-25 09:50: the plane benchmark again with a frozen binary
  (`runs/s3/bench60.txt`, S3 BENCHMARK PASSED in both settings, the
  same 78,165 leaves in all four runs, no failed cut): plain 0.925,
  **tuned 1.718** times the CPU cycles of the unverified search.
  Step A of the route through the one call (`rank334`, 3 threads,
  record in the scratchpad) is at its 14th raise; every finished
  raise has the leaf count of the unverified record
  (`../runs/gate/class619_ladder_2026-12-24.txt`): 132: 1, 146: 1,
  221: 6, 374: 68, 376: 76, 399: 68 and 401: 76 (the transposes of
  374 and 376), 412: 61,130 (6 hard leaves, refuted in the last
  round), 413: 0, 419: 9, 420: 201, 427: 62,098, 429 at 21: 0.  A
  Linux build test runs in the container `rust:1.94-bookworm` (no
  network; the dependencies vendored from the local cargo cache).
- 2026-12-25 09:25: **the point search, compared fairly.**  The
  unverified search, run on one thread from the root on the same
  point IP (707 at L = 25) with the settings of `../run_plane4.sh` and
  under the same load as my runs: 1,110,343 nodes, one leaf, 384.5
  CPU-seconds (`DONE` line with the counts by depth).  My search with
  the same settings (now: the LP to depth 24, `LPBACK=1`, the hot
  rows, `WTAU=0.1`, Devex, the pass that stops after 40 rows, 40 rows
  a round, `--look 8`): 1,199,510 nodes entered, of which its
  lookahead ended 91,193 at their entry (the unverified search does
  not count those, its lookahead runs before it enters a child):
  1,108,317, almost its count; the same leaf; 1,088 CPU-seconds.  So
  the trees are the same, and my oracle takes **2.8 times** the CPU
  time, not 4.7: the 232 CPU-seconds of 2026-12-23 were measured with
  less load and in 589 jobs.  My earlier run with the LP only to
  depth 21 had about the same nodes (1,264,615 entered): the LP depth
  is not what made the difference.  Where my time goes: the
  separation pass 60%, the dual simplex 25%.  A new pass (the bound in
  halves by bit planes for 64 rows at a time, each label once with its
  weight, as the unverified pass does): **768 CPU-seconds, 2.0 times
  the unverified search**, the same leaf.  The nodes by depth, mine
  (entered minus ended by the lookahead) against the unverified
  `DONE` line: depth 8 144,132 / 144,915; depth 10 247,844 /
  245,974; depth 12 125,008 / 124,567; depth 14 7,558 / 7,401: the
  same search, level by level.  What is left: the dual simplex (about
  a third of the time) and the pass itself.
- 2026-12-25 09:00: **the hard leaves no longer hold the end of a
  round.**  The crate verifies with 1,223 items, 0 errors.  Before,
  a thread searched its hard leaves (over the node limit `maxnodes`)
  again with `hardmax` at the end of its round, so one leaf of 3e8
  nodes (an hour and more) would have kept every other thread
  waiting.  Now a thread gives its hard leaves back as jobs of full
  length (a sequence extends itself: `lemma_hard_in_jobs`), and after
  the last ordinary round one more round searches all of them at once
  with `hardmax`; a leaf that stays open there makes the run fail and
  goes to the driver.  `job_ok` has two lists now (spilled jobs, hard
  leaves).  Test: class 640 at L = 23 with `--maxnodes 40`: 10,713
  leaves went to the last round and were refuted there; the refuted
  leaves add up to 247,623 again (RAISED to 24, no failed cut).
  Negative controls of S4 and S5 on the snapshot before this change:
  47 of 48 rejected (`runs/s4/controls_2026-12-25_0950.txt`); the one
  accepted is no fault (a round that is ok when a thread failed: its
  jobs are in no list, so the check that every job ran refuses the
  round), and it is out of the script now.  The script has 49
  controls for the new code, not yet run.
- 2026-12-25 08:40: **the spill: one long job no longer holds one
  thread** (S6, point 3), and a faster oracle.  The crate verifies
  with 1,222 items, 0 errors.
  - Verified (`ip_dfs.rs`): before each child the search may ask the
    oracle whether to spill (`IpOracle::spill`).  From then on the
    search of the job does not go into a child; it gives the child's
    prefix back as a job (`IpDfs::spilled`).  The statement of a job
    is now: every canonical solution that extends it is accounted for
    by the sink, or extends a spilled job.  After each child the
    search also asks the oracle again for cuts at the node (the skip
    test of `../lp/lineenum9vrf.cc`), checked as at the entry.
  - Verified (`ip_par.rs`, rewritten): the jobs run in rounds.  A
    round runs its jobs on one thread for each oracle; the jobs that
    the threads give back are the jobs of the next round.  A round
    proves: every canonical solution that extends one of its jobs has
    the claim of the raise or extends a job of the next round.  When a
    round gives no job back, every canonical solution has the claim.
    The oracles come back from the threads and serve the next round.
  - Not verified (`oracle/src/lpo.rs`): the oracles of a raise share a
    counter of the threads that have no job left in the round.  An
    oracle asks its search to spill when that counter is above 0 and
    its job has at least `--spill N` nodes (default 20,000), and not
    within 3 levels of the leaves.
  - Test: class 640 at L = 23 cut only at depth 1 (45 jobs), 4
    threads, `--spill 2000`: 7 rounds, 3,975 jobs given back, again
    **247,623 leaves, all refuted**, no failed cut.
  - The oracle, ported from `../lp/lineenum9vrf.cc` (each keeps the
    leaves of every job tested): the skip test after an ended child
    and at the entry of a node (`SKIPX=2`), the counts of the rows by
    bit planes (`PLANEX`, `oracle/src/planes.rs`), the bound in halves
    in the separation pass, the hot rows (`HOTX`), a separation pass
    word by word that may stop early (`SEPSTOP`), the Devex rule
    (`WDEVEX`), and `--point` for the settings of a point IP.
  - Benchmark (`runs/s3/bench60.txt`, 60 jobs of class 658, S3
    BENCHMARK PASSED in both settings): plain 3.69e11 cycles for the
    4.01e11 of the unverified search (ratio 0.92); tuned 1.32e11 for
    7.72e10 (**ratio 1.71**; it was 2.71).  The binary of that run is
    not certain: the script did not yet freeze it, and I rebuilt the
    oracle while it ran (the default settings did not change in those
    builds).  The script freezes it now.
  - Point 707 at L = 25, the profile search alone on one thread
    (`ipsearch`, one job from the root): with the tuned settings and
    the hot rows, **1 leaf, 1,264,615 nodes, 1,289 CPU-seconds** (the
    unverified search: 232).  Without the hot rows it did not end in
    40 minutes.  A run with all point settings is going.
- 2026-12-25 01:10: **a correction of the entry below, and the two
  records that were still running.**
  - The entry of 01:00 says that the oracle with `--tuned` takes 1.22
    times the cycles of the tuned unverified search.  **That is
    wrong.**  My run by hand gave the settings of the unverified
    search as one unquoted variable, and zsh does not split it: only
    `WARMX` was set (no `WXI`, `FREEX`, `INHTAU`, `SKIPX`).  The
    script, which is bash, sets them all.  Its record
    (`runs/s3/bench60.txt`, S3 BENCHMARK PASSED in both settings):
    plain, 3.846e11 cycles for the 4.041e11 of the unverified search
    (ratio 0.95); **tuned, 2.148e11 for 7.93e10 (ratio 2.71)**.  The
    same 78,165 leaves in all four runs, no failed cut.  So in the
    setting of the real runs the profile search is 2.7 times slower
    than the unverified one, not 1.2.  The sentence of that run by
    hand that `SKIPX=2` changes nothing on the benchmark is void too:
    that run did not set it.
  - What the oracle lacks against the tuned unverified search, as far
    as known: `SKIPX=2` (a dual that ended a child, tried at the
    parent for the later children; it needs one more call of the
    oracle between two children in the verified search), and the
    passes of the lookahead and of the counts by bytes.  Measured on
    one deep job, set correctly: the unverified search takes 5.79e9
    cycles plain, 1.66e9 with `WARMX` and `WXI`, 1.13e9 with all four.
  - The negative controls of S3 ended: 20 of 20 rejected
    (`runs/s3/controls.txt`).
- 2026-12-25 01:00: the session stopped here (usage limit).  State:
  - Negative controls of S4 and S5 (`runs/s4/controls.txt`): 43 of 44
    rejected.  The one that Verus accepted was not a fault (a thread
    whose join fails: its jobs are in no list, and the check that
    every job ran refuses the run); it is taken out of
    `runs/s4/controls.py`.  The record still has the 44: run the
    script again for a clean record (about 50 minutes on 3 threads).
  - Negative controls of S3 were running when the session stopped
    (11 of 20 rejected, none accepted so far): read
    `runs/s3/controls.txt`.
  - The oracle (not verified) got the settings of `../run_plane4.sh`:
    the warm LP (`WarmLp` in `oracle/src/packlp.rs`, a port of
    `../lp/packlp_warm.h`; `lp_warm` in `lpo.rs`), the free child, the
    rows of a child by slack (`--tuned` of `ipsearch`; the default of
    `raise_v` and `rank334`, `--plain` switches them off), and a
    separation pass and a lookahead over arrays.  On the 60 benchmark
    jobs with `--tuned`: the same 78,165 leaves, no failed cut, 933
    cold LPs for 2.47 million, 2.20e11 cycles for 1.80e11 of the
    unverified search with its tuned settings (ratio 1.22; measured
    before the last change of the lookahead, which changed two test
    jobs by 1%).  `runs/s3/bench60.sh` now runs both settings; its
    run was not finished when the session stopped: read
    `runs/s3/bench60.txt`, and run it again if it has no last line.
  - Not done: the gate script of S4 with the tuned default (the
    record `runs/s4/gate.txt` is from the plain setting), the point
    search (S6, point 1: the passes over 412,879 rows), the spill for
    uneven jobs (S6, point 3), `runs/s3/small.sh` again, the 14
    leaf-rich jobs, Linux, the speed table.
- 2026-12-25 00:50: **the gates of S4 and S5 pass**
  (`runs/s4/gate.sh`, record `runs/s4/gate.txt`; 4 threads).
  One ladder, seven steps: class 132 from 18 to 19 (1 leaf), class 221
  from 21 to 22 (6 leaves), class 640 from 22 to 23 (no leaf) and from
  23 to 24 (**247,623 leaves, all refuted**; 3,813 jobs, 32,612,422
  nodes, 97,695,527 cuts, none failed its check; 313 s), and three
  steps by the transposition (660, 686 and 684 from 673, 687 and 685).
  The ladder refuses, before any search: class 640 at L = 23 from the
  bound 22, the IP of class 132 for class 221, and a step by the
  transposition for class 640 (its transpose is in another class).
  **The one call** (`rank334`, a short route: two raises, a step by the
  transposition, the last step) returns true on a table with the bound
  27 planted for the points 707 and 708 (a statement about that
  changed table, a test), and false without one planted bound and
  with the point of rank two given for both points.
  `rank334_prove` now also returns the bounds of the ladder at its
  end, with a statement that holds for every run, also one that stops:
  under the premise on the table, every class has the returned bound
  (`lemma_ladder_table`).  A later run can take them as its table
  (`--set`); the two statements give the theorem together on paper.
  That is a restart between steps; the crate verifies with 1,216
  items, 0 errors.
  **Not passed: the point search of class 707 at L = 25.**  The
  verified raise checked its 412,879 rows and 95 group elements and
  searched for 15 minutes on 4 threads (about 44 CPU-minutes) without
  an end, where the unverified search needs 232 CPU-seconds.  The
  oracle has only the plain separation and cold LPs (S6, point 1).
  `runs/route/make_route.sh` (new) writes the IP files and the route
  file of the whole run with the programs of the unverified route.
  Running: the negative controls of S4 and S5 (44 faults) and of S3
  (20 faults).
- 2026-12-25 00:35: **stages S4 and S5: the one call verifies, and
  raises run through the verified ladder.**  The crate verifies with
  1,213 items, 0 errors (23 s on 3 threads, 28,279 lines, with
  `--no-cheating`).  `rank334_prove` (`main_theorem.rs`) has no
  precondition and the contract of "The goal": true only when the
  premise on the table (`tomar_premise`) gives `rank_ge_28()`.
  What is verified now, module by module:
  - `ksearch.rs`, `kgauge.rs`: **the premise of the rule for equal
    first factors is no longer required of the caller.**  The ladder
    has that premise only under the premise T, and executed code
    cannot assume it.  It is now a part of what the search looks for
    (`Kern::inp`), so every statement of a node holds without it, and
    `solve` says: answer 0 and the premise give "no completion".  No
    proof of the search changed.
  - `ip_dfs.rs`: a stop depth (the sink takes the nodes of one depth:
    the leaves, or the nodes of a split), a `key` of the sink that
    the search proves unchanged, and a `start` call of the oracle.
  - `ip_run.rs` (new): the replay of a job prefix (`run_job`), the
    jobs of a split (`split_jobs`), jobs cut again by a plan that is
    not trusted (`refine`).  Every stage says: every canonical
    solution extends a job.
  - `qmap.rs` (new): the map modulo E with its checks (`QMap::new`:
    E goes to zero, every functional that kills E is a combination
    of the functionals of the map, every value has a preimage), and
    **the way back from the quotient** (`lemma_unquotient`): a
    decomposition of T mod E is, with any first factors that have the
    right images, a decomposition modulo E.  With it the bound R of E
    gives the premise of the rule (`lemma_short_free`).
  - `kleaf.rs` (new): the sink of a raise.  A refuted leaf says
    `leaf_claim`: no completion, under the premise of the rule.  The
    leaves over the node limit are searched again (`refute_hard`).
  - `ip_par.rs` (new): the threads (vstd's spawn and join, a shared
    counter that the proof does not read; after the joins every job
    must be in the list of a thread).  One oracle a thread.
  - `ip_orbit.rs`, `ip_sem.rs` (taken over), `ip_entry.rs` (new
    contract): `ip_prove` proves `ip_proved`: every group element is a
    symmetry of T mod E that acts on the values as on the elements,
    and every canonical solution is refuted.  **No row has a witness
    under a group element**: the rows are semantic.
  - `raise.rs`: `lemma_sem_rows` (a count vector whose instance has a
    completion keeps every row whose space has its bound) and
    `theorem_raise`: `ip_proved`, the bound R of E and the bounds of
    the rows give the bound R + 1.  The <3,3,3> crate padded a
    shorter decomposition; here the bound R of E takes that place.
  - `ladder.rs` (taken over, with a table of checked symmetries for
    the rows: a point IP has 27,421 of them for 412,879 rows):
    `raise`, and `mono` for the steps by the transposition.
  - `flat.rs` (new): the identity matrix of size n is not a sum of
    fewer than n matrices of rank one, by removing a row, a column and
    a term at a time (no dimension theory), and from it: a
    decomposition whose first factors all have rank one has 36 terms.
  - `last.rs` (new): the last step, from the bound 27 of the two
    points; `main_theorem.rs` (new): the one call, which takes the
    steps from a script without a contract.
  The side that is not verified (`oracle/`): `sym334.rs` (the class
  of every subspace by a search over the orbits of the 710
  representatives, 8,282,945 subspaces in 9 s, checked against the
  number of subspaces of each dimension; the witnesses of the rows and
  of the group), `route.rs`, and the drivers `raise_v` (steps of the
  ladder) and `rank334` (the one call on a route file).
  **First verified raises** (4 threads, the LP oracle of S3):
  class 132 from 18 to 19, 1 leaf; class 221 from 21 to 22, 6 leaves;
  class 640 from 22 to 23, no leaf; **class 640 from 23 to 24:
  247,623 leaves, the count of the unverified raise, all refuted**
  (3,813 jobs, 32,353,572 nodes, 97,075,155 cuts of which none failed
  its check, 2,738,918 nodes of the completion search; 300 s on 4
  threads, 813 CPU-seconds).
  A point to know: gate 7 of `../gate/run_gates.sh` raises class 640
  at L = 23 from the bound 22 of the table (it rests on padding, and
  runs without the rule for equal first factors).  The verified raise
  needs the bound R of the class, so the verified gate is two raises
  (22 to 23, then 23 to 24).  The route itself raises every class from
  its proved bound, so nothing of it is lost.
  Also: the benchmark of S3 ran again with a faster lookahead (a
  running bound; a row that cannot lower it is passed after three
  popcounts or without one): the same 78,165 leaves, 4.169e11 cycles
  for the 4.085e11 of the unverified search in its plain setting
  (ratio 1.02; it was 1.17).
  Open at this time: the gate script and the negative controls of S4
  and S5 (written: `runs/s4/gate.sh`, `runs/s4/controls.py` with 44
  faults; not run yet), the point search of class 707 at L = 25 (it
  runs: the oracle has no fast separation for 412,879 rows yet, see
  S6), the negative controls of S3 (written, not run), the 14
  leaf-rich jobs of S3, and all of S6.
- 2026-12-24 23:10: stage S3, second milestone: **the benchmark of
  the profile search passes.**  The crate verifies with 990 items, 0
  errors (33 s).
  The unverified side is now a crate of its own, `oracle/` (safe Rust,
  `#![forbid(unsafe_code)]`): `ipfile.rs` (the IP files of `mkipS9`,
  the model of the search), `packlp.rs` (a port of the LP solver
  `lp/packlp_fast.h`), `lpo.rs` (the LP oracle: full rows, his
  lookahead, his LP with rows by separation, the rows of the parent's
  LP first, the dual of the parent and the last four duals that ended
  a node of the depth tried first, his fixing step and required
  label), `scan.rs` (a slow oracle for tests), and the driver
  `src/bin/ipsearch.rs`.
  New in the verified crate: the fixing step and the required label
  for labels with several copies (`lemma_cert_run`,
  `lemma_cert_lacks_run`: a solution with a copy has the copies before
  it, a solution without the first open copy has none), `add_row`
  (the evaluation of a dual over the set bits of its rows).
  **The 60 benchmark jobs of class 658 at L = 24** (IP of `mkipS9`
  with the checksum of the gate): 78,165 leaves, the same set of
  leaves as `lp/lineenum9vrf`, every job with its leaf count;
  6,761,826 nodes for his 5,969,559; 2,471,463 LP solves and 73.6
  million pivots for his 2,462,989 and 73.1 million; of 18,754,230
  cuts none failed its check.  The two small classes pass with both
  oracles (`runs/s3/small.sh`).
  Speed, first reading (one job, CPU cycles): 1.65e9 for his 1.36e9
  on a job near the root; on a deep job the verified part (search,
  evaluation of duals) is 5% of the samples, the LP solver 36%, the
  lookahead 30%.  The whole benchmark is measured by
  `runs/s3/bench60.sh`; the lookahead and the ratio test of the LP
  are being made faster.
  A mistake of mine on the way: the job prefixes of his frontier file
  are vectors of labels, not label numbers.  With label numbers my
  first run of a job ended at its root with no leaf, and the check
  accepted the cut, rightly: that other prefix has no solution.
- 2026-12-24 22:40: stage S3, first milestone: **the profile search
  verifies and runs** (966 items, 0 errors, 24 s).  Taken over from
  the <3,3,3> crate: the sets of elements with 9 words (`ip_bits.rs`,
  with a new `i_next`), `ip_seq.rs`, the model `ip_spec.rs`, the
  canonicity test `ip_canon.rs`.  New: `ip_cert.rs` (the bound of one
  row; weak duality for a dual with integer weights, with the two
  corollaries for an element that a solution has or lacks; the exact
  evaluation `dual_eval`) and `ip_dfs.rs` (the oracle trait
  `IpOracle` without a contract, the leaf sink `LeafSink` with one,
  the five kinds of cuts, and `IpDfs::dfs`: every solution that
  extends the prefix and is canonical is given to the sink).
  First runs (`examples/ipsearch_v.rs`, a driver that builds the model
  itself, with an oracle that scans every row at every node: rows that
  are full, a row that ends the node, the row that bounds the next
  element most; no LP yet): on the IPs of `mkipS9` for class 132 at
  L = 18 (15 labels, group of 4) and class 221 at L = 21 (group of 24)
  it gives 1 and 6 leaves, the same leaves as Tomar's `lineenum9m8`
  (568 and 2,321 nodes; no cut failed its check).  One job of class
  658 at L = 24 does not end in 28 s without the LP (his search: 20,497
  nodes): the gates of S3 need the LP oracle.
  Next: the oracle as a port of the state of `lp/lineenum9vrf.cc`
  (counts, lookahead, LP with separation and warm starts) to safe Rust.
- 2026-12-24 22:20: **stage S2 done** (but for part (d), one leaf on
  all threads, which moves to the optional stage S7).  The crate
  verifies: 797 items, 0 errors, 18 s on 3 threads.  The completion
  search has the three switches of ccore.rs: the rule for equal first
  factors (`gauge.rs`, `kgauge.rs`), Tomar's root rule and the symmetry
  of the pairs (`ksym.rs`, `kroot.rs`), and the early test of the term
  that ended the last node of a depth (`update_sel` of `ksearch.rs`).
  **Gates** (`bash runs/s2/run.sh`, `runs/s2/gate.txt`; the verified
  `examples/ksolve_v.rs` against `../csolve --pairsym --gauge`, one
  thread each): the same verdict and the same node count on every
  leaf without a completion:
  - the 64 costly leaves of class 619: 1,514,678 nodes;
  - the 2,000 leaves of class 619: 297,683 nodes, 615 refuted at the
    root;
  - the one leaf of class 628: 2,309,384 nodes;
  - a sample of 115,500 leaves of class 658 at L = 24 (every 15th leaf
    that the unverified plane search wrote; `runs/s2/sample658.sh`,
    `runs/s2/gate_c658.txt`): 362,391 nodes with both rules, and
    11,597,628 nodes with the rule for equal first factors alone;
  - the 200 leaves of class 605 with a completion: none refuted; with
    a limit of 300,000 nodes a leaf the verified search finds a
    completion for 159, and the driver multiplies each out; csolve
    with 10 s a leaf finds 180; no verdict differs.  The node counts
    of these leaves are not compared: a search stops at the first
    completion, and the verified search takes the children of a node
    in the order of the Gray walk, not sorted as ccore.rs.
  **Speed** (`runs/s2/speed.sh`, `runs/s2/speed.txt`; three pairs, one
  thread, the CPU cycles of each process, load average 250): the
  verified search takes 1.026 to 1.027 times the cycles of csolve on
  the costly leaves and 1.013 to 1.016 times on the 2,000 leaves
  (0.993 and 0.929 times the instructions).
  **Negative controls** (`runs/s2/controls.sh`, on one snapshot): 24
  planted faults, each rejected by Verus (`runs/s2/controls.txt`).
  The tables of GL4 at run time (`examples/sym_tab.rs`): 20,160
  elements, 15 second factors that no element lowers, 322,560 pairs
  (element, fixed second factor); 0.05 s to build, 0.01 s for the
  check of a class.
  Three notes.  (1) The gate first reported a failure on the leaves
  with a completion because it compared their node counts; the
  criterion was wrong, not the search.  (2) One assertion of `children`
  failed after a change elsewhere (a new field of the state); a lemma
  of its own (`Gl4::lemma_stab_range`) made it stable.  (3) Greg asked
  whether the LP code can be verified so that the oracle is trusted:
  not needed (verified code checks every LP answer in integers) and
  not practical for a solver in floating point; see "What is trusted".
  **Stage S3 started** with a change of its design (decision 6 below).
- 2026-12-24 21:20: stage S2, first milestone: **the completion search
  with Tomar's rules verifies** (641 items, 0 errors, 15 s).  New
  modules: `kstate` (the state, load with the hyperplane test, apply,
  unapply; from kern.rs and kload.rs of the <3,3,3> crate), `kinf` (the
  information of the changed functionals and the stack that restores
  it), `kcand` (the rules of a term from filters.rs, its two linear
  systems, the walk over the second factors), `kcount` (count, list),
  `ksearch` (choose, the children, the search, `Kern::solve`).  The
  theorem: `solve` answers 0 only when the instance has no completion;
  the state is at rest again after every leaf.  Not in it yet: the root
  rule, the symmetry of the pairs, the rule for equal first factors
  (so its tree is larger than csolve's and no node count is compared
  yet), the early test of the term that ended the last node, the
  buffers that avoid an allocation a node.
  First runs (`examples/ksolve_v.rs`): on the first 92 leaves of
  `gate/inst126_c619.a` with a limit of 20,000 nodes the verified
  search refutes 44 and stops at the limit on 48; `csolve --pairsym
  --gauge` refutes all 92 (102,012 nodes).  On 12 leaves of
  `gate/sat_c605.a` it finds a completion for 11 (25 nodes each, each
  multiplied out by the driver) and stops at 100,000 nodes on one; none
  is refuted.  Eight negative controls on these modules are rejected
  (`runs/s2/controls.txt`).
  Next: the normal form with its premise (gauge.rs), the tables of GL4
  with the root rule and the symmetry of the pairs (ksym.rs), then the
  node counts against csolve.
- 2026-12-24 20:50: stage S2 started.  `src/lsys.rs` verifies (482
  items in the crate): `Sys` of ccore.rs (add, rank, holds0), the back
  substitution, the null basis with the proof that its combinations
  are all solutions of the equations with right sides 0, `dot12` (the
  parity of a popcount is the dot product), and the Gray code (the
  step, and that the walk meets every nonzero selection).  Next in
  S2: the tables of a class (T(X), its information, the lists of
  functionals of a first factor, the table of GL4 with the check of
  each element as a symmetry), then the state with apply and unapply,
  the candidates (count and list), the search.
- 2026-12-24 20:45: Greg asked whether verified Rust can be as fast as
  the hand-written NEON of the unverified search.  Measured on the
  row-count loop of the plane search (`runs/vec`): rows as the bytes of
  u64 words, in blocks of 8 words with no branch inside the block, take
  0.89 to 1.0 times the cycles of the hand-written NEON, and the
  compiler makes NEON code of them; one byte a row in arrays of 16
  takes 3 times the cycles.  So the hot loops of stage S3 are written
  in the first form, and each is gated on a cycle count against the
  C++.  His other question, the time of the proof run: about the time
  of the unverified search, at most twice as the target; not measured
  before S2 and S3.
- 2026-12-24 20:22: **stage S1 done.**  The crate verifies: 422 items,
  0 errors, 11 s on 3 threads beside the unverified search (`sh
  build.sh`).  Taken over with the new dimensions (the helper of the
  port kept each number of a first factor and changed each number of a
  second or third factor or of the target; every changed line was read):
  linalg, resid, dim, tight, dimgen, tensor, kterm, sym (the action on
  the second and third factors), quo (the map modulo a subspace and the
  quotient of <3,3,4>; from ip_leaf.rs), ip_sym (`sym_wit`, `check_sym`,
  the swap), quot (decompositions modulo a subspace, the cap lemma,
  padding, transport), and for stage S2 info, rank2, rules, filters (the
  rules of a tight functional and of a functional with slack 1, stated
  on the kernels and no longer on sets of 512 vectors).  New: top.rs,
  the statement (`is_mm334`, `rank_ge_28`).  Not taken over: the old
  kernel (bits, target, kern, cands, ksearch, kload, order, symtab).
  Gate (`runs/s1/run.sh`, `gate.txt`): `check_sym` accepts 40 maps
  a -> P a Q, 20 maps b -> b R, the transposition with the swap, alone
  and after 20 pairs (P, Q), and rejects the transposition without the
  swap, Q in place of its inverse, a singular P; the quotient map and
  the quotient target of the classes 619, 605, 707, 708, 374 and 132
  equal those of `leafq.py` on all 511 matrices.  Seven negative
  controls rejected (`runs/s1/controls.sh`, `controls.txt`).  What Verus
  found in the port: loop bounds written `9usize` and `81usize`, which
  the first rules did not reach.  Next: stage S2, the completion search,
  in the order lsys (linear systems, the Gray code), the tables of a
  class, the state, the candidates, the search with its two normal
  forms.
- 2026-12-24 20:05: the plan.  Stage S1 started: the crate, the base
  modules.
