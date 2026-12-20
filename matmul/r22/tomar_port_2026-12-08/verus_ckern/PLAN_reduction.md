# Proving premise 1, the reduction: the plan (started 2026-12-15)

Greg: "Can you work on 'Not proved: premise 1 (the reduction)' from our
agenda?"  Premise 1 is `reduction(parts)` of top.rs: every decomposition
of <3,3,3> into at most 22 terms with no zero factor gives a completion
of an instance of one of the five parts of the route.  It holds the
mathematics of Tomar's paper (arXiv:2610.11823, Sections 2 and 6) and
the completeness of the enumerations of admis and the two ipenum
programs.  The verified ipenum already proves the completeness of its
enumerations (`ip_proved`: no solution of the IP has a completion).  So
premise 1 is now: the mathematics, the facts about the input files that
the mathematics needs, and the completeness of admis.

## The mathematics, in the kernel's words

The kernel's target is a 9x9x9 tensor given by its 81 rows.  A
functional X on the first factors (a 9-bit vector) gives the slice T(X)
(`tx`), a 9x9 matrix.  A subspace S of the first factors is given by
its nonzero elements, as a list.  The functionals that kill S are those
with dot(s, X) = 0 for every s in S (`kills_all`).

1. **A decomposition modulo S** (`decomp_mod`): (a, b, c) with r terms is
   a decomposition of T modulo S when T(X) = sum of b_t c_t^T over the
   terms with dot(a_t, X) = 1, for every functional X that kills S.
   With S empty this is a decomposition of T (`is_decomp32`,
   `lemma_decomp_on_full` and `lemma_contract32`).  Tomar writes it
   as a decomposition of the quotient tensor T_S.
2. **The bound of a subspace** (`lb_ok(ts, S, l)`): every decomposition
   of T modulo S whose first factors are nonzero and not in S, with
   nonzero second and third factors, has at least l terms.  Tomar
   writes R(S) >= l.
3. **Lemma cap** (his Lemma 2.1): a decomposition modulo S with r terms
   gives, by dropping the terms whose first factor is in a subspace
   U >= S, a decomposition modulo U whose first factors avoid U.  So
   when `lb_ok(ts, U, l)`, at most r - l first factors lie in U.
4. **Padding**: a decomposition modulo S with 1 <= r < n terms and
   nonzero factors gives one with n terms: a term a (x) b (x) c becomes
   a (x) b (x) c' + a (x) b (x) (c + c') with c' not 0 or c.  So a bound
   `lb_ok(ts, S, l)` follows from "no decomposition modulo S with
   exactly l - 1 terms" and "T modulo S is not zero" (some slice T(X)
   with X killing S is nonzero; checked at run time).
5. **Transport** (his symmetries, Section 2.2): a symmetry of T (the
   witness `sym_wit` of ip_sym.rs: P on the first factors by its
   functionals, Q and R by the images of the unit vectors, and the
   swap) sends a decomposition modulo S to a decomposition modulo P(S),
   and keeps the first factors nonzero and outside the subspace when P
   is a bijection.  So `lb_ok(ts, P(S), l)` follows from
   `lb_ok(ts, S, l)`: a bound proved for one subspace of a class holds
   for every subspace of the class.
6. **The class raise** (his Section 3.1): for a subspace E and R = l - 1,
   the IP of E has the nonzero cosets of E as labels and, for subspaces
   U > E, rows with capacity R - lb(U).  A decomposition of T modulo E
   with R terms, first factors nonzero cosets, has a label for each
   first factor; its counts form a solution of the IP (lemma cap on
   each row); the instance of that solution has a completion (the
   quotient of the decomposition, `lemma_quotient` turned around).
   `ip_proved` says no solution has one.  So `lb_ok(ts, E, l)`.
7. **Distinctness** (his Corollary 3.2): when every point (one nonzero
   matrix a, the subspace {0, a}) has the bound 21, the first factors
   of a decomposition with 22 terms are distinct: two equal first
   factors a drop out, leaving 20 terms modulo {0, a}.  The bound comes
   from the raise of the point class (rank one) and from RR's table
   (ranks two and three).
8. **Admissible sets** (his Definition 6.1 without the line condition
   (d), which the route does not use): a set F of 22 distinct nonzero
   matrices with |F n S| <= cap(S) for every row (S, cap) of the kept
   table.  His condition (b) on the linear forms is the 511 hyperplane
   rows of that table.  His type condition (c) of case II is in the
   route's search too (the premise "types" below).  By lemma cap and
   the bounds of the rows, the first factors of a decomposition with 22
   terms form an admissible set.
9. **The orbit argument** (his Lemma 6.2 and the proof of Theorem 1.1):
   admis lists only canonical sets.  Every admissible F has a group
   element g with gF listed, and g sends the decomposition with first
   factors F to one with first factors gF (transport with S empty).  So
   the instance (T, gF) has a completion.

## Premise 1 from smaller premises

The refined theorem states `reduction(parts)` (or `rank_ge_23` with
premise 2) from:

| Premise | What it says | Who discharges it |
|---|---|---|
| RR | for each of RR's 496 class representatives K_c: `lb_ok(ts, K_c, rrLB(c))` | Rudich and Rousseau's Lean proof (external); stated on their table's data |
| raises | for each raised class c: `lb_ok(ts, K_c, lb(c))` | proved here: the raise theorem (6) on `ip_proved` of the class's IP, in decreasing order of dimension (the ladder) |
| rows | for every row (S, cap) of the kept table and of every IP: `lb_ok(ts, S, R - cap)` | proved here from RR and the raises by transport (5), with a witness per row: the class and a group element; the five "closure" classes (caps lowered for distinct factors) by a finite check inside S; hyperplanes by the kernel's rank of T(X) |
| points | for every nonzero a: `lb_ok(ts, [a], 21)` | the point class (our part 2) and RR's two point classes, by transport |
| group | the 56,448 elements of G as symmetry witnesses | checked at run time (`check_sym`), as the IP groups are now |
| types | no decomposition into 22 terms has a type that Tomar's Corollary 4.6 excludes (`types_ok`) | Tomar's Lean proof (external); needed because the route's search of case II ran with the type condition (`admis --typecut`); found on 2026-12-15, after the first version of this plan |
| admis | every admissible set has a group element whose image is in admis's list | not needed since 2026-12-18: the verified search of stage R5 replaces it (a run for each box; stage R6 joins them in one run) |
| refuted | no listed set has a completion (premise 2 for parts 0 and 1) | holds since 2026-12-18: the verified kernel refuted every leaf inside the verified search of stage R5 |

The raises and the rows are the two halves of Tomar's capacity table
(`HC.CapLeaf2.hCap`, `RT.K3eD`).  His row table does the same: each
row carries a class and a group element, and his Lean checks that the
element maps the row into the class's subspace (lean/RT/Defs.lean).

## Stages

| Stage | Content | State |
|---|---|---|
| R1 | The mathematics in Verus (quot.rs): `kills_all`, `decomp_mod`, `lb_ok`; lemma cap (3); padding (4); the nonzero target; transport (5) in three steps as `lemma_sym_completion` (P by `qtarget`, the swap, Q and R by `inv2_ok`), each for decompositions modulo S; `decomp_mod` with S empty against `is_decomp32`; the quotient target against `decomp_mod` (6, the easy half). No new programs. | done 2026-12-15 21:28 (src/quot.rs, 49 items; 972 verified, 0 errors) |
| R2 | The raise theorem (6): the structure of an IP file checked at run time (every nonzero coset of E has a label; every row is a list of first-factor vectors closed under E, holding the vectors of its labels), `theorem_raise`: `ip_proved` and the bounds of the rows give `lb_ok(ts, E, R + 1)`. Test: class 406, the mm223 runs (R(<2,2,3>) = 11), the 66 small classes. | done 2026-12-15 21:50 (src/raise.rs, 42 items; 1,014 verified, 0 errors; `raise_prove` = the entry point plus the checks; runs/raise: classes 150 and 406 RAISED to Tomar's 17 and 19 under the bounds of their rows, <2,2,3> at R 10 RAISED to 11 with no premise, R 11 not; 6 negative controls rejected) |
| R3 | The ladder: RR's table as data (496 representatives and bounds, from their Lean table) with the premise RR; a program (not verified) that finds, for every row of the 88 IPs and of the kept table, its class and a group element onto the representative; the verified check of each witness; the order of the raises by dimension; the classes raised by monotonicity. Gate: the capacities against the class table. | done 2026-12-15 (src/ladder.rs, 35 items; ../classes/rowcls.rs, class_table.tsv; examples/ladder_v.rs): every row of the kept table and of the 88 IPs has a class and a group element, and its capacity agrees with the class table, but for the 40,992 rows of the five closure classes; `Ladder::raise` and `mono`; the ladder from RR's bounds on the small classes: 66 classes RAISED by their IPs and 22 by monotonicity, 0 steps failed, all 88 at the bound of Tomar's table, with the counts of the earlier record in all 66 runs (56.5 minutes on 12 threads, 3.32 CPU-hours); 9 negative controls rejected. The 21 large classes, the point and class 479 wait for the run of R6. |
| R4 | The main theorem (7, 8, 9): capacities for distinct first factors (`cap_ok`); distinctness from the points; the closure classes (a pigeonhole argument); `admissible`; the group table; `theorem_reduction`: the rank bound from the points, the kept rows, the group, and the two premises on the search (`admis_complete`, `listed_refuted`). | done 2026-12-15 (src/reduce.rs, 19 items; src/reduce_run.rs, 13 items; 1,081 verified): with the table's bounds as the premise, verified code checks the 56,448 symmetries, the five closure classes, the 511 points and the 3,781,613 kept rows in 7 s, and `reduction_check` returns true, under the premises on the bounds, on the types and on the search; 12 negative controls rejected. |
| R5 | The verified search for the admissible sets, with the kernel at the leaves. As built: the search at rank 22 is an IP of the zero subspace for the verified IP search of PLAN_ipenum.md, in a build for 512 elements, one IP for each box of rank counts. Replaces the premise admis, and its runs give premise 2 for parts 0 and 1. | DONE 2026-12-18 (at the end of this cell); started 2026-12-16 ("Stage R5 as built", below): the build for 512 elements, the orbit theorem with semantic rows (src/ip_sem.rs), the theorem of a box and the main theorem (src/main_search.rs), the driver examples/main_v.rs; 1,128 verified in each build; 18 negative controls rejected; PROVED with the counts of admis: the box of case I, and the box of cases I and I' together (runs/main). The first of the 28 types of case II, (18, 0, 4), is PROVED too: 27,879,311 leaves, the sets of admis, at 1.8 times its CPU time. The other 27 types run since 2026-12-16 16:47 (runs/main/start.sh: two boxes at a time, 7 threads each; about 520 CPU-hours at that ratio; pause.sh and continue.sh pause the run with no loss). Since the evening of 2026-12-16 a box runs job by job with a checkpoint (src/box_run.rs; 1,154 verified in each build; 32 negative controls): a box that was stopped starts again from its checkpoint, and its record then says PROVED WITH A CHECKPOINT. The first boxes ran as one call each. DONE 2026-12-18 14:28: all 28 boxes of case II PROVED, each in one process (none with a checkpoint); their leaves add up to 2,896,155,411, the sets of admis, and the verified kernel refuted every leaf; 573.8 CPU-hours, 520 of them in the first eight boxes, which ran with the code of stage R5 (runs/main/summary.txt, times.txt). |
| R6 | The theorem in one run: the ladder on the 88 IPs, the kept table, the verified admis; about 450 CPU-hours. | planned 2026-12-18 ("Stage R6: the plan", below); Greg (20:22): "yes, build the verified call as planned"; BUILT the same evening: src/main_theorem.rs (`rank_prove`, no precondition; 1,182 verified, 0 errors, in each build), the driver examples/rank_v.rs with the record of the finished steps, and the scripts of runs/r6; 12 negative controls rejected; a short run (5 steps, 4 boxes, from the bounds of Tomar's table) gives the counts of the records and fails at the cover check; a run with the 29 boxes claimed from the records of stage R5 returns PROVED WITH A CHECKPOINT; a stop by SIGKILL and the restart from the record pass; THE LONG RUN started 2026-12-18 20:53 (runs/r6/start.sh 14); committed and pushed on Greg's word of 20:58; 2026-12-19: the long jobs of eight classes ran unsplit in the long run (the driver took them by their index in the route's job logs, and the job list of the verified search is shorter), about 7 hours lost, the end now 2026-12-20 between about 13:00 and 19:00; Greg (07:44): "yes, fix the driver for later runs": the driver finds the 229 long jobs by their elements (runs/r6/make_heavy.sh, heavy_jobs.txt), tested (runs/r6/heavy_test.txt); the verified code did not change; the long run keeps its driver; committed and pushed on Greg's word of 10:17; DONE 2026-12-20 11:06: the long run returned PROVED with no claims (137,528 s, 444.2 CPU-hours, 17.5 GB; every count of the 88 raises and the 29 boxes equal to its record, runs/r6/compare_records.txt; the long jobs cost about 4.3 hours); its records committed and pushed on Greg's word of 12:13 |

## Stage R5 as built (2026-12-16)

Way (b) of the notes below, with three changes to the verified code.

1. **Two builds.**  The sets of the IP search have `IW` words (ip_bits.rs):
   4 for the 88 class IPs, and 8 with the cargo feature `wide`, for the
   511 labels of the zero subspace.  Verus verifies each build.
2. **Semantic rows** (ip_sem.rs).  The orbit theorem of ip_orbit.rs wants
   a witness row for every row under every group element.  Here only
   514 rows have witnesses: the row of each label and the three rows of
   the ranks.  The rows of the kept table are semantic: a set whose
   instance has a completion is the set of first factors of a
   decomposition, so it respects their capacities (`kept_ok` of
   reduce.rs).  `theorem_ip_sel` is the descent of `theorem_ip` with
   that premise (`sem_ok`).
3. **Boxes** (main_search.rs).  A box (r1, r2, r3) is an IP with three
   more rows: at most r1, r2 and r3 matrices of rank one, two and three.
   `box_prove` builds the IP in verified code, checks that the map
   modulo the zero subspace is the identity, checks the 56,447 group
   elements of the model, and runs the search.  Its result is `box_ok`:
   no decomposition into 22 terms with distinct first factors has its
   ranks in the box.  `theorem_main` joins boxes that hold every open
   type (`boxes_cover`, checked by `cover_check`).

The cases of the route are boxes.  Case I is (12, 22, 22).  Cases I and
I' together are (13, 22, 22).  In case II the type condition leaves 28
types.  None has 19 or more matrices of rank one.  A box whose numbers
add up to 22 holds one type, so the 28 types are 28 boxes that share no
set, and each box has a run and a record of its own.  With (13, 22, 22)
they hold every open type.  (The three boxes (16, 22, 22), (17, 2, 5) and (18, 0, 4) also
do, but they share sets: (17, 2, 5) holds types with 15 and 16
matrices of rank one too.)

The run of the 28 types (runs/main): `start.sh` starts copies of
`queue_case2.sh`, which share the list of boxes through lock folders.
`pause.sh` and `continue.sh` stop and continue the drivers with the
signals STOP and CONT: no work is lost.  `stop.sh` ends the run; a new
`start.sh` leaves out the boxes with a record that says PROVED, and the
boxes that ran start from their beginning.  `ctl_test.sh` tests this on
short boxes.

A box job by job (box_run.rs, the evening of 2026-12-16).  `box_prove`
is one call, so a stop lost the work of a box.  Now `box_setup` is the
setup that `box_prove` and box_run.rs share: with what it returns,
`box_ok` holds as soon as every feasible canonical sequence of the
model is refuted.  `BoxShared::new` adds the jobs, each with a flag (an
atomic of vstd; a flag that is set says that its job is refuted).
`BoxWorker::run` runs one job and sets its flag.  `BoxShared::finish`
reads the flags and gives `box_ok`.  The driver writes the refuted jobs
to a checkpoint.  A later process marks the jobs of the checkpoint, and
`finish` then proves the box under the claim that the marked jobs are
refuted.  That claim is the record of the earlier process.  It needs
the same model and jobs in both processes (same program, same inputs;
the driver compares a check value), which Verus does not state.  A box
proved in one process has no such premise.

## Notes for stage R5 (2026-12-15)

`admis_complete` asks that the search misses no admissible sequence up
to the group.  Two ways to prove it, and `listed_refuted` with it:
- (a) a verified copy of admis: a new search over the 511 matrices with
  sets of 512 elements, as the verified ipenum of PLAN_ipenum.md;
- (b) the search at rank 22 as the IP of the zero subspace: the raise of
  class 495 from 22 to 23 through the verified IP search, widened from
  256 to 512 elements.  Then the main theorem is one more step of the
  ladder.
In both, the orbit argument must not check that each of the 56,448
group elements keeps each of the 3,781,613 rows (2e11 row tests).  The
argument can be semantic: apply a group element only to a sequence that
comes from a decomposition.  Its image comes from a decomposition too
(transport), so it is admissible by lemma cap.  No test of the rows
against the group is then needed.

**An experiment for (b)** (2026-12-15, scratch, not verified).  The
search at rank 22 of case I as an IP: R 22, the 511 nonzero matrices as
labels, the 3,781,613 kept rows, a row of capacity 1 for each label, a
row "at most 12 matrices of rank one", the 56,448 group elements, the
order of admis (rank 3, 2, 1).  ipenum, in its build for 512 elements,
gives 6,975,195 nodes and 20,880 solutions: the nodes and sets of admis
for case I.  It takes 303 CPU-seconds; admis takes 102 to 147.  So the
main search is an IP of the zero subspace, node for node, and the IP
search costs about 2 to 3 times admis there.  The verified IP modules
use sets of 256 elements through one type (`M256` of ip_bits.rs, 66
uses) and the bound `nx <= 256`.  (Since 2026-12-16 the type is `MSet`
with `IW` words; see "Stage R5 as built".)

## Stage R6: the plan (2026-12-18)

Greg (19:42): "yes, start stage R6 with a plan".

**The goal.**  One verified call proves the rank bound.  Its contract:
when the call returns true, the premise RR holds for the class table
that the driver read, and Tomar's Corollary 4.6 holds (`types_ok`),
then <3,3,3> has no decomposition with 22 terms or fewer
(`rank_ge_23`).

Today the same facts come from separate runs, joined by their records:
- the ladder from RR's bounds on the 66 small classes (`ladder_v
  raise`, stage R3);
- the theorems of the IPs of the 21 large classes and the point
  (`ipenum_v`, the entry point); the ladder has not raised these
  classes from RR's bounds;
- the reduction check (stage R4), with the bounds of Tomar's table as
  its premise;
- 29 runs of `main_v box` (stage R5).

The drivers call the verified steps one by one, and nothing checks that
they give the steps the same data.

**The function** (`rank_prove`, a new file `src/main_theorem.rs`).  It
has no precondition, as `ip_prove` has none.  Its inputs are what the
driver reads: the class table (the representatives and RR's bounds);
the steps of the ladder, each a raise with its IP and options, or a
step of monotonicity with its symmetry; the symmetries of the group;
the witnesses of the closure classes, the points and the kept rows; the
kept table; and the boxes with their options.  The call has six
phases, in this order.
1. `Ladder::new` with RR's bounds.
2. The steps of the ladder, in decreasing order of dimension:
   `Ladder::raise` for the 66 small classes, the 21 large classes and
   the point class 492, and `Ladder::mono` for 22 classes and class
   479.  Each raise checks the bounds of its rows against the ladder of
   that time (`rows_bounded`), so a wrong order makes the call fail.
3. `SymTab::new` (56,448 symmetries), `closure_class` (5 classes),
   `points_check` (511 points) and `kept_check` (3,781,613 rows).
4. The 29 boxes, (13,22,22) and the 28 types of case II, on the kept
   table of phase 3, each by `box_prove`.
5. `cover_check` of the 29 boxes, with the type condition.
6. The proof: `theorem_main` with the facts of phases 2 to 5.

The verified parts exist.  The new verified code is the function, its
loops over the steps and the boxes, and the proof that joins their
contracts: about 300 to 500 lines.  A new driver, `examples/rank_v.rs`,
reads the files as `ladder_v` and `main_v` do.

**Decision 1: one build.**  The class IPs run in the build with sets of
256 elements, and the boxes in the build with 512 (the feature
`wide`).  One call needs one build.
- (a) The build with 512 elements for all.  The class IPs have at most
  255 labels, so they fit.  The measurement below gives the cost.
- (b) Two copies of the IP search in one program (two crates, or the
  width as a parameter).  This needs much more code, and Verus
  verifies both copies.

The measurement (2026-12-18, class 464 on 10 threads, one run of each
build after the other, the machine otherwise idle; the record is in
`runs/r6/measure_c464.txt` when it is committed).  "Step 3" is step 3
of the speed work (commit a2e81c9):

| Build | Nodes of the search | CPU seconds |
|---|---|---|
| the record's build (87cf44a) | 778,466,508 | 6,248 |
| the code of step 3, sets of 256 elements | 460,796,439 | 5,961 |
| the code of step 3, sets of 512 elements | 460,796,439 | 5,980 |

All three proved the class with the same 54,055,064 leaves, the same
check value and the same 1,963,291,938 nodes of the kernel.  The sets
of 512 elements cost 0.3% more, and the code of step 3 saves 5%: the
kernel takes most of the time of this class.

Recommendation: (a).

**Decision 2: stops.**  The call runs for about 30 to 35 hours.
`pause.sh` and `continue.sh` lose nothing.  For a full stop:
- (a) No checkpoint: a stop loses the run.
- (b) A record of the finished steps (a raise, a step of monotonicity,
  a box): a new process takes them from the record and goes on.  The
  result then also rests on the record, as a box PROVED WITH A
  CHECKPOINT does.  A run without a stop gives the theorem without
  this premise.  A stop loses the step in progress: at most about 3.6
  hours in classes 487 and 490 (on 14 threads), and 6 to 7 hours in
  the largest box, (16, 5, 1).
- (c) As (b), with the checkpoints of box_run.rs inside a box.  The
  call must then run the jobs of a box on its own threads, as
  ip_threads.rs does for an IP: more verified code.  A stop then loses
  at most about 3.6 hours.

Recommendation: (b) first, and (c) if a box proves too long.

**Decision 3: threads.**  The call runs one step at a time on all
threads.  The setup of a box and the search above its jobs run on one
thread, for a few minutes a box.  Two boxes at a time could save part
of this time, with more code.  Recommendation: one step at a time
first.

**Cost**, with the code of step 3 (commit a2e81c9):
- The ladder: about 150 CPU-hours.  The 66 small classes took 3.3
  CPU-hours (stage R3).  The 21 large classes took 153 CPU-hours with
  the record's build, 100 of them in classes 487 and 490; the code of
  step 3 saves about 5% on class 464.  The point takes about 2.7
  CPU-hours with the code of step 3.
- The checks of phase 3: about 7 seconds.
- The boxes: about 270 to 310 CPU-hours.  The long run of stage R5
  took 573.8 CPU-hours, 520 of them with the code of stage R5.  The
  code of step 3 is 2.0 to 2.4 times as fast as that code, on the type
  (18, 0, 4) and on the sample of (16, 6, 0).  This is a projection:
  the types differ.
- In all, about 420 to 460 CPU-hours: about 30 to 35 hours on 14
  threads.

**Gates.**
- Each raise and each box gives the counts of its record: the leaves,
  the check value and the counts of the kernel.  The nodes of the
  search are those of the code of step 3, which are fewer than in the
  records of the IPs.
- Negative controls: Verus must reject planted changes.  Examples: a
  box left out of the cover; the boxes proved on another kept table
  than the one that `kept_check` checked; a raise whose result is not
  used; a step of monotonicity without its check; the theorem without
  the premise on the types.
- Before the long run, a short run of the call with the small classes
  and a few small boxes.  It must return false at the cover check, and
  give the counts of the records on the way.

**The work, in order.**
1. The measurement of the build with 512 elements (class 464): done,
   above.
2. `rank_prove` and the driver.  Verus with 0 errors in the wide build,
   and the controls.  About one day.
3. The short run.  Then the long run on 14 threads at nice 10, with
   scripts as in `runs/main` (start, pause, continue, status).
4. The record, a README section, and the status of stage R6 here.

**What stays a premise after R6:** RR's table (their Lean proof, on the
data that the driver reads), Tomar's Corollary 4.6 on the types, and
Verus, Z3, the Rust compiler and the machine.  A later stage could drop
the premise on the types with boxes for the excluded types.  Their cost
is not measured.

## Sizes

- The kept table: 3,781,613 rows: 8,232 of dimension 2, 296,828 of 3,
  1,053,297 of 4, 1,894,340 of 5, 490,556 of 6, 37,849 of 7 and the 511
  hyperplanes (caps 19, 16, 13 by the rank of the functional).  No
  points: distinctness is a condition of the search, not a row.
- The 88 IPs: the point (416,943 rows over 255 labels), 21 large
  classes (inputs/e1g/ip/hcap/run/c*/ipns), 66 small classes (40,164
  rows in all; a row lists its dimension, its capacity and its labels).
- The witnesses: one class and one group element (P, Q, swap) for each
  of about 4.7 million rows.
- Verus: 1,179 items and 27,754 lines of code and proofs at commit
  a2e81c9, in each build (923 items and 20,777 lines at commit
  87cf44a, when this plan started).  Verus takes about 12 s (58 to 60
  CPU-seconds) for each build of a2e81c9 (measured by the paper fork on
  2026-12-18, two rounds of each build, the machine nearly idle).  Stage
  R6 adds 3 items and 323 lines (src/main_theorem.rs and its line in
  lib.rs): 1,182 items and 28,077 lines.

## What stays a premise when all stages are done

- The types: Tomar's Corollary 4.6, from his Lean proof, as long as the
  search of case II has the type condition.  A search without it would
  drop this premise; its cost is not known (the route's run cut 295,465
  subtrees by the type).
- RR's table, from their Lean proof, stated on their data.  Two notes
  on this premise as the ladder has it now (`Ladder::rr_ok`):
  - It is stated in the kernel's form: every decomposition modulo the
    representative S, with first factors outside S, has at least l
    terms.  RR's Lean statement says: every decomposition of <3,3,3> has
    at least l terms with a first factor outside S.  The two are
    equivalent: a decomposition modulo S becomes one of <3,3,3> by
    terms with first factors in S, one for each basis vector of S and
    each nonzero row of the rest.  That step is on paper.  It can be
    proved in Verus, with a basis of S and dual functionals as a
    witness for each class.
  - The representatives and RR's bounds come from Tomar's Lean files
    (`../classes/decode_class_table.py`), where his kernel proofs tie
    them to RR's table.  A check against RR's own table needs their
    files.
- The drivers read the files; the proofs start from the data as read.
- Verus, Z3, the Rust compiler and the machine.
