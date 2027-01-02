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

- **THE PAPER: k IS ONLY THE INDEX, AND TWO SENTENCES LEFT FROM BEFORE
  THE ONE VERIFIED CALL CORRECTED (2027-01-01, 19:15 to 19:22; the
  session forked from the matmul_f2 session)**: doc/verus_rank23.tex.
  (1) Greg, to my question whether to give the two other uses of k their
  own letters: "yes, give k its own letters and rebuild the PDF". The
  number of first factors of rank one is N (the three cases in Section
  2.2: N <= 12, N = 13, N >= 14; Tomar's paper writes k), and the
  capacity of a subspace is q (Section 9.4; the code of cap_ok writes k,
  and the text says so). N and q have no other use in the paper; r1 was
  not free (the first number of a box), and h is the unit of hours. (2)
  Section 9.3 said that the ladder had not run on the 21 large classes
  and the point, and Section 9.4 that the capacity of closure class 452
  waits for the ladder of class 485. Both sentences were older than the
  one verified call of 2026-12-18 to 20 and contradicted Section 7.5; I
  had missed them in the revision of 8c5eb48. They now say that this
  call runs all 111 steps in verified code, each class with the bound of
  Tomar's table, and the ladder before the closure classes. Checked in
  runs/r6/run_1218_205354.out: 111 steps (88 raises by an IP, 23 by
  monotonicity), every final bound equal to the table, classes 420, 485
  and 479 among them, the point last. Build: 46 pages, xdvipdfmx, no
  overfull line, no undefined reference; the STE check flags nothing
  new. Greg (19:20): "yes, commit and push".

- **THE PAPER AND THE README: SUN'S BOUND 28 FOR <3,3,4>, AND SPACE,
  SUBSPACE AND MODULO E DEFINED (2027-01-01, 17:40 to 19:20; the session
  forked from the matmul_f2 session)**: doc/verus_rank23.tex and
  README.md. (1) Greg, reading Section 2.2, asked what a subspace E, a
  quotient and modulo mean beside the integer ones (2026-12-30), and
  what spaces and subspaces are. Section 2.2 has a new paragraph that
  defines space (a set of vectors of bits that contains 0 and is closed
  under addition), subspace, dimension, point, line and plane; the
  paragraph on quotients explains modulo E beside modulo 5, and its
  example says that x00 replaces x11 for E = {0, x00 + x11}, so that the
  quotient is the product XY for only the X with x00 = x11. A label is
  now defined from a coset. Five rows more in the table of names. (2)
  Greg (17:40): "we already use b in "the second factor b", we should
  use a different symbol here": the bound of a quotient is l, as in
  Section 9. Left as it is: k, the number of first factors of rank one,
  is also an index in y_jk. (3) Greg (17:40): "I think the 3,3,4 line in
  the table needs an update as the lower bound is proven 28 now", with
  the address of W. Sun's paper (github.com/Lotus-in-Igne/rank334-f2, 3
  December 2026): Table 3, Section 8 and the README give 28 for <3,3,4>
  and cite Sun; 32 for <3,4,4> cites Sun beside Wu and Peng (on paper,
  from the 28), so Tomar's 31 stays the best bound checked in Lean
  there; <4,4,4> does not change (Sun's 36 is below 39). Section 8 and
  the README say what the method is: a counting argument without a large
  search, which takes the 23 and class bounds for <3,3,3> from Tomar's
  Lean proof. (4) Sentences that our own <3,3,4> work has overtaken: the
  paper now points to the wider verified code in matmul/r334/verus334
  (49e9f84), and both texts say that the repository has a flip search
  for quotients of <3,3,4> (matmul/r334/exp/flipub.rs). Read of Sun's
  proof: the paper, the final Lean theorem, the audit transcript, and a
  scan of the 90 Lean files for sorry, added axioms and native_decide
  (none). NOT done: a build of that proof (it needs 1.05 GB of Tomar's
  compiled files). Our own verified proof of the 28 is not cited,
  because its record files are not in the repository; it must never be
  called new. Web searches found no newer bound for <3,4,4> or <4,4,4>;
  the 33 of matmul/r344 is a conjecture and is in neither text. Build:
  46 pages, xdvipdfmx, no overfull line, no undefined reference; the STE
  check flags nothing new. Greg (19:11): "Yes, commit and push".

- **<3,3,4>: THE FINAL RECORDS OF THE MAC'S RAISE OF CLASS 619, WHICH WAS STOPPED ON 2027-01-01 WITHOUT A RESULT
  (2027-01-01 16:45 to 17:15; Greg, to my question whether to commit the final records of the stopped run with corrected
  versions of the README section and of the snapshot record of 12-31: "Yes").** The stop itself is in the entry below.
  **In the repository now.** `matmul/r334/runs/gate/class619_mac_final_2027-01-01.txt` is the final record: the stop,
  the three runs, the leaves over the limit, the CPU and GPU time, and how to go on. `runs/gate/class619_mac/data` has
  the final files of the run: times.txt, completions.txt (753 ABORT lines, 749 distinct leaves), decided.txt (682, all
  UNSAT), mopup.log, the two hourly progress files (now with the last line of each run), and new result.final.txt,
  queue.log, the stop note STOPPED_2027-01-01.txt, before_stop.txt and after_stop.txt (the two snapshots of the stop
  script, absolute paths replaced), gpu.log (the GPU load a minute from 22:14 on 12-31) and FINAL_TIME in the place of
  SNAPSHOT_TIME; state.txt and frontier3.txt did not change since the snapshot. `tools/stop619.sh` is the stop script as
  it ran. The snapshot record of 12-31 has a note at its top, the README has a corrected Files line and a rewritten part
  of its section (now "2026-12-26 to 2027-01-01"), and `matmul/r334/RUNBOOK.md` has the final state in its table of
  steps and in section 6.3. **The numbers.** Three runs: 1,378 of 2,598 jobs, then 22,950 and 38,611 of 40,666;
  198,223,792 + 3,442,876,048 + 2,672,066,311 = 6,313,166,151 leaves checked, none with a completion; 2.165e12 nodes of
  the completion search; 192,912 + 2,358,079 + 2,925,634 s = 1,521.3 CPU-hours of the search and the leaf checks (for
  the last run the process times a second before the stop give 2,925,232 s). The finished jobs have 4,960,832,182
  leaves; no job ended after 17:55 on 12-31; 1,199,889,032 of the leaves of the last run belong to the ten jobs that
  were running at the stop, and a resume makes them again. Leaves over the limit: 749, of them 682 decided (4.76e11
  nodes, 150.2 hours of wall time on 5 threads, the largest 2.20e10 nodes) and 67 without a verdict; leaf 683 ran 4 h 26
  min (49.6e9 nodes) without one. The Mac's whole route up to the stop: about 3,370 CPU-hours (2,455 measured) and about
  156 GPU-hours (206 hours of wall time with the GPU in use; 13.4 GPU-hours measured by the logger at a mean load of
  90.2%, the rest estimated at 0.9 on class 619 and a quarter of that on the planes). This is not the cost of a complete
  route on the Mac: class 619 is not done, and the bound 25 of that class rests on the verified run. **Corrections.**
  The entry below gives 2,436 measured CPU-hours; with the process time of leaf 683 (18.9) it is 2,455. The snapshot
  record gives "about 1.3e9" for the leaves of the running jobs at 22:32 on 12-31; by the count of the final record (the
  leaves that the last run checked minus the leaves of the jobs that it finished) the number was 1.12e9. My local stop
  note said that the last line of leafcheck.log was 2 s before the stop; it was 40 s, and the committed copy says so.
  The README's section no longer says that the run goes on, which the entry below lists as not done. **Checks.** No
  absolute path of this machine is in the committed files; the stop script parses; the sums of the tables were computed
  again from the files. This commit is built on 41517b4, the Verus session's commit of 16:33 (its gate runs of the group
  rule, in `matmul/r334/verus334` only). Not done: a resume of the raise (nobody plans one); the records of the verified
  run, which are still on the AWS machine.

- **<3,3,4>: THE BOUND 28 IS NOT NEW (AN EARLIER CLAIM: W. SUN, 3 DECEMBER 2026); THE POINT AT LENGTH 32 OF <3,4,4> THAT
  THE ENTRY BELOW CALLS OPEN IS SETTLED, NEGATIVE; THE MAC'S RAISE OF CLASS 619 IS STOPPED (2027-01-01 11:40 to 13:30;
  Greg, to my question whether to write Wu and Peng's linear program again: "yes, write the linear program and test
  length 32. Can you also create a new sub-session for me to start work on the paper.", and to my question whether to
  commit the programs and to correct the record, the README section and this log on both points: "yes, commit and push;
  and let's stop the run as we found out that our result is not new.").** This entry corrects the entry below in two
  places. **The earlier claim.** The session for the paper, started at 11:40, found in its first turn the GitHub
  repository Lotus-in-Igne/rank334-f2: W. Sun (Shanghai University, as its citation file says), "A lower bound of 28 for
  binary 3 x 3 by 3 x 4 matrix multiplication", a manuscript and a Lean 4 proof (theorem `Lower28.bilinear_rank_ge_28`).
  The repository was created on 2026-12-03 at 11:09 UTC and has 11 commits, the last at 12:40 UTC on that day, and no
  license. I read its README and its citation file through the GitHub API. The argument is another one than ours: a
  decomposition with 27 terms gives two binary codes of length 27, and two counts of one number contradict each other.
  It builds on Tomar's Lean proof for <3,3,3> (his Zenodo record 23304899) and uses no large search; 32 for <3,4,4> and
  36 for <4,4,4> are corollaries there too. Nobody here has checked that proof or built its Lean files (the archives
  that it needs have about 1.05 GB). So our route is a second proof of the bound, by an exhaustive search given Tomar's
  table. What was wrong on our side: the entry below and the README section of 94b2c1a said that the new result is the
  bound for <3,3,4>, the commit message of 94b2c1a says it too, and I told Greg on 2026-12-20 and twice on 2027-01-01
  that nobody had claimed 28. I had looked at the papers that I knew and had not searched GitHub by the statement. A
  `git grep` over the tracked text files for statements that call the bound new found those two places only. The README
  now has a note at its top, a paragraph in its section of 2027-01-01 and the reference [5]. What this folder has beyond
  the bound: the bounds of 57 classes of quotients above the values of Tomar's table, no small lift of a decomposition
  with 26 terms of the quotient by a point of rank three, and decompositions of that quotient with 26 terms; I know no
  earlier claim of these and searched only the sources that the README names. **The point at length 32.** The bound 28
  adds the constraint "no rectangular coefficient of rank one" at length 32 of <3,4,4>, and Wu and Peng's witness
  violates it (entry below). `matmul/r334/exp/wupeng/wp_lp.py` writes their relaxation again as a linear program, from
  the checks of their verifier on the entries of one slot and of two slots: 2,028 variables, 21,750 rows <= and 13 or 15
  rows = at length 32. It is weaker than their relaxation, never stronger. Controls: their witness at 32 fits every row
  (largest excess 1e-12), and the program with their constraints is feasible there; at length 31 with their constraints,
  which their paper proves impossible, the program has no feasible point (least common violation 0.2538; a plain
  feasibility run had ended with a solver error after 69 s, so this run has one more variable for the violation); at 31
  without the constraint on the coefficients of rank one it is feasible. The test: length 32 with our bounds (the limits
  0, 6, 1, 2 and the caps from our class bounds, which equal those of Tomar's table at this length) and no rectangular
  coefficient of rank one: FEASIBLE, also with the limits 0, 5, 1, 2 and with no entry that needs the three-slot part of
  their check. `exp/wupeng/wp_exact.py` solves a vertex again over the fractions (187 entries; the 548 rows <= that hold
  with equality and the 15 rows = have the rank 187): 0 of the 15 rows = and 0 of the 21,750 rows <= are violated in
  exact arithmetic, and the point as a witness (189 entries, a common denominator of 100 digits) passes THEIR
  check_witness with our class bounds. Each rectangular slot of it has 32 coefficients of rank two and none of rank one;
  the square slot has 17.989 of rank one and 14.011 of rank three. So their counting with our bounds gives no 33 for
  <3,4,4>, and with the entry below no new bound for <3,4,4> or <4,4,4>. The test covers the constraints that I could
  derive from our bounds; another use of the class bounds in their method is not excluded. My estimate for Greg was half
  a day, and the first answer took 35 minutes. `exp/wupeng/run_lp.sh` runs every case in 2 minutes; its run of 13:11
  from the repository paths gave the results of the first runs (11:46 to 11:53) and the same witness byte for byte
  (SHA-256 868d5e1b...b906). The outputs and the witness are in `runs/gate/wupeng_counting/`, and the record
  `runs/gate/wupeng_counting_2027-01-01.txt` has a new section 5. **The Mac's raise of class 619 is stopped.** At
  13:05:58, on Greg's word above: first the waiting end phase and the leaf script with its one-leaf search, then SIGTERM
  to the search and to the leaf checker at the same moment. The frozen run script and the queue wrote their last lines
  and ended, and the GPU logger ended by its stop file at 13:07. Every process of the run has ended, and every file is
  kept. State: 38,611 of 40,666 jobs done (the ten jobs that ran start again on a resume); 6.31e9 leaves checked in the
  three runs (198,223,792 + 3,442,876,048 + 2,672,066,311), none with a completion; 749 leaves over the limit of 900 s,
  682 of them decided, all UNSAT, and 67 without a verdict. So this run did NOT raise class 619; the verified run on the
  AWS machine did, as it was reported. CPU time of the search and the leaf checks of class 619, measured by the run
  script: 192,912 + 2,358,079 + 2,925,634 s = 1,521.3 CPU-hours. The Mac's whole route up to the stop: about 3,370
  CPU-hours (2,436 measured; the rest from wall times: plane 658 about 250, the hard leaves of class 619 about 635,
  those of class 707 about 45) and about 156 GPU-hours (13.4 measured by the logger, mean load 90.2%; the rest estimated
  as in `runs/gate/class619_mac_2026-12-31.txt`). The final records of the stopped run are not in this commit; they are
  local in `runs/raise4/c619_L24/` (STOPPED_2027-01-01.txt) and `runs/scratch_keep_2027-01-01/stop619/`. Not done: a
  check of Sun's proof; the final records of the Mac's run in the repository (the README's section of 2026-12-31 still
  says that the run goes on); the records of the verified run, which are still on the AWS machine.

- **<3,3,4>: WHAT THE BOUND 28 GIVES FOR <3,4,4> AND <4,4,4> (32 AND 36 OVER F2, NOT NEW), AND WU AND PENG'S DOUBLE
  COUNTING WITH OUR CLASS BOUNDS: NO NEW BOUND, ONE POINT OPEN (2027-01-01 09:45 to 11:20; Greg, who plans a session
  for a paper on the <3,3,4> result: "What is the 3x3x4 rank bound that we prove? Does it prove anything new for
  3x4x4 or 4x4x4?", then "yes, download their scripts and run the test", and to my question whether to commit the
  test: "yes, commit and push").** **The consequences.** Tomar's substitution lemma (Lemma 3.3 of his paper) adds 4
  for each step, so 28 for <3,3,4> gives 32 for <3,4,4> and 36 for <4,4,4> over F2, one more than his 31 and 35. Wu
  and Peng ("Lower bounds of 32 and 39 for binary matrix multiplication", version 1.1.0 of 5 December 2026, Hexagon
  2612.00461v1) claim 32 and 39 over F2 and record 36 and 37 from Tomar's 27 and 26 alone; their second preprint
  ("All-field lower bounds for three small matrix multiplication tensors", 9 December 2026,
  doi:10.5281/zenodo.24979806, abstract read only) claims 26, 32 and 37 over every field. So the new result is the
  bound for <3,3,4>. Greg asked whether a paper could have the title "The rank of 4x4 matrix multiplication over F2
  is at least 36"; I advised against it and proposed the title on <3,3,4> and 28 (no decision yet). **The test.**
  Their proofs count pairs of tests with disjoint supports and take the class bounds of Tomar's table as input. Their
  repository (github.com/zxcipo753/binary-matmul-lower-bounds, commit 82f799d, 457 kB, MIT license for the programs)
  is unpacked outside this repository; I read its scripts before the first run, and every run had no network access.
  `matmul/r334/exp/wupeng/test_ours.py` reads their verifier as a module and puts the bounds of our route in the
  place of the table: 58 classes are higher (class 709 at 28, class 707 at 27, 18 classes of dimension 3, 35 of
  dimension 4, 3 of dimension 5; from the route file of the verified run, made again on the Mac). Controls: their
  verifier, unchanged, gives 1136 > 900 and 33696 > 6750, and my count function gives their Table 1. <3,4,4> at
  length 32: lower count -128 plus 16 for each rectangular coefficient of rank two (at most 384), upper count 16,200
  with Tomar's table and with our bounds. <4,4,4> at length 39: lower count 14,688, upper count 1,134,000 with both.
  Their rational witnesses at 32 and 39 pass every check of their verifier with our bounds; their witness for <3,3,4>
  at 27 fails with our 28, as it must. **The open point.** With the bound 28 a decomposition of <3,4,4> with 32
  terms has no rectangular coefficient of rank one (Step 1 of their Theorem 4.1, one length higher: 32 - 5 = 27
  terms would be left for <3,3,4>). Their checks do not contain this constraint, and their witness at 32 has 3.41
  such coefficients in each rectangular slot. So that witness does not show that their relaxation with the
  constraint added is feasible at 32; the linear program that made it is not in their repository. My first report to
  Greg (11:05) said that the witnesses settle both lengths; for <3,4,4> that was too strong, and the record and the
  README state the open point. In the repository: `exp/wupeng/test_ours.py` and `exp/wupeng/mk_mod.py` (it makes the
  copy of their verifier with one changed line that the test needs; the copy is not in the repository),
  `runs/gate/wupeng_counting_2027-01-01.txt` (the record) and `runs/gate/wupeng_counting/test_ours.out` (the
  output), a section of `matmul/r334/README.md` with the references [3] and [4]. Check: the two scripts, run from
  the repository paths with a new copy of their verifier, give the committed output byte for byte. Also on this
  day: the ORCID record of P. Wu that Greg named lists 902 works, 817 of them dated December 2026; five are on
  matrix multiplication (the two above; 3x3 over C and F3, doi:10.5281/zenodo.25036142; rational schemes for 3x3,
  doi:10.5281/zenodo.24711114; schemes over F3 with a symmetry of order 13, doi:10.5281/zenodo.24734990), and none
  claims 28 for <3,3,4> over F2. Not done: the linear program of their relaxation with the new constraint, their
  arguments on the labels of the terms at length 39, a reading of the second preprint, and any check of their
  proofs. **Corrected by the entry above: the bound 28 for <3,3,4> is not new (an earlier claim of 3 December
  2026), and the point that this entry calls open is settled.**

- **<3,3,4>: THE VERIFIED RUN ON THE AWS MACHINE ENDED WITH PROVED, SO RANK >= 28 OVER F2 HOLDS GIVEN TOMAR'S TABLE;
  THE MAC'S RAISE OF CLASS 619 RUNS ON AS AN UNVERIFIED REPEAT; A SNAPSHOT OF ITS RECORDS AND TOOLS FOR SAFE KEEPING
  (2026-12-26 07:32 to 2026-12-31 22:40; committed on Greg's words of 2026-12-31: "Do we have anything outstanding
  that we should commit and push for safe keeping from this session or any of it's children?" and, to the list of the
  files, "Yes, and pass my request on to the sub-sessions.").** **The verified run** (as the agent on the AWS machine
  reports; Greg passed its summary on at 22:00; its record files are not in the repository at this commit and belong
  in `matmul/r334/verus334`): PROVED at 00:05 UTC on 2027-01-01. With the code of 9771917: step A (42 raises, 54 min)
  and step B (13 planes and 4 by the transposition, 7 h 31 min, 17.7e9 leaves, every count equal to the unverified
  table). With the code of 49e9f84: step C (class 619 RAISED to 25: 96 h 12 min, 15,539,124,101 leaves, 208,629 hard
  leaves, 207,754 of them refuted in the second pass and 875 in pieces), step D (class 707 RAISED to 27 with
  21,877,161 leaves; class 708 in lift mode NO LIFT with 11,872,558 leaves; both counts equal the Mac's) and step E
  (0.1 s). About 21,285 core-hours in all, 16,310 of them step C. **The Mac's raise of class 619**
  (`matmul/r334/runs/gate/class619_mac_2026-12-31.txt`, a snapshot of 22:32, with `class619_mac/data` and
  `class619_mac/tools`): three runs (from 12-24 04:50, paused after 4.1 h for the point searches; from 12-25 22:56
  with `SPLIT=2`, stopped cleanly at its limit of 48 h on 12-28 at 21:31 with 22,950 of 40,666 jobs done; from 12-28
  21:35:58 with a limit of 72 h). 38,611 jobs are done; the runs checked 198 million, 3.44 billion and 2.60 billion
  leaves, none with a completion; 705 leaves ran over the limit of 900 s, and `exp/oneleaf` decided 635 of them (all
  UNSAT, 4.4e11 nodes, the largest 2.2e10). The limit of the third run passed at 21:36 on 12-31 with 2,055 jobs not
  done, so that run ends when its ten large jobs end, and `resume619b.sh` then starts it again. `endphase.sh` (its
  gate: 12 cases passed) waits to decide the leaves over the limit that are left. **Wrong estimates**: my dates for
  the end moved from 12-28 to "1 January at the earliest". The causes: the time limit of the second run, a few large
  jobs with most of the work (the largest finished one took 70 h), and a leaf cost that differs by a factor of 500 (50
  to 28,000 nodes a leaf by the hour, at 10 to 18 G nodes an hour). On 12-30 I wrote that the limit of the third run
  would not matter; that was wrong, because the large jobs held the threads. Now: no good date; the earliest is 2
  January 2027, a guess is 3 to 7 January. **CPU and GPU so far** (Greg, 22:08: "I'd like to know how many CPU and GPU
  hours the complete Mac run takes."): about 3,170 CPU-hours. Measured: the 12 planes 538.6, class 619 1,384.6, class
  707 166.7, class 708 209.8. Estimated: plane 658 about 250, the 635 hard leaves about 575, the 14 hard leaves of
  class 707 about 45. About 145 GPU-hours: 192 h of wall time with the GPU in use, at a load of 84 to 94% on class 619
  in spot readings; a logger measures the load from 22:14. **Also**: Greg's request went to the three sub-sessions
  with uncommitted files: the Verus-verified search (`verus334/runs/hardprof`, and the records on the AWS machine),
  the Lean port (7 changed and 40 new files of 2026-12-15 in `leancal`; it committed and pushed them as 028ebed at
  22:31) and the side quests (a report and 7 research notes of 2026-12-16 in `doc`). **Not done**: the end of the
  Mac's raise and of its end phase; the final CPU and GPU totals; the tools of this snapshot as tools of the top
  folder, with a gate that runs from the repository.

- **<3,3,4> CLASS 708 ENDED: ITS FOUR LEAVES WITH A COMPLETION HAVE NO LIFT WITH A REMAINDER OF RANK 2 OR LESS, SO
  RANK >= 28 NOW RESTS ONLY ON THE RAISE OF CLASS 619; A FIX OF exp/allcomp_run.sh; THE RUNBOOK'S NEW LAST STEP
  (2026-12-25 13:16 to 2026-12-26 07:32; committed on Greg's words of 2026-12-25 23:31: "yes, commit these records to
  the main branch and push them to GitHub, together with the Verus session's two local commits", and of 2026-12-26
  07:30, with the fix of the script: "yes, commit and push"; the Verus session pushed its own commits before, the last
  63c3677).** **Class 708** (`matmul/r334/runs/gate/point708_L26_2026-12-25.txt`): the point search at L = 26 ended at
  22:55 after 19.5 hours (211 CPU-hours): 1,349 jobs cut into 128,174 pieces, 11,872,558 leaves; only the four leaves of
  10:33 have a completion, none ran over the time limit; the lift test (`exp/allcomp_run.sh`): 2 classes of completions
  under GL4 in each leaf, 8 in all, no lift with a remainder of rank 2 or less. So the second condition of the finer
  last step holds, and rank(<3,3,4>) >= 28 over F2 follows IF the raise of class 619 ends with every leaf refuted
  (programs not formally verified). A local chain ran it: the started jobs of the stopped run took 7.4 hours, `SPLIT=1`
  cut the 9,318 jobs that had not started (31 minutes on one thread), they ran with `NOSTOP=1` (4.4 hours), then the
  lift test, then the restart of class 619 (22:56, queue q7: `SPLIT=2` made 39,288 sub-jobs of its 1,220 open jobs, the
  third level of the checker on the GPU). **The fix**: a test of the runbook's command on class 707's results gave ERROR
  where NONE was due: the script of 6c9a921 took a leaf over the limit decided UNSAT as undecided, and had no cosets for
  one decided SAT (an ABORT line has only the labels); now the cosets come from the labels (checked so on every SAT
  line), and a failure of its awk program is an ERROR, not NONE; 14 cases pass with the awk of macOS and with GNU awk;
  class 708's result does not change (no leaf over the limit). **RUNBOOK.md**: the table of steps (D is now class 707 at
  27 and the lift test of class 708), the point searches with `NOSTOP=1` and `exp/allcomp_run.sh`, the Mac's numbers of
  class 708 (its leaf count must come out on any machine), the special case of a completion. **At the commit**
  (2026-12-26 07:25): class 619 has 4,875 of its 39,288 sub-jobs done and 148 million leaves checked in this run, none
  with a completion; its 39 leaves over the time limit (5 from the paused run) are all decided by `exp/oneleaf`, none
  with a completion; its end is expected between the evening of 2026-12-28 and the morning of 2026-12-30 (about 60 hours
  more by the sub-jobs done so far, about 100 by the sampled estimate of 2026-12-24).

- **<3,3,4> CLASS 708 HAS LEAVES WITH A COMPLETION, SO THE PLANNED LAST STEP FAILS; A FINER LAST STEP, THE PROGRAM
  THAT LISTS EVERY COMPLETION AND TESTS EVERY LIFT, AND CLASS 708 TO ITS END (2026-12-25 10:33 to 13:40;
  committed on Greg's word of 13:11: "yes to both", to my question whether to commit the new programs and the record
  to the main branch and push them).** **Completions** (`matmul/r334/runs/gate/point708_completions_2026-12-25.txt`):
  after 49,140 of its 58,469 jobs the leaf checker of the point search of class 708 at L = 26 found four leaves with a
  completion, four decompositions of T mod v3 with 26 terms (v3 = 84, the anti-diagonal, rank 3), each multiplied out
  by a second script; so T mod v3 has rank 26 (Tomar's lower bound), and the step "both point classes at 27" fails;
  over all 2^26 lifts of each, the least rank of the remainder is 3 (29 terms, the known bound). **The finer step**: a
  decomposition with 27 terms has a first factor of rank 2 or 3 (Tomar's Lemma 3.1); class 707 excludes rank 2 if
  class 619 is raised; rank 3 gives a completion of a leaf of class 708 whose lift leaves a remainder of rank 1; so
  rank >= 28 follows if class 619 is raised and no completion of a leaf of class 708 lifts with a remainder of rank
  <= 1. **The program** (`matmul/r334/runs/gate/allcomp_708_2026-12-25.txt`): an all-completions mode of the
  completion search (`ccore.rs`, off by default), `exp/allcomp.rs`, `exp/lift.rs` (the lift test: 4,095 small linear
  systems for rank <= 1, 2,794,155 for rank 2; every lift found is checked and multiplied out), `exp/lifttest.rs` and
  `exp/allcomp_run.sh` (new). The four leaves: 2 classes of completions under GL4 each (stabilizer 1), under 0.1 s a
  leaf, every remainder of rank 3 or more. Checks: the default mode gives the lines of the installed `csolve` on three
  test sets; the lift test agrees with a Gray code over every lift on 840 random cases; without the symmetry rules
  each leaf has 40,320 = 2 x 20,160 completions in the same two classes; Tomar's own completion search, patched to list
  every completion, gives the same 1,840 completions in the same order with the same node counts; a count by the SAT
  solver CaDiCaL found nothing in 30 minutes and checks nothing. **The run**: `run_plane4.sh` has the switch
  `NOSTOP=1` (no stop at a completion; `test_plane4.sh` passes with and without it); a local chain resumes class 708 in
  the queue pt5 with `NOSTOP=1` and `SPLIT=1` when its started jobs end, then runs `exp/allcomp_run.sh`, then restarts
  the raise of class 619 in the queue q7 if no lift has rank <= 1. The commit was checked in a clean copy: the builds,
  the new tests and `gate/run_gates.sh` with the GPU pass. At the commit (13:37): class 708 has 49,147 of 58,469 jobs
  done and 5,913,996 leaves checked, 4 with a completion and none over the time limit; its started jobs run, and the
  chain waits for them; class 619 stays paused at 198 million leaves checked.

- **<3,3,4> THE POINT SEARCH OF CLASS 707 AT L = 26 ENDED: EVERY LEAF REFUTED, IF CLASS 619 IS RAISED; CLASS 708 RUNS;
  A GAP IN THE TIME LIMIT OF A LEAF IS CLOSED (2026-12-25 03:24 to 08:30; committed on Greg's word of 07:21: "commit
  the five files (the fix in leafcheck.rs, the two new records, the README paragraphs and the runbook numbers) to the
  main branch and push them to GitHub, after the gate script has passed in a clean copy").** **Class 707**
  (`matmul/r334/runs/gate/point707_L26_2026-12-25.txt`): 2026-12-24 09:00 to 2026-12-25 03:24, 18.4 hours on the M4
  Pro; 2,216 jobs, 4,533,586,018 nodes, 21,877,161 leaves; 6,491,800 refuted at the root of the completion search,
  15,385,347 by the completion search of leafcheck (9,917,801,354 nodes), 14 over the limit of 3,600 s and refuted by
  `exp/oneleaf` (4,681,685,005 nodes; the last two with 1.28e9 and 1.23e9); no completion. So T mod v2 has no
  decomposition with 26 terms (class 707 has bound 27) IF class 619 has bound 25: the IP takes 18 planes at 25, 17
  of them raised, and the raise of class 619 is paused at 198 million leaves checked. Two jobs (`2,3,4`:
  2,275,856,238 nodes, 10,050,431 leaves; `2,2,3`: 892,743,087 nodes, 5,907,734 leaves) hold 70% of the nodes and ran
  alone for the last 7.2 hours. **Class 708** started by itself at 03:24 with the new leaf checker (1,349 jobs under
  its group of order 336); after 6 minutes 1,210 jobs were done and the search was stopped as planned for `SPLIT=2`.
  **The gap** (`runs/gate/leafcheck_limit_2026-12-25.txt`): the leaf checker then held one thread on one leaf for over
  seven minutes at `LEAFSECS=300`. On the CPU path leafcheck searches the children of the root of a leaf one after
  another, and the solver tests its limit only at every 1,024th node of one call, so a leaf whose subtrees are all
  smaller had no limit (no verdict was wrong). `leafcheck.rs` (cpu_below) now tests the time of the leaf before every
  subtree: with a limit of 0.002 s a leaf the old program ends none of 600 point leaves and the new one 45; node
  counts without a limit are the same; the gate script and the gates of the three GPU levels pass in a clean copy.
  The stuck checker was stopped by hand (820 of 1,349 jobs recorded), and class 708 went on at 03:44 in the queue
  `pt4` with the fixed checker: its 529 open jobs became 57,649 sub-jobs (58,469 jobs in all), which run in random
  order. **The runs at the commit:** class 708 has 45,185 of its 58,469 jobs done at 08:20 on 2026-12-25, with
  2,060,693 leaves checked, none with a completion and none over the time limit; class 619 stays paused at 198 million
  leaves checked until class 708 has ended.

- **<3,3,4> THE COMPLETION SEARCH WITH LESS WORK FOR THE SAME TREE (3 TIMES AS FAST ON POINT LEAVES), AND A THIRD LEVEL
  ON THE GPU AS AN OPTION (2026-12-24 21:40 to 24:00; Greg, 18:42: "Keep the search running on this Mac at
  the meantime and speed it up where you see that you can"; committed on his "yes please" of 22:45 to "When the
  repository's gates have passed and the records are written, should I commit these files to the main branch and push
  them to GitHub?").** **Why.** At 21:44 the point search of class 707 had used 63.0 CPU-hours for its search and 43.6
  for its leaf checker, and its 13 decided leaves over the time limit had taken 9.1 hours of `exp/oneleaf` on 5 threads
  (3,453,330,539 nodes). Profiles of the two running programs: in the checker 55% of the time was the count of the
  candidate pairs of a term; in `exp/oneleaf` 47% was the eliminations for the ranks and kernels of a child and 14%
  the update of the residuals. **What changed in `ccore.rs`** (the tree and every node count are the same): a child's
  pair goes into the residuals only when the child has children; the rank of M + b c^T comes from the information of
  M (rank + 1 when b is outside the column space and c outside the row space, rank - 1 when both are inside and
  c . v = 1 for b = M v, the same rank otherwise); for the functionals that the first test of a child reads, the
  kernels and the solutions of M + b c^T come from those of M too, so a child that ends at this test (97% on a large
  leaf) has no elimination; the count of the candidates of a term ends at once when no b or no c is left, and reduces
  the equations of the tight functionals as bilinear forms first (nine in ten of the counts with the result 0 end
  before the loop over the b); the pair symmetry is applied while the candidates are listed; a count reads the
  functionals with slack 1 per b for its first 16 b; and the choice of the branching term makes its counts once, not
  twice, at a depth where the last four nodes all lived on (on a leaf with equal first factors one node in eleven has
  children, and nearly every node that passes the first test lives on). **Measured** (one thread, CPU cycles, every
  leaf with the verdict and node count of before): 7,839 leaves of the point search of class 707 671.6e9 to 209.0e9
  (3.2 times), the first 2,000,000 nodes of a large point leaf 74.2e9 to 14.9e9 (5.0), the 14 leaves over the limit
  of class 707 with `--gauge` (300,000 nodes each) 259.9e9 to 132.0e9 (2.0), 64 costly leaves of class 619 33.3e9 to
  16.9e9 (2.0), 22,499 hard leaves of plane 658 16.3e9 to 10.9e9 (1.5); `exp/oneleaf` on the large point leaf:
  52,249,798 nodes in 50 to 60 s for 192.7 s. **Gates**
  (`matmul/r334/runs/gate/ccore_fast_2026-12-24.txt`): against the `csolve` of commit 2774723 every output line is
  equal on 24 runs (28,499 plane leaves, 70 of class 619, 7,868 point leaves, 100 leaves with a known completion of
  each of five classes; with and without `--pairsym` and `--gauge`); `CSOLVE_CHECK=1` (every rank, kernel and solution
  of the new rules against eliminations) passes on 11 sets; `gate/run_gates.sh` passes with the GPU, in the working
  tree and in a clean copy of the commit's code; a resume of `exp/oneleaf` from half of the old program's record gives
  the known node count. **The third level on the GPU**
  (`leafcheck --levels 3 --gpugauge`; `run_plane4.sh` with `LEVELS3=1`, default off; `lcgpu.rs`, `lcgpu_none.rs`,
  `test_plane4.sh` case 1c): measured in the morning (6.02 to 3.03 CPU-seconds on 64 costly leaves of class 619) and
  held back by one failed test item; the cause was the test mode `--gputest`, which sent more nodes in one request
  than the kernel takes (a leaf with a completion has over 2^20 nodes at the third level); with pieces the GPU ends no
  node that the CPU keeps on six sets (`runs/gate/levels3_2026-12-24.txt`). **In use on the Mac:** the leaf script of
  class 707 went on in its last leaf with the new `exp/oneleaf` from 22:36 (from the record of the first run); class
  708 will start with the new programs (the queue `pt3`). **The runs at the commit:** the point search of class 707
  (its results hold only if class 619 is raised) has 2,214 of 2,216 jobs done at 23:36 on 2026-12-24, with 15,710,709
  leaves checked and none with a completion; its 14 leaves over the time limit are all refuted (4,681,685,005 nodes of
  exp/oneleaf in all; the last one, 1,228,354,466 nodes, with the new program from its record); class 708 waits for
  its end, and class 619 stays paused at 198 million leaves checked.

- **<3,3,4> THE HANDOFF TO A LARGER MACHINE (A RUNBOOK, A LINUX BUILD, GATES), AND WHAT 2026-12-24 SHOWED: RARE, VERY
  LARGE LEAVES LIMIT THE ROUTE (2026-12-24 08:55 to 19:30; Greg, 12:36: "I want to run the whole 3x3x4 search on the AWS
  machine driven by a different agent than you. Is everything that agent would need to know pushed to our github repo?";
  committed on his "Yes to all" of 18:42 to my two questions: the commit with its push, and the download of the wheel
  highspy 1.15.1 for a container test with the real LP library).** **The handoff.** `matmul/r334/RUNBOOK.md` (new) is
  written for an agent without this history: the statement and its parts with their state, how a raise works and what
  its files mean, the setup on Amazon Linux 2023 (aarch64), the gates with expected values, every step with its command
  and the results of the Mac (the 13 plane raises with their exact leaf counts), the special cases (a leaf over the time
  limit, a leaf with a completion), what to record, and what is not tested. New: `lcgpu_none.rs` (leafcheck without
  Apple's Metal: every leaf on the CPU; chosen by the target system or `--cfg nogpu`), `lp/build_linux.sh`,
  `gate/run_gates.sh` with small inputs (nine tests, and the raise of class 659 as a test at full size),
  `exp/split_jobs.sh` (the open jobs of a stopped raise cut into sub-jobs; the search takes job prefixes of any length),
  `mopup_open.sh` (decides the leaves over the time limit with `exp/oneleaf`), `exp/ladder619.sh` (proves again the 38
  bounds of the raise list of class 619), `exp/tight_rows.py` (the full rows of a leaf with their classes),
  `gate/c619_mac/` (the job list of class 619 and its 1,378 finished jobs). Changed: `leafcheck.rs` (the stand-in, a
  line and no GPU when there is none, the unit of the peak memory), `run_plane4.sh` (the stack limit on Linux),
  `raise_queue.sh` (`sha256sum`). Tests on the Mac (`runs/gate/handoff_2026-12-24.txt`): the gate script passes without
  the GPU; the build without the GPU part has the verdicts and node counts of the build with it; the split gives exactly
  the leaves of the whole jobs (78,165 on 60 jobs, 30 of them cut into 4,560); the mop-up refuted the three leaves over
  the limit of point 707. **A Linux test before the handoff:** in a Debian 12 container on the Mac (aarch64, g++ 12.2,
  rustc 1.94.1, no network; a stand-in for the LP library that ends the program at any LP call, `gate/linux_test/`) the
  first build failed: the NEON loads and stores of `lp/lineenum9vrf.cc` do not compile with g++ on Linux, where uint64_t
  is unsigned long. With two macros that cast (the Mac builds the same three programs byte for byte from the old and the
  new source), Tomar's build.sh, our build script and all eight gates pass there with the Mac's node and leaf counts,
  the point search at L = 25 included. **The same container with the real LP library (18:45 to 19:06).** On Greg's yes
  the wheel highspy 1.15.1 for Linux on aarch64 came from PyPI (sha256 070c1ce9..., the value that PyPI lists; wheels
  exist for Python 3.9 to 3.14), and its `libhighs.so.1` went into the container: both builds link it, all nine gates
  pass with the Mac's counts, and two classes of step A (132 and 221: Tomar's `mkipS9` and `lineenum9m8`, our
  `leafcheck`) give the Mac's 1 and 6 leaves. A statement of mine was wrong and is corrected in the README, the runbook
  and the record: his search programs do not solve every LP with HiGHS; like ours they take their own LP solver first
  and HiGHS when it gives up, so no LP of these runs went to HiGHS. `gate/linux_test/highs_lp_test.sh` (new) gives every
  LP to it (`--highs`): our search on 10 benchmark jobs of class 658 has the 23,430 leaves of the run with its own
  solver (sorted files equal), and his `lineenum9m8` the 6 leaves of class 221. Not tested: Amazon Linux itself, more
  than 12 threads. **The day.** Greg, 08:53, on my two questions (pause class 619 and run the point searches first;
  commit the correction): "yes to both". Class 619 is paused since 08:59 (198 million leaves checked, none with a
  completion; three leaves over the limit of an hour, not decided). The point search of class 707 runs since 09:00 with
  class 619 taken as raised: at 18:40 2,210 of 2,216 jobs done by the search, 9,879,059 leaves written, 9,865,589
  checked, none with a completion; the job 1,2,2 ended after 9.2 hours with 1,571,447 leaves, and the six open jobs
  (1,2,3; 1,2,4; 2,2,3; 2,3,4; 2,4,5; 4,5,6) have written 8.2 million leaves with nothing to say how much is left; 14
  leaves over the limit of an hour, all by 16:14 (twelve in the job 1,2,2, two in the job 1,2,3), eleven of them refuted
  so far (6.9e7 to 3.2e8 nodes each; such a leaf is searched twice, and at five an hour they took about as much of the
  machine as all other leaves). **The finding:** the cost is in rare leaves. Of 8,220 leaves sampled along two open jobs
  of class 619, the 100 costliest hold 76% of the nodes; in the costliest every node is at depth 3 or above. The leaves
  over the limit are full on rows of a few classes with low bounds (class 619: the classes 137, 150, 45, 52; point 707:
  one plane of class 595 with four terms at its cap), and the raises that would lower those caps are large themselves:
  class 595 at L = 22 wrote 342,928 leaves in a minute and its checker finished no block in four minutes; class 596 at L
  = 23 had 5.3 million leaves after 27 minutes. Both stopped. **The low planes:** the 40 bounds of the survey of
  2026-12-22 lower 4,179 plane rows of the point IP; they remove families of leaves (44% of 760 leaves of the start of
  one job survive, none with class 628 at 24), but a sampled estimate of the whole search does not change (3.2e8, 4.9e8,
  4.5e8 nodes), and of the 17,403 leaves that the search writes in 150 s on that job 95.2% keep every row (84.6% with
  class 628 at 24), while the excluded leaves hold 1.6% (2.0%) of the completion nodes of every tenth leaf: small
  levers. `exp/ladder_low.sh` with `gate/low_planes.txt` (new) proves the 40 bounds again (tested on three classes). My
  first message to Greg about this (10:31) was too strong and was corrected at 10:47, and a line of 14:30 (91% of the
  nodes in excluded leaves, from the 760) was corrected in the next status: the same error as in the entry below, a
  sample from the start of one job. The raise of class 628 from 23 to 24 was taken up again and is paused since 14:38
  (2,847 of 2,854 jobs, 19.8 million leaves checked, none with a completion). **Exact ranks (new):** a walk in the flip
  graph on the plane classes 594 to 653 meets our proved lower bound for class 595 (22), class 627 (22), the classes 623
  and 625 (23), 637 and 644 (24), 639 (24) and 653 (24), each decomposition multiplied out (`runs/ub/`); so class 595
  cannot be raised, and no raise excludes the leaves with four terms in one of its planes. **The image of a point
  leaf:** its terms outside such a plane are a 22-term leaf of class 595, but that smaller problem is the larger tree
  (92.6 million nodes at 36% for one image, 115 million for its point leaf), and images repeat too little for a table
  (165 among 398 leaves). **The rule for equal first factors on the costly point leaves:** 12 of the 14 have a label
  twice; with `--gauge` (premise at L = 26: Tomar's bound 26 for the point classes) `exp/oneleaf` refutes one with
  51,599,469 nodes for 141,348,380, and the leaf script runs with it since 16:38; for the checker it stays off (ordinary
  leaves: 14% fewer nodes on one sample, 28% more on another). **Measured, not installed:** a third level of the
  completion search on the GPU and the rule for equal first factors in its kernel: 6.02 to 3.03 CPU-seconds on 64 costly
  leaves, the same verdicts and node counts. **Dropped:** a test of a whole group with the functionals of slack 1 (5%
  fewer nodes on the costly leaves, 19% more time); the rule for equal first factors on point leaves (no less time).
  **The restart in pieces (18:20 to 18:45, after a second reading of the runbook as its reader).** `run_plane4.sh` has
  the option `SPLIT=K`: at a resume the jobs without a state line are cut into their sub-jobs K levels below by
  `exp/split_jobs.sh`, with the program and the options of the raise's own search, and the two lists are exchanged in
  the raise's folder under a mark file (a state file read with the other job list would name wrong jobs as done; a run
  that finds the mark stops). `raise_queue.sh` freezes `exp/split_jobs.sh` with the other tools. Tests: `test_plane4.sh`
  case 6 (new): 30 of the 60 benchmark jobs of class 658, then `SPLIT=2` (4,590 jobs, 2,000 of them run), then `SPLIT=1`
  (12,958 jobs): every job once, 48,484 + 16,013 + 13,668 = 78,165 leaves; two jobs of the real point search of class
  707 (1,2,18 and 1,2,19: 7,839 leaves whole, the 5,415 + 2,424 of the run's state lines, and 7,839 from their 649
  pieces, sorted files equal); the planned stop of the runbook through the queue on class 640 at L = 23 (the search
  stopped by its process id after 12 s with 707 of 3,862 jobs done, then the queue again with `SPLIT=2`: 43,588 jobs,
  each once, 247,623 leaves, raised to 24); `gate/run_gates.sh` test 8b (new): the point search of class 707 at L = 25
  stopped after 300 jobs and ended with `SPLIT=2`. `mopup_open.sh` and the result line of `run_plane4.sh` count a leaf
  once whose `ABORT` line is there twice (a job that ran again after a hard stop): before, `open_decided.txt` was never
  written in that case. The runbook: its table cited "his Section 4" for the last step, which is Tomar's Lemma 3.1 and
  the argument of his Proposition 3.2 with 27 for 26; its setup names the package of the static C++ runtime that his
  build.sh links (not checked on Amazon Linux) and says that Python 3.9 is enough. **Greg, 18:42, after his yes:** "Keep
  the search running on this Mac at the meantime and speed it up where you see that you can. It might be a while before
  I fire it up in AWS. I'd like to have a Verus/Rust certified correct version when I do. Can we do that?" **Estimate
  for 192 Graviton cores** (rough; nothing has run there): 10 hours for the 13 plane raises again, 5 to 30 for class
  619, 1 to 20 for the two point searches.

- **<3,3,4> A CORRECTION OF COMMIT 97e1a97 (A RAISE ABOVE CLASS 369 CAN SHORTEN THE RAISE OF CLASS 619), THE SIZE OF
  CLASS 619, AND THE POINT SEARCHES FIRST WITH CLASS 619 PAUSED (2026-12-24 06:55 to 09:10; committed on Greg's "yes to
  both" of 2026-12-24 08:53 to the questions "Should I pause class 619, stop the waiting start script, and start the two
  point searches (classes 707 and 708 at L = 26) now? And should I commit the corrected README and record to the main
  branch and push them to GitHub?").** **The correction.** Commit 97e1a97 says in its message, in the plan entry below
  this one, in its README paragraph and in section 9 of `runs/gate/class619_ladder_2026-12-24.txt` that no raise of a
  class above class 369 can shorten the raise of class 619, because the costly leaves have four terms on the lines of
  the classes 120 and 125. That was wrong. The leaf samples behind it were the first 12 seconds of each job, and a
  depth-first search meets the smallest labels first. A spread sample (250 random nodes three levels below the 12 open
  jobs with the label 2 two or three times; 17,730 leaves) shows this: the 19 rows with the bounds found so far remove
  9.5% of the leaves with the label three times and none of the others, so q6 was rightly not restarted for them; but a
  bound of 20 on all seven classes 132, 146, 149, 154, 158, 159 and 161 would remove 87% of the leaves with the label
  three times and 21% of those with it twice, and 81% of the nodes of the completion search on 6,000 leaves of the
  sample (12% in the costliest sub-job). Class 161 is at 20; the raises of the other six from 19 to 20 did not end in 30
  to 50 minutes each. The five classes with bound 16 (120, 125, 138, 139, 155) have rank exactly 16 (new: class 138 has
  9 leaves with a completion at length 16; 139 and 155 are the classes of the transposes of 120 and 138). The README
  paragraph is rewritten and names its first version, and the record has the correction as section 10; the message of
  97e1a97 and the plan entry below stay as they were written. **The size of class 619** (record, section 11): three runs
  of the sampled estimate give 8.1e8, 1.9e9 and 5.4e9 leaves (the samples differ with the timing of the threads). The
  costly leaves lie in few subtrees that the sampling does not reach: 7 nodes of the completion search a leaf on sampled
  leaves, 96 measured over the first 1.94e8 leaves, 2,700 in the pockets from 07:39 to 08:59, and 20,000 in the pocket
  at the pause. In the costliest sampled leaf (40,856 nodes) 88% of the nodes are children of nodes that branch on a
  term of the group of the three equal first factors. Two tests gave little: a test of such a group (independent b and
  independent c with the products c_i . x(b_k) = [i == k] in every tight functional) removes 4% of the nodes of the 40
  costliest leaves and is not kept; a lookup of the terms outside a superspace W through the smaller problem T mod W
  refutes 84% of the leaves at the start of the largest job, but for the costly leaves that problem is not cheaper than
  the leaf. With today's tools class 619 needs 1 to 3 days in all, and about a tenth is done. **The point searches
  first** (record, section 12). The search of class 619 is stopped with SIGSTOP since 08:59:16 (197.8 million leaves
  checked, none with a completion, none over the time limit; no work is lost, its checker finishes the leaves that it
  has, and SIGCONT continues the search). The queue pt runs class 707 and then class 708 at L = 26 since 09:00:07,
  started by hand with the command of `start_points_after.sh`: 12 search threads, 12 checker threads on the CPU, the
  frozen tools of 2026-12-23, the 18 planes taken at 25. Class 619 is one of the 18 and is not raised, so the results of
  the point searches hold only if its raise ends with every leaf refuted. Class 707 has 2,216 jobs; the dry run of
  2026-12-23 had 2,213 from the same IP (three nodes that it pruned are kept here; both lists are valid). **Asked by
  Greg and answered, not started:** class 619 on more machines. Its 1,220 open jobs are independent and can be cut into
  smaller pieces, so the gain is near the number of machines; it needs machines, a dispatcher (about a day with its
  tests) and, for Linux servers, a build without the Metal part. **Lesson:** a sample of the first seconds of each job
  of a depth-first search shows one corner of the tree; before a claim about the leaves, sample random nodes deep in the
  open jobs.

- **<3,3,4> THE PLANES 678, 685 AND 684 AT 25 (17 OF THE 18 OF THE POINT SEARCHES), AND CLASS 619 AGAIN WITH A STRONGER
  IP: THE CLASSES ABOVE IT ARE RAISED FIRST (2026-12-23 22:00 to 2026-12-24 06:55; committed on Greg's "commit these 10
  files to the main branch and push them to GitHub" of 2026-12-24 06:51).** **The raises** (queue q3, no leaf with a
  completion, none over the time limit; `runs/gate/plane_raises_q3.txt`): class 678 (22:00 to 02:17, 4.27 h): 2,228
  jobs under the group of order 6, 24,806,326,819 nodes, 1,886,616,154 leaves, 50.6 CPU-hours and 3.1 GPU-hours; class
  685 (02:17 to 03:30, 1.22 h): 4,175 jobs, 7,053,578,430 nodes, 400,459,304 leaves, 15.1 CPU-hours and 0.7 GPU-hours,
  and class 684 with it by the transposition. The queue q3 ended at 03:30:32: 17 of the 18 planes are at 25. **Class
  619, first run** (queue q4, from 03:30:54, with the rule for equal first factors and 12 checker threads): no stall as
  on 2026-12-23, but the leaf checks held the search at 10,000 to 20,000 leaves a second with 138 nodes of the
  completion search a leaf: 57,899,578 leaves in 54 minutes, none with a completion, where the sampled estimate has
  3.35e9 leaves. That is 2 to 4 days, not the 8 to 12 hours of the estimate of 2026-12-23, which took the search and
  not the leaf checks as the limit. The raise was stopped by hand at 04:25 (Greg was away; reported to him at 05:00).
  **The classes above class 619.** A row of the IP of a class S says that at most L - lb(W) terms have their first
  factor in a superspace W of S, and the IPs so far took every lb(W) from Tomar's table. The 63 spaces S + <v> of class
  619 are in 38 classes of dimension 4 with bounds 20 (class 369, one label), 21 (17 classes, 24 labels) and 22 (20
  classes, 38 labels) (`exp/supclasses.py` and `exp/above_classes.py`, new). `sub_raise.sh C L` (new) makes one raise
  step of such a class: Tomar's `mkipS9` and `lineenum9m8` with a leaf file, then `leafcheck --gauge` on the CPU;
  `exp/ladder_steps.sh` (new) repeats steps and `exp/collect_raises.py` (new) gives the bounds that the steps in a
  folder prove. Results of 04:00 to 04:50: all 17 classes with bound 21 are at 22, and 18 of the 20 with bound 22 and
  four of the first group are at 23 (35 classes of dimension 4 raised); the classes 132, 146 and 221 of dimension 5 are
  one higher. Every step is a search of seconds to minutes with all leaves refuted (one leaf over the time limit was
  decided by `exp/oneleaf`). Exact ranks found on the way, each by a leaf with a checked completion: class 369 has rank
  20, the classes 413, 431 and 456 have rank 22, and the classes 120 and 125 of dimension 5 have rank 16. **The new
  IP.** `run_plane4.sh` has the option `RAISEX="class=bound,.."`: `mkipS9` gets these bounds, with the classes of the
  transposes, the list is kept in `raisex.txt`, and the result line names it. With the 38 classes the IP of class 619
  has 41 labels that may occur once, 21 twice and one four times (before: 38 twice, 24 three times, one four times) and
  2,598 jobs for 3,362, and the sampled estimate falls from 3.35e9 leaves to 8.1e8. The queue q6 runs class 619 with
  this IP since 04:50:47 (a queue q5 with 35 of the classes ran from 04:38 to 04:41), and the script that starts the
  point searches waits for q6. At 06:54, after 2.06 hours, q6 had checked 190,307,247 leaves, none with a completion,
  with 1,378 of its 2,598 jobs done; since 06:46 it is in a stretch of costly leaves (1,000 to 5,000 leaves a second
  with 190 to 840 nodes a leaf). The raise of class 619 will rest on these small raises of ours, and its result line
  will name them. **Checks** (`runs/gate/class619_ladder_2026-12-24.txt`): Tomar's own pipeline with `tsolve334` on two
  steps and the pipeline of the plane raises on seven give the same verdicts; `run_plane4.sh` with `RAISEX` builds the
  rows of an IP made by hand, and without it gives the results of the commit before; for the leaves with the label of
  class 369 four times a second way (`exp/lift369.py`, new: such a leaf reduces to one of the 225 profiles of class 369
  at length 20 that have a completion) leaves 17 leaves, all refuted, and the search itself lists 516,525 leaves with
  the label four times, of which exactly these 17 reduce to one of the profiles. **What gave nothing.** The 38 classes
  do not change the point searches (a trial IP of point 707 has 2,189 jobs for 2,213), so their IPs stay as they are.
  The seven classes of dimension 5 above class 369 with bound 18 were raised to 19 (132, 146, 149, 154, 158, 159) and
  20 (161), but on a sample of 841,257 leaves of q6 their rows remove only leaves with the label of class 369 four
  times: the costly leaves have four terms on the lines of the classes 120 and 125, whose rank is exactly 16, so q6 was
  not restarted. A split of a node by the two cases of a functional with one unit of slack, and a rule that a second
  factor is not zero, gave 19% fewer nodes and 2% less time and were not installed. **Estimate, rough:** by the sampled
  estimate (good to a factor of 3) and the mean rate so far (26,000 leaves a second) class 619 takes about 9 hours in
  all, and more if the costly stretches are long; the two point searches (4 to 5 hours, 2 to 12) start by themselves
  after it.

- **<3,3,4> SIX MORE PLANES AT 25 (673 AND 660, 668, 657, 687 AND 686: 14 OF THE 18 OF THE POINT SEARCHES), THE POINT
  SEARCH 1.8 TO 2 TIMES AS FAST AGAIN, THE QUEUE ENDS AFTER CLASS 685, AND FOR CLASS 619 A RULE FOR EQUAL FIRST
  FACTORS IN THE COMPLETION SEARCH (2026-12-23, midday to night; on Greg's "Let's to the point-search speed work." of
  12:36 and his "yes" of 11:53 to the question "Should the queue stop after class 685 so that the point searches start
  with the 18 planes raised by then?"; committed on his "yes to both" of 22:22).** **The raises** (queue q3, no leaf
  with a completion, none over the time limit; `runs/gate/plane_raises_q3.txt`): class 673 (10:37 to 15:52, 5.26 h;
  5,286 jobs, 28,370,240,935 nodes, 1,957,272,346 leaves; class 660 with it by the transposition), class 668 (0.79 h;
  2,942 jobs, 4,531,290,168 nodes, 266,866,862 leaves), class 657 (0.71 h; 2,201 jobs, 3,700,402,373 nodes,
  247,055,483 leaves) and class 687 (17:30 to 22:00, 4.51 h; 4,425 jobs, 26,393,275,179 nodes, 1,702,149,209 leaves;
  class 686 with it). The size indicator (nodes at L = 23 times 101,900, twice for a class that is not equal to its
  transpose) was 25% and 28% high on 673 and 687 (3.55e10 for 2.84e10 nodes, 3.37e10 for 2.64e10). **The point search,
  second round** (`lp/lineenum9vrf.cc`, `run_plane4.sh`, `lp/mk_m4f.py`; `runs/gate/point_speed_2026-12-23.txt`, part
  7): a warm LP looks first at a ring of the 1,024 rows that entered LPs at its depth last (`HOTX`: 33,642 passes over
  all rows where there were 177,112; a node is still kept only after a pass over all rows that finds nothing), the
  lookahead reads the 256 rows of the two largest kinds (`--look 8`: 0.5% more nodes, 23% less time), and the counts
  of the rows are bit planes (`PLANEX=1`: five words of binary digits for 64 rows; the same search). Whole jobs of the
  real searches with the 18 planes: four of point 707, 152.5e9 to 83.7e9 cycles (1.82 times as fast); two of point
  708, 192.5e9 to 94.8e9 (2.03); the whole point 707 at L = 25, 355 to 232 CPU-seconds, the one leaf. Gates: with the
  new parts off the build has the nodes, leaves and LP counts of every job of commit e0ffe1e on three job sets, the
  final settings have its leaf lines, a build with `-DCHECKCNT` and `-DCHECKNEED` has no mismatch, the one-word builds
  equal the builds of the queue on three plane benchmarks. A gate script passed one check on stale files of its first
  run; it now starts clean and takes only fresh runs. **The queue ends after class 685:** the twelve small raises
  (about 19 hours) do not run, since with the 18 planes alone the estimates of 2026-12-22 give point searches 1.2 and
  1.8 times as large. `stop_queue_after.sh`, `start_points_after.sh` and `start_queue_after.sh` (new) chain the
  queues: when the plane raises of the list all say "RAISED to 25", the point searches 707 and 708 start at L = 26
  from tools frozen before (`runs/gate/point_start_tests_2026-12-23.txt`: fake queues, point 707 at L = 25 through the
  queue, a dry run at L = 26 with the 2,213 jobs of the estimate, a hard stop and a resume). **Class 619** started at
  16:40 and was stopped by hand at 16:46 (reported to Greg; reversible): `leafcheck` fell from 37,000 to under 1,000
  leaves a second and held the search. Its costly leaves have a first factor 3 or 4 times (label cap 4): 500 to 2,700
  nodes of the completion search a leaf, below the two levels of the GPU; about 91 CPU-hours of leaf checks by a
  sampled estimate. **The rule** (`ccore.rs` `set_gauge`, `--gauge` of `csolve`, `leafcheck` and `exp/oneleaf`): the k
  terms with one first factor enter the equations only through M = sum b_i c_i^T; when no decomposition with fewer
  terms than the leaf exists (a raise from the proved bound), M has rank k, the pairs with this M are the (B G, C
  G^-T) with G in GL_k, and the search keeps the one whose b_i are the reduced echelon basis of their span in the
  order of the terms (one of 3, 28, 840 for k = 2, 3, 4, where Tomar's order keeps one of k!). `run_plane4.sh` sets it
  only for a raise from the seeded bound; the point searches run without it. **The early test:** a node first updates
  the functionals of the term that had no candidate at the last dead node of its depth and tests that term (the same
  tree). **A correction:** the list of candidate pairs read tables of 64 entries with all tight functionals of a term
  and stopped with an index error at more than 64; no plane raise can meet it (32 functionals a term), a line class
  does (706) and a point search could have. Measured on leaves of class 619: 3,165,234 to 965,743 nodes and 36.1 to
  8.6 s on the costliest sample, 2.2 times on the middle one, through `leafcheck` with the GPU 57.8 to 17.4
  CPU-seconds on 42,784 leaves. Gates (`runs/gate/gauge_rule_2026-12-23.txt`): without the rule every leaf has the
  verdict and node count of the committed `csolve` (22,499 leaves with and without `--pairsym`, 12,000 of class 619);
  with it all are refuted; of 1,000 leaves with a known completion none is refuted (629 completed, 371 over 10 s);
  `exp/planted_gauge.py` (new): 1,500 targets with a planted decomposition, the rule finds it in all;
  `exp/count_gauge.py` (new): on 538 small targets the number of completions without the rule equals the number with
  it times the product of |GL_k| / k! in every instance; `exp/oneleaf` has the node counts of `csolve`; the GPU test
  has no dead node that the CPU keeps; `test_plane4.sh` passes with a case for the rule; both frozen tool sets give
  known results. Tried and not kept: a test of all children that share a factor (2% of the dead children). **The chain
  now:** q3 runs class 678 since 22:00, then 685; then class 619 from its first job with the rule and 12 `leafcheck`
  threads (queue q4), then the point searches with 12 checker threads on the CPU (the frozen point checker has the
  counts of the point benchmark with 12 threads, and `exp/oneleaf` has the node count of `csolve`, 52,249,798, on the
  slowest point leaf met so far, in 193 s on 4 threads). Estimates: class 619 8 to 12 hours, the point searches 4 to 5
  hours with their leaf checks (2 to 12). **If class 619 fails** (its rank is 24 or 25): point 708 hardly changes
  without it, point 707 comes out 5 to 50 times as large; on Greg's "yes" of 22:22 the point search of class 708 then
  starts with the other 17 planes and a size estimate of point 707 runs beside it, and the decision on point 707 is
  his.

- **<3,3,4> FOUR MORE PLANE RAISES (679, 659, 682, 680), A LEAF OVER THE TIME LIMIT DECIDED APART, A PLANE SEARCH WITH
  A THIRD LESS CPU TIME, AND A POINT SEARCH 1.9 TIMES AS FAST (2026-12-22 evening to 2026-12-23 morning; on Greg's
  "I'll be back in the morning. Do anything you can to speed up the run overnight." of 23:15; committed on his "Yes,
  please commit and push" of 2026-12-23 11:35).** **Class 679 is raised to 25** (queue q1, 20:44 to 00:21, 3.61 h):
  4,823 jobs, 13,817,089,070 nodes, 1,009,044,933 leaves, 680,059,353 refuted at the root, 328,985,579 by the
  completion search, and one leaf over the time limit of 3,600 s, so the queue's result line says "open".
  `exp/oneleaf.rs` (new: the completion search of one leaf over threads, pieces handed out below expanded nodes, a
  record of finished subtrees for a restart) finds no completion with 295,821,272 nodes in 1,473 s on 4 threads, and
  the queue's own frozen `leafcheck` on the CPU alone gives the same verdict with the same node count
  (`runs/gate/open_leaf_c679.txt`). **Class 659** (queue q2, the same tools, 00:21 to 01:37, 1.26 h): 4,364 jobs,
  5,549,515,174 nodes, 332,847,553 leaves, none with a completion. **The plane search** (`lp/lineenum9vrf.cc`,
  `lp/packlp_warm.h`; `runs/gate/search_speed_2026-12-23.txt`): seven changes that keep the nodes and leaves of every
  job (the needs of the lookahead from the parent's in one pass, slack bytes and `post` in blocks of 16 rows with no
  branch on the data, the last open slot without a lookahead or an LP, a fast recount of a leaf, counts of all rows
  as bytes with a label's rows as a 0/1 vector, the ratio test of the dual simplex without a branch on the data), and
  the LP bound to depth L - 4 (`LPBACK` of `run_plane4.sh`: 1 to 2% more nodes, the same leaves): 31 to 43% fewer
  CPU cycles on deep sub-jobs of class 683. `switch_queue.sh` (new) starts a new queue when the running one ends at
  a stop mark: q3 runs with the new tools since 01:37. **Class 682** (q3, 01:37 to 07:58, 6.34 h): 3,567 jobs under
  the group of order 4, 37,424,172,199 nodes, 2,300,065,290 leaves, none with a completion, none over the limit,
  78.3 CPU-hours and 4.4 GPU-hours. *Measured gain:* 5.60 µs of search CPU a node (7.91 to 8.37 with the tools of
  q1: 31% less), 610 s of wall time for 1e9 nodes (711 to 942: 14% less than class 677, 25% less than the mean of the
  four). The GPU is now the limit in the jobs with most leaves: busy 70% of the raise (41 to 61% before), and in the
  last job the search ran on about 6 of its 12 threads. **Class 680** (q3, 07:58 to 10:37, 2.66 h): 3,260 jobs,
  15,599,000,440 nodes, 1,219,299,292 leaves, none with a completion, none over the limit, 31.3 CPU-hours and 1.9
  GPU-hours (5.26 µs a node, 614 s for 1e9 nodes). Records: `runs/gate/plane_raises_q1.txt`, `_q2.txt`, `_q3.txt`.
  **A better size indicator:** the nodes of the complete search at L = 23 times about 101,900 (72,100 to 152,600 on
  six raises; twice for a class that is not equal to its transpose) give the nodes of the raise at L = 24; the nodes
  at depth 5 were off by a factor of up to 5. By it the other 19 raises have about 3.6e11 nodes, about 61 hours
  (43 to 92): the seven up to class 685 about 42 hours (class 619 alone about 1.2e11 nodes; its sampled estimate of
  the evening gave 5.0e10, `runs/est/est_strat_planes_2026-12-22.txt`), the twelve small ones after it about 19.
  **What-if estimates of the evening** (`runs/est/whatif_points_2026-12-22.txt`, nothing proved): without class 619
  point 707 comes out 5 to 50 times as large, so class 619 stays; with only the 18 planes of the first 13 raises the
  point searches come out 1.2 and 1.8 times as large as with all 34. **The point search**
  (`runs/gate/point_speed_2026-12-23.txt`; IPs of 255 labels and 416,943 rows): the separation pass by bit planes
  (`SEPT=1`: one bitmap a label over the rows, carry-save sums of the labels of the LP point by their weights and of
  twice the counts for 64 rows at a time, compared with twice the caps; the rows of the pass by rows in its order,
  so the same search), the lookahead in one pass for masks of four words (`WIDEX`; the same search), a child keeps
  the rows of its parent's LP with a slack of at most 0.1 (`WTAU`), the leaving row of the dual simplex by Devex
  weights (`WDEVEX=1`: 30% fewer pivots), 40 rows a round. On 33 jobs of point 707 at L = 26 with 17 planes one
  higher: 87.9e9 to 45.4e9 cycles (1.94 times as fast); on 56 jobs at L = 25: 302.0e9 to 161.2e9 (1.87); the whole
  search of point 707 at L = 25 (one leaf, raised to 26): 628 to 355 CPU-seconds. Gates: the new build with its new
  parts off, and each of the two exact parts on, has the nodes and leaves of every job and the LP counts of the old
  build; the final settings have its leaf lines; the builds of one word equal the builds of the queue on three plane
  benchmarks; `test_plane4.sh` and `lp/bench/m4f_tests.sh` pass. A plane IP runs as before (the Devex rule and the
  smaller `WTAU` gain nothing there). Tried and not kept: a list of live rows a node (the same search, no gain).
  **Where the route stands:** the planes 658 and 672, 677, 683, 679, 659, 682 and 680 are at 25 (8 of the 34); the
  queue q3 runs class 673, then 668 619 657 687 678 685 and the twelve small ones; then the two point searches at
  L = 26, sized at about 5 hours on 12 threads (within a factor of 3). Open with Greg: whether the queue stops after
  class 685 so that the point searches start with the 18 planes raised by then.

- **<3,3,4> THE PLANE RAISES IN A QUEUE: CLASS 677 IS RAISED TO 25; THE LOW PLANES AS SURVEYED; A CORRECTION OF
  run_plane4.sh (2026-12-22, day; the queue on Greg's word of 06:56, "start the plane raises one after another on 12
  threads, largest first (677, 683, 679, 659, 682, 680, 673, 668, 619, 657, 687, 678, 685, then the smaller ones)";
  committed on his "yes, commit and push" of 18:31).** **The queue.** `raise_queue.sh q1 12 677 683 ... 610` runs
  since 07:14 from a frozen copy of the tools: 25 raises at L = 24 for the 32 planes that are still open (18 classes
  equal to their transposes, 7 with a partner class). **Class 677 is raised to 25** (07:14 to 14:35, 7.36 h on 12
  search threads): 6,358 jobs under the group of order 2 (11,979 without the transposition), 37,243,696,582 nodes,
  2,181,875,885 leaves, 1,270,222,372 refuted at the root and the other 911,653,513 by the completion search
  (18,974,718,523 nodes; the GPU tested 16,758,728,474 nodes below the roots and found 16,449,137,664 dead), no
  completion, none over the time limit of 3,600 s; 99.1 CPU-hours (17.3 of them `leafcheck`) and 4.0 GPU-hours;
  `state.txt` has every job once and the sums of the result line (`runs/gate/plane_raises_q1.txt`, written by
  `exp/raise_record.sh`). The size indicator of the class is 1.66 (plane 658: 1); with the transposition it cost what
  plane 658 cost without it. Two of its jobs hold 41% of the nodes and 49% of the leaves. At this cost for a unit of
  the indicator, and 1.64 times that for a class with a partner, the other 24 raises take about 42 hours more
  (rough: the indicator counts nodes at depth 5). Class 683 runs since 14:35 (at 18:32: 4,982 of 4,987 jobs done,
  1.34e9 leaves checked, none with a completion).
  **The low planes** (`runs/est/low_planes_2026-12-22.txt`, the survey as it ended at 13:15; its part 2 ran on one
  search thread and one checker thread at background priority beside the queue). Of the 38 classes up to
  transposition with bounds below 24 in Tomar's table: 15 are at 24 (from 22); 8 are at 23 with the raise to 24 not
  finished (609, 617, 622, 623, 626, 628, 629, 649); 596 is at 23 with no try at L = 23; 595, 620 and 627 are at 22
  (from 21); 600 is at its bound 22 with the raise not finished; 597 (L = 21) and 632 (L = 23) have leaves over the
  time limit; 7 had no try (594, 598, 599, 607, 612, 676, 688). No raise that did not finish has a leaf with a
  completion: they are open, not failed. **Class 621 has rank exactly 22**: seven leaves of length 22 have a
  completion, `exp/check_ub.py` multiplies each of them out and finds T mod S, and a file with one term changed fails
  (`runs/ub/ub_c621_r22.txt` is the first of the seven). What these bounds give the point searches is not measured
  again.
  **A correction of run_plane4.sh** (`runs/gate/late_checker_tests.txt`). Two short raises of the survey gave no
  result line (class 620 at L = 21, class 596 at L = 22). The script keeps the pipe between the search and
  `leafcheck` open while the search runs and closes it after the search; `leafcheck` opened the pipe by its name.
  Both searches took a second, and `leafcheck`, slow at background priority beside a full load, opened the pipe after
  the script had closed it: the lines in the pipe were gone, and `leafcheck` waited for a writer without end. A run
  in that state has no result line and no state line, so no verdict was wrong, and a search of hours cannot meet it.
  The script now opens the reading end before either program starts and passes it to `leafcheck` as its standard
  input. Tests: with a checker that starts 10 s late, the script of 08db94f gives no result on either raise within
  60 s, and the corrected script gives both (620 raised to 22 with 624: the search has no job; 596 raised to 23 with
  603: 20 jobs, 1 leaf, refuted at the root); `test_plane4.sh` has this as its case 5 and takes the time limit of
  its searches from TSECS; the record has its runs with the corrected script, one of them cut short by the limit of
  600 s at background priority beside the full load. The queue keeps its frozen copy of the script of 08db94f; a
  queue that is started under a new name copies the corrected one.
  **Where the route stands.** Raised to 25: the planes 658, 672 and 677. Running: the other 24 raises of the queue,
  for 31 planes. Then the two point searches at L = 26 with the bounds that are proved by then.

- **<3,3,4> PLANE 658 IS RAISED, THE TRANSPOSITION, AND THE POINT SEARCH (2026-12-22, night; follow-up work after
  the commit 2a8ae6b under Greg's direction of 2026-12-20 "Let's try making our tools faster first"; committed on
  his "commit this work to the main branch and push it to GitHub, and then start the plane raises one
  after another on 12 threads, largest first" of 2026-12-22 06:56).** **Plane 658 is raised to 25.** The first full raise ended at 04:13: 8,768 jobs,
  3.68e10 nodes, 2,068,983,806 leaves, 1,477,667,064 refuted at the root, the other 591,316,742 refuted by the
  completion search, no completion, none over the time limit. Two programs gave every leaf its verdict with equal
  counts: `leafroot` and `csolve --pairsym` on the leaf file (12.1 h on 12 threads, about 145 thread-hours) and
  `leafcheck` with the GPU on the same file (6.23 h on 4 threads, about 17 CPU-hours and 3.31 GPU-hours); the nodes of
  the completion search below the roots are 15,642,022,588 in both (`runs/gate/leafcheck_full_c658.txt`). The raise
  uses no other raise of ours: the IP of a plane has only rows of dimension 4 and more, where Tomar's table is
  `seeded334.tsv`, and it is the same file with and without the list of his raised lines and planes.
  **The transposition.** Tomar's paper names (a, b, c) -> (a^T, c^T, b^T) as a symmetry of T that his route does not
  use. His 710 classes are orbits of G0; with the transposition they are 282 classes equal to their transposes and
  214 pairs. So (1) a raise of a class raises the class of its transposes: plane 672 is raised with 658, and of the
  17 planes with most rows in the point searches 14 raises give 18 planes (pairs 658/672, 660/673, 686/687, and 684
  comes with 685); (2) a class equal to its transpose (10 of the 14, and both points) is searched under a group of
  twice the order: `iptr.py` adds t(a) = P a^T Q to the group of an IP after it has checked that t keeps every row
  with its cap, and `run_plane4.sh` applies it (`TR=1`). Gates (`runs/gate/transposition_tests.txt`): explicit
  decompositions transposed term by term and multiplied out, with a control that fails (`exp/tr_test.py`); the two
  classes of a pair have the same number of leaves in our earlier complete searches at L = 23; for the ten planes at
  L = 23 the leaves under the larger group, with their transposes, are the leaves under the stabilizer in G0, orbit
  by orbit (`exp/tr_planes23.sh`, `exp/trcheck.py`; 1.2 to 1.9 times fewer nodes); Tomar's point search (707 at
  L = 25) under the group of order 192: 574 jobs for 942, 528,379 nodes for 1,133,706, and the same single leaf.
  By the nodes at depth 5 the plane raises that are left fall from 10.1 units (plane 658 = 1) to about 5 for the 18
  planes, about 6 for all 34 planes that can be raised.
  **The point search.** `lp/lineenum9vrf4` (the same source with masks of four words) and `run_plane4.sh` with
  `ASSUME` run a point search through the pipe; the gate is point 707 at L = 25 with Tomar's table (one leaf, his).
  A profile with timers: the separation pass over the 416,943 rows takes most of a node's 1.2 ms. `State::sepScan`
  is now one routine for both LPs with a second bound in halves (86% of the exact row sums go away, the rows found
  are the same; on for every search, the plane benchmark has the counts of the build before) and, for point IPs, an
  early stop of the pass in a warm LP after 20 violated rows (`SEPSTOP=20 --lpadd 20`; other rows enter the LPs, the
  leaves are the same). Point 707 at L = 25: 2,139 CPU-seconds before, 1,027 with the transposition, 628 with both
  (`runs/gate/sepscan_tests.txt`; `lp/bench/m4f_tests.sh` and `test_plane4.sh` pass with the new builds).
  **Point leaves** are easy on average with a heavy tail: of 13,261 hard leaves of a sample 13,260 are refuted in 116
  CPU-seconds, and one needs 52,249,798 nodes and 817 s (refuted).
  **The size of the last step (what-if runs, nothing proved; `runs/est/whatif_points_2026-12-22.txt`).** With
  the 34 planes that can be raised taken one higher and the groups with the transposition: an estimate by sampled
  sub-jobs (`exp/est_strat.py`; it errs low, 2.7 times on plane 658) gives about 4e8 nodes for point 707 and 2e8 for
  point 708, a few hundred CPU-hours for both. Point 707 has many leaves (300,713 met in 34 minutes, 9.3 ms a hard
  leaf, one in 26,500 needs minutes), point 708 none in 5,000 sampled sub-jobs. Almost all leaves of point 707 lie in
  one job: four terms in a plane of class 595, whose bound in Tomar's table is 21. 57 plane classes have bounds below
  24 there; `run_plane4.sh 595 21` raises class 595 to 22 in 4 seconds, and a survey in progress
  (`runs/est/low_planes_2026-12-22.txt`) has 15 of them from 22 to 23 and 10 on to 24 within seconds to minutes
  each. For point 707 these bounds change little so far (4% of the exact first level of the estimate), and without
  the 34 planes at 25 the point search is far larger: the raises of the 34 planes stay necessary.
  **Next:** the plane raises one after another (`raise_queue.sh`: frozen tools, a log line per raise), largest
  first: 677 683 679 659 682 680 673 668 619 657 687 678 685, then 681 654 613 669 665 667 662 655 661 664 671 610.
  **Also in this commit** (from 2026-12-21 night, see the README section "After the first full check"): wide leaves
  on the GPU (`leafcheck --alivemax`), `lp/mk_m4f.py` and `lp/lineenum9m4f` for the 13 planes with a label cap of 4,
  the sizes of the planes (`runs/est/plane_sizes.txt`), two negative results (label orders, dead subtrees),
  `leafcheck` prints its CPU time and passes on a block of leaves after two seconds, `run_plane4.sh` records the
  CPU time of a run.

- **<3,3,4> THE LEAF CHECKS DURING THE SEARCH, WITH THE GPU (2026-12-21 evening, on Greg's "Yes, build the leaf
  checks into the search with the GPU" of 18:06; committed on his "yes, commit and push" of 21:25).** The first full
  raise of a plane (658) kept 2.07 billion leaves in a file of 169 GB and checks them after the search in two passes
  (leafroot 12 CPU-hours; csolve about 100, 47% done at this commit). Now the search writes its leaves into a pipe and
  `leafcheck` (`matmul/r334/leafcheck.rs`) checks them while the search runs: the root node on the CPU, the children
  of the root in batches on the GPU, the children that are not dead expanded on the CPU, their children on the GPU,
  the rest by the depth-first search on the CPU. `lcgpu.rs` is the Metal kernel: one node per GPU thread, the test
  "some unassigned term has no candidate pair" (98% of the nodes below a root end there), answers dead, not dead or
  not decided; only "dead" ends a node, so only a wrong "dead" could lose a completion. `ccore.rs` is the completion
  search of `csolve.rs`, shared by both programs, with the same tree in less than half the CPU time: a profile showed
  that about half of the time went to one loop of the root (4,095 second factors by a Gray code where only the 15
  orbit-minimal ones can pass); the root now goes over the 15 with tables of the class, a node tests every term for
  one candidate before it counts, and one solver per thread serves every leaf. With `STATEMARK=1` the search
  (`lp/lineenum9vrf.cc`) writes a finished job's state line into the leaf output, and `leafcheck` puts it in
  `state.txt` only when every leaf before it has its verdict, so a stopped run resumes from the state file alone and
  no leaf file is kept. `run_plane4.sh` runs both from copies in the run's folder; `test_plane4.sh` is its test.
  **Gates, all on the final build** (`runs/gate/leafcheck_tests.txt`): node counts of every leaf equal on the 22,499
  hard leaves of the 100,000-leaf sample (30,005,948 without `--pairsym`, equal to tsolve334; 478,624 with it) and
  on the 134,385 hard leaves of the sample of the full raise (2,683,258); GPU against CPU on 1,909,476 children and
  632,780 grandchildren: no "dead" where the CPU has none, 105 not decided; the sample of 509,389 leaves with and
  without the GPU: 375,004 refuted at the root, 134,385 passed on, 3,058,262 nodes, as leafroot and csolve before;
  the 60 benchmark jobs through the pipe: 78,165 leaves, 76,556 / 1,609 / 88,547 nodes, as the file pipeline, and
  after a killed search, a killed checker and a clean stop every job is recorded once; 14 leaf-rich jobs (3,306,676
  leaves): 6,565,095 nodes, as the file pipeline; 200 leaves of class 610 with a completion: none refuted. **Times**
  (the machine also ran the csolve pass of plane 658 on 12 threads): on the 3.3 million leaves, back to back on 4
  threads, 163.2 CPU-seconds before, 45.0 on the CPU alone, 16.5 with the GPU (plus 5.6 s of GPU time); the GPU
  tests 0.9 million nodes a second at the first level and 2.0 to 2.4 million at the second, one CPU thread 60,000 to
  100,000. **Found on the way:** on leaves with a completion the first GPU path expanded every live child and the
  system killed it for memory (231 million queued nodes on 200 leaves); now a leaf with more than 256 live children,
  and a node with more children than a batch, go to the depth-first CPU search. **A correction:** two status notes
  said the root took 70% of a hard leaf's time; by the measured times (74.0 to about 35 CPU-seconds) it was about
  half. **Estimate, not measured on a full plane:** a plane like 658 in one pass of 7 to 8 hours (search 80
  CPU-hours, checks 12 CPU-hours and 4 GPU-hours) where the three passes take 16 to 17. **Running at this commit:**
  `leafcheck --gpu` on the whole leaf file of plane 658 as a full-scale check (4 threads and the GPU, started 19:31,
  870 million leaves at 21:26, no completion, 21 microseconds of CPU a leaf) and the csolve pass of the first raise.
  Open: the verdict on plane 658 from both, a full raise of another plane with `run_plane4.sh`.

- **<3,3,4> PLANE 658 IN FULL, FOUR PLANES THAT CANNOT BE RAISED, ABOUT 17 PLANES NEEDED (2026-12-21, beside the
  running raise of plane 658; committed on Greg's "Yes commit the lock fix, the two new tools and a README section with
  today's findings to the main branch and push them to GitHub" of 15:02).** The raise of plane 658 (L = 24) is far
  larger than its estimates: at 15:10, 8,766 of 8,768 jobs done with 3.06e10 nodes and 1.52 billion leaves (about 320
  million more from the two jobs left); the estimates were means over finished jobs, and 10 jobs hold 53% of the nodes
  (the 20 jobs with three distinct labels among the six smallest hold 70% of the nodes and 83% of the leaves; random
  dives all end by depth 9). The lock of the leaf file cost 23% of the thread time of the running search:
  `lp/lineenum9vrf.cc` now has a leaf buffer per thread (`LEAFBUF`, written at the end of every job before its state
  line; checks in `lp/bench/leafbuf_tests.txt`, with hard stops by `lp/bench/kill_test.sh`). Two ideas closed by
  measurement: the root step of the completion search refutes no node of the profile search before depth 21
  (`exp/prefix_root.rs`: 0.4% of 509,389 sample leaves two levels early), and raising smaller classes first cuts the
  leaves 3 to 5 times at best. T mod U is the tensor of the matrix space U^perp tensor the 4x4 unit matrix (four copies
  with a shared first factor), so rank <= 4m (`exp/ub_classes.py`, `runs/ub/ub_classes.tsv`: no bound of his table
  exceeds 4m; equal for 174 classes); not tight (class 20: 18, 4m = 20). A walk in the flip graph (`exp/flipub.rs`,
  every result multiplied out, checked again by `exp/check_ub.py`) finds decompositions with 24 terms for the planes
  618, 663, 666 and 670 (bound 24: rank exactly 24, they cannot be raised) and for 632 and 636 (bound 23), 25 for 613,
  619 and 665, 26 for plane 658 and 20 more, 27 for 10 (`runs/ub`). What-if point searches at L = 26
  (`runs/est/whatif_planes.txt`): the planes that cannot be raised are not needed, and the 17 planes with most rows
  give most of the effect of all 40 (nodes at depth 5: 4.1e5 and 2.8e5 against 1.2e5 and 1.1e5; none raised: 1.7e7
  and 1.5e7). A plane like 658 costs 150 to 180 CPU-hours with the present tools (search 70 to 100, leaf checks 80):
  17 planes 9 to 11 days on this machine. Open: the verdict on plane 658, sizes of the other planes, the leaf checks
  at the time of the search and on the GPU.
- **<3,3,4> THE PLANE SEARCH 13.7 TIMES AS FAST AS WITH HIS OPTIONS, SAME LEAVES (2026-12-21 morning, on Greg's "yes,
  keep working on the LP solver speed"; committed on his "yes, commit and push the new search modes" of 09:38).** Most nodes of the plane search are dead ends,
  and most LPs are for dead ends. Three switches of `lp/lineenum9vrf.cc`: `FREEX=1` (a child whose parent's LP point
  has a unit on its label and nothing below is kept without an LP: 72% of the LPs that kept a node), `SKIPX=2` (the dual
  that ends a child is checked at the parent's state for all later children: half the nodes), `WARMX=1 WXI=1e-8`
  (`lp/packlp_warm.h`: a child's LP starts from its parent's final dictionary and stops below the number of open slots;
  a perturbation of the zero reduced costs brought 34 dual pivots a call down to 13.5). Then, from a profile by line:
  the label part of a kept dual computed once, the leaving row with NEON, the lookahead without its sort, the scan
  filter. On the 60 jobs of plane 658: 78 CPU-seconds (the commit of the morning) to 26, against 359 with the options
  of his table searches; his 78,165 leaves in every run. Checks: 14 leaf-rich jobs of the raise have the recorded leaf
  counts and the same leaf lines (4,515,614); a self-checking build; random chains against cold solves; the build
  without flags is his search node for node. THE RAISE OF PLANE 658 was restarted at 08:35 with these modes and work
  sharing (`--donate 12`): the search of 2026-12-20 ran every job on one thread, and its unfinished giant jobs held
  614 million leaves; 7,740 finished jobs (407 million leaves) are kept.
- **<3,3,4> THE PLANE SEARCH 4.6 TIMES AS FAST, SAME LEAVES (2026-12-21, on Greg's "Yes, commit and push the speed work
  (the lp folder's sources and tests, the two raise scripts, the leaf filter and a README section)").** The LP solver,
  not the lookahead, takes most of the time of his plane search (67%; lookahead 14%). In matmul/r334/lp:
  `lineenum9vrf.cc`, a modified copy of his `lineenum9vr.cc` (Apache-2.0, header lists the changes), with
  `packlp_fast.h` (his `PackLP` by columns: the same pivots and results on 10,696 dumped node LPs, 1.8x), a lookahead by
  popcounts, and `INHTAU=0.5` (a child inherits only the rows of slack <= 0.5 at its parent's optimum). On 60 jobs of
  plane 658: 359 CPU-seconds with the options of his table searches, 227 with his `--inherit 1 --lpadd 10`, 78 with all
  changes; 78,165 leaves in every run, equal to his. Dropped: warm starts between rounds (slower), a dual simplex from
  the upper bounds (more pivots), popcounts in the separation (slower). A clean stop (`DRAINFILE`, `DRAINAFTER`),
  `exp/keep_done_leaves.cc` (the leaves of finished jobs, checked against the state file), `run_plane3.sh` (the fast
  build, the clean stop, a resume only with the recorded job list), `run_plane2.sh`, `leafroot --raw` and csolve in
  batches. NOTICE names his third work and the derived files. The raise of plane 658 is still running (1.5e10 nodes
  estimated, 887 million leaves at 76% of the jobs); its result comes later.
- **<3,3,4> COMPLETION, STEP 2: THE SYMMETRY OF THE PAIRS (b, c) UNDER GL4 CUTS THE HARD LEAVES 63
  TIMES (2026-12-20, 18:20 to 19:45; matmul_f2 session)**: the trees of the hard leaves are shallow and
  wide (depth at most 2 on the 1,125-leaf profile set), and most root pairs keep a GL4 stabilizer of 4
  to 31 elements, which his search uses only for b at the root. csolve --pairsym keeps a candidate pair
  of the branching term only when it is the smallest of its orbit under the elements of GL4 that fix
  every assigned pair (only for a term whose coset occurs once, with no group of equal cosets partly
  assigned). On the 22,499 hard leaves of class 658: all refuted, 478,624 nodes instead of 30,005,948,
  14 CPU-seconds instead of 265 (his: 4,096); with leafroot first 0.15 ms a leaf instead of his 41.
  SOUNDNESS TEST (exp/gen_sat.py: 1,000 leaves with a completion from the schoolbook algorithm moved
  into five classes and scrambled by flips, each checked): no leaf refuted in either mode, none lost,
  33 more completed with the rule within 60 s. Without the option csolve is still his search node for
  node. Greg (20:09): "yes commit step 2 ... to the main branch and push it, then start the full raise
  of plane 658 and the linear-program work": COMMITTED AND PUSHED.

- **THE <3,3,4> COMPLETION SEARCH IN RUST: TOMAR'S TREE, 15 TIMES AS FAST ON THE HARD LEAVES
  (2026-12-20, 17:20 to 18:20; matmul_f2 session)**: Greg (17:20): "Yes start here with step 1, the
  profile of his solver on the hard leaves and then the faithful Rust port". The profile of his
  tsolve334: 92% of its time counts candidate pairs (lists of all b of every term at every node).
  matmul/r334/csolve.rs keeps his tree (the branching term, the candidate rules, the order of equal
  first factors); its counts run by a Gray code with XOR updates and stop at his cap, the information
  of a functional is computed again only when the last assignment changed it, and his after-step rank
  check is skipped (Lemma 6.1; it never failed on any node of 1,125 leaves). GATE: on all 22,499 hard
  leaves of the 100,000-leaf sample of class 658 (30,005,948 nodes, the 5 slow ones included) every
  verdict and node count equal his; 265 CPU-seconds against 4,096 (15.4x); the slowest leaf 30 s
  against 1,180 s. With leafroot first a leaf costs 2.7 ms instead of 41: the leaf work of class 658
  drops to 15 to 75 CPU-hours. Greg (18:19): "yes commit the Rust solver and the README update to the
  main branch and push them, and then start step 2 here": COMMITTED AND PUSHED.

- **THE <3,3,4> PILOT: RANK >= 28 OVER F2 BY TOMAR'S ROUTE IS OUT OF REACH IN SEVEN DAYS ON THIS
  MACHINE (2026-12-20, 13:20 to 15:15; matmul_f2 session)**: Greg (13:20): "yes, download it and start
  the pilot" (Tomar's B334-search.zip, 0.5 MB, its checksum equal to the release's; kept outside the
  repository). 28 needs his two point searches at L = 26. With today's class table they are about
  1,000 times wider at depth 5 than at L = 25; with the bounds of the 40 plane classes of bound 23 and
  24 one higher (what-if), they look like his L = 25 searches, and other raises do nothing. The 40
  plane raises: in one minute each on 12 threads they wrote 11.2 million leaves, 20% of which pass the
  root step of his completion search; at 41 ms a leaf (class 658, his tsolve334) that is about 3
  CPU-hours of leaf work per plane per minute of search, thousands to tens of thousands of CPU-hours in
  all, against about 2,200 in a week. Tools checked against his programs (matmul/r334): ip334 (the
  point IPs; rows and bounds of every class equal his table), leafq.py (his leaf questions byte for
  byte), leafroot (the root step of tsolve334, 10 us a leaf, the same verdicts on 100,000 leaves), and
  ipenum on <3,3,4> (his single leaf of the span(v2) search). 28 would be new: the best known bounds
  over F2 are 27 (Tomar) and 29. Greg (17:02): "yes commit and push": COMMITTED AND PUSHED.

- **THE PAPER: THE RESULT OF THE ONE VERIFIED CALL, THE HOURS ON THE
  MACHINE, AND TABLE 3 BY FIELD AND BY CHECK (2026-12-20, 12:14 to
  13:26; the session forked from the matmul_f2 session)**:
  doc/verus_rank23.tex and README.md. (1) Greg (12:14): "The long run
  finished, can you update the paper with the results." Every red mark
  filled from the record of 07b829b: 444.2 CPU-hours, 38.2 hours on the
  machine (the ladder 16.4, the boxes 21.7), 17.5 GB, end 2026-12-20
  11:06, reference [1] cites 07b829b; the long jobs cost about 4.3
  hours, not 7; the leaves, check values and kernel counts of the 88 IPs
  and the 29 boxes equal the earlier records (checked again here); Verus
  timed again on the idle machine, because the first pass overlapped the
  parent's check: 1,182 verified, 11.9 to 12.3 s and 59 to 61
  CPU-seconds in each build; Figure 8 gets a bar "One verified call:
  444.2"; the macro of the red marks removed. (2) Greg: a figure of the
  wall time with the parallelism of the M4 Pro: new Figure 9 in Section
  7.5, the hours and the mean busy cores; measured: the route on the CPU
  alone 33.6 h (13.5 cores), with the GPU 19.8 h, the one verified call
  38.2 h (11.6 cores); estimates of the parent session: with the driver
  fix about 34 h, the GPU for part 0 after the ladder about 19.5 h,
  beside the ladder about 15.5 to 16 h (part 0 then not verified; the
  ladder's 151 CPU-hours is the parent's estimate). (3) Greg: did Tomar
  compute the IP files with Lean checks, and at what cost? His programs
  made them and his Lean proofs check them; the packages.tsv.zst of his
  kernel-only proof gives 529,503.8 CPU-hours, 46,969.0 of them for the
  point and the 21 large classes (classes 44,296.0, their leaf packages
  218.9, the point 2,454.2): new paragraph "His proof in the Lean
  kernel", beside our 158.7 for the same 22 IPs. (4) Greg: are the
  bounds of Table 3 all for F2? The 7 for <2,2,2> cited Winograd, whose
  proof is over Q (Wang, arXiv 2603.07280); Hopcroft and Kerr proved it
  over F2: cited now in Table 3 and Section 5.1. (5) Greg asked about
  Tomar's 4x4 paper (hexagon 2611.00372v2): its 27, 31 and 35 are
  checked in Lean 4; Wu and Peng's 32 and 39 (hexagon 2612.00461v1) are
  a counting proof on paper with Python and C++ checks and no proof
  assistant: Table 3 and the README show both ("32 [9], 31 [7]", "39
  [9], 35 [7]"), and the caption says how each bound is checked. Build:
  45 pages, xdvipdfmx, no overfull line, no undefined reference; the STE
  check flags nothing new. Greg (13:27): "Yes commit and push".
- **STAGE R6 DONE: THE RANK BOUND IN ONE VERIFIED CALL, PROVED
  (2026-12-20, 11:06 to 12:40; matmul_f2 session)**: the long run of
  rank_prove (verus_ckern/runs/r6, 14 threads at nice 10, from
  2026-12-18 20:53:54 to 2026-12-20 11:06:02) returned PROVED with no
  claims: with the bounds of Rudich and Rousseau and Tomar's Corollary
  4.6 as premises, <3,3,3> over F2 has no decomposition with 22 terms
  or fewer. 137,528 s on the machine (38.2 hours), 444.2 CPU-hours,
  17.5 GB at the peak; the ladder (88 raises, 23 steps of monotonicity)
  59,200 s, the 29 boxes 78,196 s. Every count equals its record
  (runs/r6/compare_records.txt): the 88 raises those of the step-3
  queue and of the runs through the entry point, the 29 boxes those of
  stage R5 (2,897,115,476 leaves). The long jobs of the old driver cost
  about 4.3 hours, not the 7 of the estimate. Greg (12:13): "yes commit
  the run's records to the main branch and push them to GitHub":
  COMMITTED AND PUSHED, with the README section "The result of the long
  run" and the status of R6 in PLAN_reduction.md.

- **THE PAPER: SECTION 2 ON GREG'S QUESTIONS, TWO FIGURES, <3,3,6>, AND
  STAGE R6 WRITTEN AHEAD OF ITS RUN (2026-12-18, 21:53, to 2026-12-19,
  17:37; the session forked from the matmul_f2 session)**:
  doc/verus_rank23.tex and README.md. (1) Section 2.1: a sum over F2 is
  a choice of entries (over the rationals it has coefficients), and its
  value is a parity; "multiplication shape" names n x m x p, and "shape"
  stays for tensors, in the paper and the README; the tensor <n,m,p> as
  the set of triples (x_ij, y_jk, z_ik), with the 8 of <2,2,2>; "Orders
  and shapes": the row-major flattening vec, a = vec(A), b = vec(B), c =
  vec(C^T), the shapes nm, mp and pn, the r first factors as an nm x r
  matrix and why the searches fix them, equation (2) for the tensor
  product; the 9 bits of a factor and the target ts (a 9x9x9 tensor in
  81 rows) as flattenings. (2) Figure 1 adds the tensor of term 5 as a
  4x4x4 cube in four layers: its two 1s of <2,2,2> in blue, its six
  other 1s each cancelled by one other term (checked on Table 2). (3)
  Section 2.2: each search fixes its target; new Figure 2, the quotient
  by E = {0, x00+x11} on <2,2,2> and on term 5, with the two grids of E
  and the dimensions 4, 1 and 3. (4) <3,3,6> in Table 3, Section 8 and
  the README: 34 (Blaser 2003, for <n,m,n> over every field, as Wang
  quotes it) to 42 (Kauers and Moosbauer 2023, integer coefficients;
  Smirnov's 40 terms need 1/2); the tables by upper bound. (5) Greg
  (17:15): "let's write like it is finished successfully for now and
  revise later if the run results aren't what we are assuming": stage R6
  as if the long run of rank_prove ended with PROVED: the abstract,
  Table 1, Figure 3 with solid arrows, a chain of 18 statements with
  rank_prove as statement 0 and its contract as Listing 2 (41
  definitions in 218 lines; equal to the source token for token),
  main_theorem in the modules (322 lines; 28,077 lines, 1,182 items),
  Section 7.5 on the one call and the fault of the long-jobs hint,
  Sections 9.6 and 10; the programs without verification stay, as the
  gates and the cost baseline. RED MARKS wait for the record of the run:
  CPU-hours, hours on the machine, memory, end time, the commit of the
  record, and the Verus time of 1,182 items (to time on an idle
  machine); if the run does not return PROVED, or its leaves differ,
  these places change. Build: 44 pages, xdvipdfmx, no overfull line, no
  undefined reference; the STE check flags nothing new. Greg (22:37):
  "commit the paper and README changes and push".
- **R6 DRIVER: THE LONG JOBS BY THEIR ELEMENTS (2026-12-19, 07:31 to
  08:25; matmul_f2 session)**: Greg (07:31): "what is the status of the
  run?". The long run of stage R6 ran the long jobs of eight classes
  unsplit, each on one thread. The driver took the jobs over 300 s by
  their index in the route's job logs, and the verified search (since
  step 2 of the speed work) makes a shorter job list, so the indices
  named other jobs. Class 485 took 14,243 s (2026-12-15: 4,952 s). The
  long run loses about 7 hours and ends on 2026-12-20 between about
  13:00 and 19:00. Greg (07:44): "yes, fix the driver for later runs".
  THE FIX: verus_ckern/runs/r6/make_heavy.sh builds ipenum with an
  option that lists its jobs and writes the elements of the 229 long
  jobs (heavy_jobs.txt); the driver rank_v makes the job list of the
  verified search with the functions of the verified call and marks
  the jobs with these elements. TESTS (runs/r6/heavy_test.txt): all
  229 found; classes 303 and 472 raised with the counts of the long
  run, in 812 s and 784 s on half of the machine (the long run, alone:
  1,148 s and 855 s). The verified code did not change. The long run
  keeps its driver. Greg (10:17): "yes, commit and push": COMMITTED AND
  PUSHED.
- **STAGE R6: THE RANK BOUND IN ONE VERIFIED CALL (2026-12-18, 19:42 to
  21:10; matmul_f2 session)**: Greg (19:42): "yes, start stage R6 with a
  plan". THE PLAN (PLAN_reduction.md, "Stage R6: the plan") with a
  measurement on class 464: the sets of 512 elements cost 0.3% more
  CPU time, and the code of step 3 saves 5% there. Greg (20:22): "yes,
  build the verified call as planned". BUILT: src/main_theorem.rs,
  rank_prove, no precondition, six phases (the ladder from the bounds
  start; its 111 steps; the checks of the group, the closure classes,
  the points and the kept rows; the 29 boxes; the cover;
  theorem_main). Its contract: true ==> (RR on the class table that
  the driver read, the claims of a restart, and Tomar's Corollary 4.6
  ==> rank_ge_23); its second result: a run without claims. Verus
  1,182 verified, 0 errors, in each build; 12 negative controls
  rejected. The driver examples/rank_v.rs writes a record of the
  finished steps and boxes, and a restart goes on from it; the scripts
  of runs/r6. TESTS (runs/r6/tests.txt): a short run (5 steps, 4
  boxes) with the counts of the records and a failed cover check; its
  restart from the record; the 29 boxes claimed from the records of
  stage R5: PROVED WITH A CHECKPOINT; a stop by SIGKILL with a torn
  line and the restart (restart_test.sh); a record of other inputs
  refused. THE LONG RUN started 20:53 (14 threads at nice 10; about
  420 to 460 CPU-hours, to 2026-12-20 between about 04:00 and 10:00).
  Greg (20:58): "yes, commit and push stage R6": COMMITTED AND PUSHED;
  the records of the run come with a later commit.

- **THE PAPER DESCRIBES THE FINAL PROGRAM (2026-12-17, 08:06 to 08:30;
  2026-12-18, 19:40 to 20:28; the session forked from the matmul_f2
  session)**: three revisions of doc/verus_rank23.tex in one commit. (1)
  Greg (2026-12-17, 08:06): "Yes, commit and push, then bring in R3 and
  R4": the ladder and the reduction, with a worked example run for it
  (verus_ckern/runs/ladder_406: class 406 alone NOT raised, the rows
  check fails before the search; after the 7 classes of dimension 5 that
  25 of its rows need, RAISED to 19; the raised lines equal
  ladder_small.log; 277 s on 8 threads, 485 CPU-seconds, with the
  ladder_v build of 2026-12-16 08:32) and closure class 452 (its 7 lines
  of class 485, bound 21, give the plane the capacity 1); the paper did
  not name the type condition of case II before, now it does (Tomar's
  Corollary 4.6 is a premise). (2) Greg (2026-12-18, about 19:40): "The
  long run is done in the parent session. Can you update the paper with
  the results? Does this turn part 0 and part 1 in figure 2 green?"
  Answer: yes; the 29 boxes (13,22,22 and the 28 types of case II) are
  PROVED, 2,897,115,476 leaves, each refuted by the verified kernel; the
  verified search has no root test (470,028,396 of the 2,896,155,411
  sets of case II pass it); 574.7 CPU-hours (520.4 with the first code).
  (3) Greg (about 20:00): "Can we just describe the final version, save
  space by not explaining the history of versions?" The paper now
  describes the code of a2e81c9 with the records of 10880d4: the top
  theorem is theorem_main (Listing 1, with rank_le and rank_ge_23), a
  chain of 17 statements, Figure 2 the proof of the rank bound (gray:
  the two Lean premises; dashed: runs joined by their records), Section
  9 "The mathematics of the route in Verus" without stages, commits or
  the interim theorem_reduction, Section 7 one paragraph and a table on
  the code that ran each long run (the 88 IPs and the ladder before the
  last speed changes; the final code proved 68 of the 88 IPs again);
  Figure 3 removed. NEW MEASUREMENTS: the crate has 27,754 lines (kernel
  11,357, IP search 10,188, the mathematics of the route 6,209; the same
  counter gives 20,777 at 2637d10); Verus at 20:24, both builds in turn,
  two rounds, machine nearly idle: 1,179 verified, 0 errors, 11.9 to
  12.3 s, 58 to 60 CPU-seconds; theorem_main's contract uses 40
  definitions in 206 lines (rank_ge_23 11 in 53, ip_proved 58 in 335).
  The matmul_f2 session's note on the stale 923 items was already fixed;
  the measured times went back to it. Build: 41 pages (43 before the
  rewrite), xdvipdfmx, no overfull line, no undefined reference; every
  listing equals the source but for line breaks and left-out comments or
  inputs; the STE check flags only code and one caption that it flagged
  before. Greg (20:28): "Yes, commit and push".

- **STAGE R5 DONE: ALL 28 TYPES OF CASE II PROVED (2026-12-18, 14:28;
  matmul_f2 session)**: the long run (runs/main), after the box
  (18,0,4) alone, from 2026-12-16 16:47 to 2026-12-18 14:28 (45.7
  hours, two boxes at a time, 7 threads each): 28 of 28 PROVED, each
  in one process (none rests on a checkpoint). The leaves add up to
  2,896,155,411, EQUAL to the sets of admis in case II; the verified
  kernel refuted every leaf (13,603,617,661 nodes); seven boxes have
  no leaf. 573.8 CPU-hours for the 28 boxes (admis: 289): the first
  eight boxes (91% of the leaves) ran with the code of stage R5 (520
  CPU-hours), four with that of step 2, the last 16 with that of step
  3. With the box (13,22,22) the boxes hold every open type, so the
  premise admis_complete is not needed, and premise 2 holds for parts
  0 and 1. NOT DONE: one verified call that joins the boxes with the
  ladder (stage R6); the boxes are joined by their records. Greg
  (19:37): "Yes please commit the run's final records, with a README
  paragraph and a plan entry on the result, to the main branch and
  push them to GitHub?" COMMITTED AND PUSHED; PLAN_reduction.md has
  the new status of stage R5 and of the premises admis and refuted.

- **STAGE R5: THE LONG RUN SO FAR, AND THE CLASS IPS WITH THE CODE OF
  STEP 3 (2026-12-18, 13:40 to 14:00; matmul_f2 session)**: Greg
  (13:40): "commit and push the latest changes if that makes sense."
  THE LONG RUN at 13:35: 13 of the 28 types of case II PROVED, each in
  one process (none rests on a checkpoint), with 2,728,994,923 leaves
  (admis: 2,896,155,411 for all 28); (15,5,2) and (15,4,3) run with
  the driver of step 3, and 13 types wait. Committed: the logs of the
  proved types, times.txt, control.log, the outputs of the two queues
  and summary.txt; not the files of the two running boxes. The five
  largest types ran with the driver of stage R5, about twice as slow
  as that of step 3, so the run will take about 575 to 590 CPU-hours
  (admis: 289). THE CLASS IPS: ipenum_v from the code of step 3 PROVED
  all 68, with the sets, check values and counts of the completion
  search of ipenum, and the nodes of step 2; user time 23,989 s
  against 29,344 s for step 2, the point 35% less
  (runs/speed/ipenum_queue_step3.txt). COMMITTED AND PUSHED on Greg's
  word of 13:40.

- **THE SPEED OF THE VERIFIED SEARCH, STEP 3: THE ROW LOOP WITHOUT
  BRANCHES ON THE DATA (2026-12-18, 07:05 to 10:30; matmul_f2
  session)**: Greg (07:05): "Can you see if you can find more speed."
  A profile of the driver of step 2: child_rows 84%, fill_forb 7%, the
  kernel about 8%; each node makes one call of child_rows over about
  925 rows. PROTOTYPES WITHOUT PROOFS (runs/speed/prototype3.patch):
  merged rows (as admis) do not help: the rows are almost all
  different (17% merge where the window starts, 9% saved; later merges
  13% to 31% slower); the greedy bound of several rows: 1.3% fewer
  nodes, 10% more time; fill_forb and cu on the window: 1% to 2%. THE
  CAUSE: about 30 cycles a row from branches on the data (keep the row
  or not) that the processor mispredicts. A loop without such branches
  (every row written to the list of the child, the end of the list
  moved by 0 or 1): 47% less CPU time on the sample, the same nodes.
  Greg (08:20): "build the branch-free loop as verified code". THE
  VERIFIED LOOP (child_rows in ip_search.rs): the proof keeps the case
  split that the code no longer makes; & on booleans and the test of
  a dead child in 64-bit integers without a subtraction, so that the
  compiled loop has no branch on the data (checked in the
  disassembly); the two-row pass with selects. Verus: 1,179 verified,
  0 errors in each build. TESTS: the sample of (16,6,0): 316 CPU s
  against 521 s for the code of step 2 (39% less), the same nodes,
  sets, check value and kernel nodes; case I PROVED with the counts of
  its record; ck_test.sh 10 of 10; 16 controls rejected (4 new).
  THE WHOLE TYPE (18,0,4) beside admis: PROVED with the counts of
  step 2, in 0.90 times the CPU time of admis (step 2: 1.18).
  ipenum_v on the 68 class IPs: still running at the commit (33
  PROVED with the sets of ipenum). COMMITTED AND PUSHED on Greg's word of 10:00: "yes, commit, push and switch the waiting types". After the push,
  the file DRIVER of the long run names the new driver: the types that
  start from then on use it, and the types that run keep theirs.

- **THE SPEED OF THE VERIFIED SEARCH: THE TWO-ROW BOUND AND THE SHORT
  ROWS IN VERIFIED CODE (2026-12-17 evening to 2026-12-18 04:07;
  matmul_f2 session)**: Greg (18:50): "I hope we can make the verified
  code run almost as fast as the unverified code. After all, Verus
  ghost code is deleted in the production build. Verification should
  have little overhead. Do you see how to get the verified code to run
  as fast?" MY ANSWER: yes; the proofs are not the cause. Per node the
  verified search and admis run at about the same speed, but the
  verified search (from ipenum, built for the class IPs) visits 1.74
  times as many nodes on the type (18,0,4): 1,265,731,329 against
  728,578,236, because it lacks admis's two-row bound (--dual2); and it
  reads each row as 8 words from a table of 242 MB, where admis keeps
  short rows. A profile of the long run: 90 to 93% in child_rows.
  STEP 1 (Greg 20:41, "yes start with the measurement in step 1"): a
  version without proofs (runs/speed/prototype.patch). On 248 jobs of
  (16,6,0): 912 s and 118,494,050 nodes for the code of stage R5; 613 s
  and 68,858,931 nodes with the two-row bound and short rows; the same
  739,824 sets and check value in every version. On the whole type
  (18,0,4) beside admis, 2 threads each: 1.13 times admis's CPU time.
  STEP 2 (Greg 23:10, "yes start step 2 here in this session"): the
  same in verified code. ip_search.rs: the window (the last two words
  of the sets of elements; when the element u of the child lies in it,
  so does every element of cu, and a count is two popcounts); the
  short rows (actw, actw_on, actw_ok in node_ok and in lvl_ok of
  ip_job.rs: a copy of the two words of each row of a depth with at
  most 65,536 rows; 24 MB a search); the two-row bound (lemma_dead2: a
  solution below the child takes r - d - 1 more elements, all from cu;
  it leaves out at least g1 of them in row 1 and at least g2 outside
  row 1 in another row; these are not the same elements, so the child
  is dead when r - d - 1 > |cu| - g1 - g2). New lemmas in ip_bits.rs
  and ip_seq.rs. Verus: 1,179 verified, 0 errors in each build (1,164
  at 74c427b); 12 new negative controls rejected
  (runs/speed/controls_speed.py), and the 32 of stage R5 too. TESTS,
  every one with the sets, check values and counts of the completion
  search of its record: case I PROVED with 4,551,745 nodes (6,975,195
  before); a sample of (16,6,0) by keys of the job prefixes, three
  versions at the same time: 743 s for the code of stage R5, 518 s for
  the new verified code (30% less), 486 s without proofs; the whole
  type (18,0,4) beside admis, 2 threads each: PROVED in one process,
  744,414,051 nodes, 7,236 CPU s against admis's 6,153 (1.18 times;
  about 1.8 before); ipenum_v from the new code on the 68 IPs (66 small
  classes, class 460, the point): 68 PROVED with ipenum's sets, 755
  million nodes against 1,506 million, the point 20% less CPU time,
  the classes about the same (the completion search takes their
  time); ck_test.sh with the new driver, 10 of 10; ctl_test.sh with a
  new part E, 27 of 27. THE JOBS CHANGE: the bound also cuts while the
  jobs are made ((18,0,4): 4,251 jobs against 4,831), so a checkpoint
  of the old driver does not fit the new one. run.sh now keeps the
  driver of a box in box_R1_R2_R3.driver while its checkpoint is
  there; a new DRIVER applies only to the boxes that start later.
  theorem_queue.sh accepts fewer nodes than ipenum when the sets, the
  check value and the counts of the completion search are equal.
  Scripts of earlier stages that compare nodes with ipenum hold for
  the code of their commits. The paper reports the item counts and
  nodes of the earlier code. NOT DONE: fill_forb still reads whole
  rows; admis also merges equal rows and does less work per child.
  COMMITTED AND PUSHED on Greg's word of 06:58: "yes, commit, push and switch the waiting types". After the push,
  the file DRIVER of the long run names the new driver: the types that
  start from then on use it, and the types that run keep theirs.

- **THE PAPER, STAGES R1 AND R2 OF PREMISE 1 (2026-12-16, 23:25 to
  23:32; 2026-12-17, 08:06 to 08:12; the session forked from the
  matmul_f2 session)**: Greg (2026-12-16): "Bring stages R1 and R2 into
  the paper; will that turn more boxes green in figure 2?". Answer: no
  box turns fully green; the reduction box needs stages R3 to R6, and
  parts 0 and 1 turn green when the run of stage R5 ends and R6 joins
  it. doc/verus_rank23.tex: NEW SECTION 9 "The first steps of premise 1
  in Verus" (sec:raise), from commit 32fa979 (1,014 items; quot.rs and
  raise.rs unchanged since): 9.1 stage R1, Listing 4 (kills_all,
  decomp_mod, avoid, nz_pairs, lb_ok; the tokens equal the source) and
  the five facts that Verus proves (both directions between a scheme of
  the quotient and a decomposition, Lemma 2.1, padding, transport); 9.2
  stage R2, the five premises of theorem_raise, its proof in five steps,
  raise_prove at run time, Listing 5, Table 18 (classes 150 and 406
  raised, <2,2,3> raised to 11 with no premise, R 11 not raised) and the
  six planted bugs; 9.3 what the two stages change (the route; <2,2,3>:
  both sides of rank 11 in Verus, in two runs; the next stages). Figure
  2: a green part "Stage R2, in Verus" inside the orange reduction box,
  and the caption says so. Short updates: the abstract, Table 1, Section
  5.4 ("What is proved here"), Table 14, "What is open" (now Section
  10), Appendix A (runs/raise and its controls), the table of names
  (kill, bound) and reference [1] (commit 32fa979). Build: 30 pages,
  xdvipdfmx, no overfull line, no undefined reference; the STE check
  flags only the comments in the two new listings; a fresh build equals
  the committed PDF but for the date in the /ID. Greg (2026-12-17,
  08:06): "Yes, commit and push, then bring in R3 and R4".

- **THE PAPER, SECTION 5.4: THE SCHEME WITH 11 TERMS FOR <2,2,3> FROM
  THE VERIFIED DRIVER (2026-12-16, 23:05 to 23:21; the session forked
  from the matmul_f2 session)**: Greg (23:04): "Yes, commit, push, and
  update Section 5.4"; b30c312 pushed (2cfde04..b30c312).
  doc/verus_rank23.tex: "A scheme with 11 terms" now says that commit
  b30c312 has a later version of the verified program that writes the
  schemes (the leaf keeps the kernel's factors; --schemes-out writes the
  first 100). NEW PARAGRAPH "A check of each scheme in Verus":
  check_scheme reads only the terms, tries the 512 functionals, keeps
  those that are zero on E and compares T(X) with the sum of the terms;
  Verus proves that a scheme that passes is a scheme of the quotient by
  E with no zero factor and no first factor in E; all 100 passed, and
  all 522 in a second run. NEW PARAGRAPH "The same schemes without
  verification": ipenum finds the same 522, its first 100 schemes are
  the same in the same order, and the script that multiplies matrices
  passes them. Table 13's caption: the verified driver wrote the scheme
  and check_scheme accepted it. "What is proved here": the contract of
  check_scheme; the runs of Table 12 used the program as it was, the
  schemes need the later version. Appendix A: runs/mm223_schemes/run.sh
  and its record; doc/verus_rank23_scheme223.txt stays as ipenum's
  record, the independent comparison. Reference [1]: commit b30c312 for
  the schemes of Section 5.4. The rest of the paper still describes the
  crate at 21d4e2f (923 items). Build: 27 pages, xdvipdfmx, no overfull
  line, no undefined reference; the STE check flags no new paragraph.
  Greg (23:21): "Yes, commit and push the paper".

- **THE VERIFIED DRIVER WRITES THE SCHEMES THAT IT FINDS (2026-12-16,
  22:20 to 22:50; a session forked from the matmul_f2 session)**: Greg:
  "Make the verified driver print the schemes it finds". Before, the
  verified search of <2,2,3> with 11 terms counted 522 schemes, but only
  the unverified ipenum printed them (Table 13 of the paper,
  doc/verus_rank23_scheme223.txt). NOW, in verus_ckern: src/ip_leaf.rs:
  the leaf keeps the kernel's sol_b and sol_c for the first `keep`
  schemes (found_set, found_b, found_c; keep = 0 by default; data only,
  no statement uses them). A FIRST VERSION with one list of triples
  BROKE THE PROOF OF ip0_make in main_search.rs in the wide build (an
  invariant not satisfied), with no change to that file: HEAD verified
  in a scratch copy, the leaf change alone failed, the new module alone
  passed; three lists of the type of `hard` pass. So that proof is
  sensitive to the types in the context. New src/scheme.rs:
  check_scheme(e, a, b, c) returns the elements of E with a proof of
  span_list, avoid, nz_pairs and, on every target that is <3,3,3>,
  decomp_mod(ts, elist, a, b, c, r) and !lb_ok(ts, elist, r + 1), that
  is R(E) <= r; it reads only the terms and tries the 512 functionals of
  nine bits (lemma_dot_low9: only the nine low bits count).
  examples/ipenum_v.rs: --schemes-out FILE, --schemes-max N (100 by
  default, as ipenum), --spoil-scheme a|c|e|ein|b0 (controls at run
  time); the lines have ipenum's form, with "verified-check ok" in place
  of ipenum's two checks. VERUS: 1,164 verified in each build (1,154
  before), with --no-cheating; 7 planted changes in scheme.rs REJECTED
  (runs/mm223_schemes/controls.py, controls.log). THE GATE
  (runs/mm223_schemes/run.sh, run.log, r11_schemes.txt): on one thread
  with split 3, 100 OF 100 LINES EQUAL IPENUM'S RECORD (n, job, terms, E
  and the 11 terms), with the counts as before (4,456,878 refuted, 522
  with a scheme, 142,531 kernel nodes); all 522 pass on one and on four
  threads, with the same lines; doc/verus_rank23_scheme223.py passes the
  100 and the 522; the controls a, c, ein and b0 fail on all 522 (ein
  and b0 keep a decomposition modulo E, so only the tests of the factors
  fail them), e passes on all 522; with 10 terms, no scheme. With the
  raise of stage R2 (runs/raise: <2,2,3> RAISED to 11 with no premise)
  the verified code gives R(E) = 11 for <2,2,3>, by two runs joined by
  their records. Not timed: the change adds a branch only where the
  kernel finds a scheme. NOT DONE: the paper still says that ipenum
  printed the scheme of Table 13. Greg (23:04): "Yes, commit, push, and
  update Section 5.4".

- **PREMISE 1, STAGE R5: THE RUN OF THE 27 TYPES, AND A BOX JOB BY JOB
  WITH A CHECKPOINT (2026-12-16, afternoon and evening; matmul_f2
  session)**: Greg (16:20): "I'd like to start the verified search on
  the other 27 types of case II on this machine (two at a time, 14
  threads in all, about 520 CPU-hours, about two days). Will we be able
  to stop it for other things that come up and restart without losing
  work?" THE RUN started at 16:47: runs/main/start.sh starts two copies
  of queue_case2.sh, 7 threads each, at nice 10, with a private copy of
  the driver; the copies share the list of the 28 types through lock
  folders. pause.sh and continue.sh stop and continue the drivers with
  the signals STOP and CONT: no work is lost, and the cores are free in
  a second. stop.sh ends the run; start.sh starts it again and leaves
  out the boxes with a record that says PROVED. A test of the scripts
  (ctl_test.sh) FOUND AN ERROR OF MINE in the lock before the run: ps
  pads the start time of a process, my comparison failed, and a copy
  took the lock of a copy that ran. Fixed, and tested again.
  MY ANSWER then: a pause loses nothing; a stop loses the two boxes
  that run, because the proof of a box was one verified call. THE
  SIZES OF THE TYPES are not as I estimated: (17,0,5) has no set,
  (17,1,4) has 38,615,206 sets (2.6 CPU-hours), and (17,2,3) and
  (16,6,0) took more than 20 CPU-hours each. Greg (20:09): "Yes build
  the restart inside a type now, as new verified code, before the
  large types start tomorrow morning." THE CHECKPOINT (the same
  evening): main_search.rs: box_prove is split into box_setup (the IP,
  the model, the leaf, the checks of the target, the values and the
  group; it ensures all_refuted ==> box_ok) and the search. New
  src/box_run.rs: BoxShared::new is box_setup and the jobs of the
  split, each with a FLAG, an atomic of vstd with the invariant "a
  flag that is set says that its job is refuted"; BoxWorker::run runs
  one job on the worker's own search and leaf and sets its flag;
  BoxShared::finish reads the flags and gives box_ok. Verified code
  cannot write a file, so the driver (main_v box ... --ck FILE) has
  one worker on each thread and writes the refuted jobs to FILE about
  every 60 s. A later process of the box calls mark for the jobs of
  FILE; finish then proves claim() ==> statement(): the box holds if
  the marked jobs are refuted. TWO RESULTS: PROVED (no job marked: the
  theorem of box_prove, nothing rests on a file) and PROVED WITH A
  CHECKPOINT (k of n jobs come from the file: an earlier process
  proved each of them; this needs the same model and jobs in both
  processes, which hold for the same program and inputs; the driver
  compares a check value; Verus does not state it; the file stays as
  a part of the record). The fields of the two structures are
  private: the driver cannot break their invariants. Verus: 1,154
  verified, 0 errors in each build (1,128 before); 32 negative
  controls rejected (14 new). TESTS: ck_test.sh on case I, 10 checks
  (a stop by TERM, two stops by KILL with a torn line, the file of
  another box, a job in two lines; the counts are those of the record
  each time); ctl_test.sh, 20 checks (pause, stop with checkpoints,
  new start, locks, one call without the file DRIVER);
  ck_box_test.sh on the type (18,0,4), stopped by TERM with 1,637 of
  its 4,831 jobs in the checkpoint and started again: PROVED WITH A
  CHECKPOINT, with the nodes, leaves, check value and kernel nodes of
  its record in one call.
  THE LIVE QUEUE was switched at 20:39 with no stop: the scripts were
  replaced with mv (bash reads a script as it runs), and the file
  DRIVER names the new driver for the boxes that start from then on.
  At 21:45: 3 of 28 types PROVED; (17,2,3) and (16,6,0) run as one
  call each (about 29 and 26 CPU-hours so far); every type that starts
  from now on runs job by job.
  NOT DONE: the other types (the run goes on); stage R6. A job in
  progress is lost at a stop: the largest job of a large type can be
  long, and a deeper split or a split of heavy jobs would make it
  shorter. COMMITTED AND PUSHED on Greg's word of 21:49: "Yes, commit
  and push".

- **PREMISE 1, STAGE R5 STARTED: THE SEARCH AT RANK 22 AS VERIFIED IPs
  OF THE ZERO SUBSPACE; CASE I PROVED WITH ADMIS'S COUNTS (2026-12-16;
  matmul_f2 session)**: Greg: "Yes, commit and push, then start stage
  R5". THE IDEA: the search for the admissible sets is an IP of the
  zero subspace: 511 labels (the nonzero matrices), the 3,781,613 kept
  rows, a row of capacity 1 for each label, three rows for the ranks
  (a BOX: at most r1, r2, r3 matrices of rank one, two, three), the
  group of 56,448. So the verified IP search of step 3 can do the work
  of admis. THREE CHANGES: (1) two builds: the sets of ip_bits.rs have
  IW words, 4 as before and 8 with the cargo feature wide; Verus
  verifies each build; class 460 takes 30.5 s before and after (3
  pairs). (2) src/ip_sem.rs: the orbit theorem with SEMANTIC ROWS: only
  the 514 rows of the labels and ranks have witnesses under the group;
  the kept rows hold because a set with a completion is the set of
  first factors of a decomposition (sem_ok; theorem_ip_sel;
  GroupCheckSel). Without this the group check would need 2e11 row
  witnesses. The searches now come without the group argument too
  (ip_canon_run, ip_canon_threads, ip_canon_queue). (3)
  src/main_search.rs: box_ok (no decomposition into 22 terms with
  distinct first factors has its ranks in the box, given kept_ok),
  lemma_box, ip0_make (the IP built in verified code), box_prove (one
  call), boxes_cover and cover_check, theorem_main (rank_ge_23 from
  points_ok, kept_ok, the boxes, and types_ok when the boxes leave out
  Tomar's excluded types). Driver examples/main_v.rs. Verus: 1,128
  verified, 0 errors in each build (1,081 before); 18 negative
  controls rejected (runs/main/controls.py).
  THE FIRST RUN: the box (12,22,22) = case I: PROVED; 56,447 group
  elements passed; 6,975,195 nodes and 20,880 leaves, the nodes and
  sets of admis; the check value of ipenum for 512 elements; 20,880
  refuted by the verified kernel; 59 s on 8 threads, 294 CPU-seconds
  (admis 102 to 147), 8.4 GB. THE BOX (13,22,22) = cases I and I'
  together: PROVED; 224,361,702 nodes and 960,065 leaves = the 20,880
  + 939,185 sets of admis; all refuted; 516 s on 12 threads, 3,041
  CPU-seconds (admis about 1,200), 11.3 GB. THE FIRST TYPE OF CASE II,
  the box (18,0,4): PROVED; 1,265,731,329 nodes and 27,879,311 leaves,
  the sets of admis with 18 matrices of rank one (its run of the same
  day: 728,578,236 nodes with its two-row bound, 4,897 CPU-seconds);
  995 s on 12 threads, 8,783 CPU-seconds: 1.8 times admis. THE BOXES
  OF THE ROUTE:
  (13,22,22) for cases I and I'; case II is 28 exact types (9, 8, 7, 3,
  1 types with 14 to 18 matrices of rank one; none with more), each a
  box of its own; cover_check HOLDS for these 29 boxes. NOT DONE:
  the other 27 boxes of case II (admis: 2,896,155,411 sets and 289
  CPU-hours for the 28; about 520 CPU-hours here at the ratio of the
  first); one verified call that joins the boxes with the
  ladder (stage R6); the ladder on the 21 large classes and the point.
  WHEN THE BOXES ARE PROVED, premise 1 rests on the table of Rudich
  and Rousseau and on Tomar's Corollary 4.6 alone, and premise 2 holds
  for parts 0 and 1. COMMITTED AND PUSHED on Greg's word of 16:20:
  "commit stage R5 so far to the main branch and push it to GitHub";
  he wants the search on the other 27 types to start on this
  machine, two boxes at a time, and asks for a stop and a restart
  that lose no work.

- **PREMISE 1, STAGES R3 AND R4: THE LADDER OF CLASS RAISES AND THE MAIN
  THEOREM; PREMISE 1 NOW RESTS ON RR'S TABLE, TOMAR'S TYPES AND THE
  COMPLETENESS OF THE SEARCH (2026-12-15 evening and 2026-12-16 morning;
  matmul_f2 session)**: Greg: "Yes, commit and push both, then start
  stage R3". THE DATA: Tomar's class table decoded
  (classes/decode_class_table.py, class_table.tsv): 496 classes with a
  representative, his bound and RR's; 111 raised; each of the 87 class
  IPs has E = the representative and R + 1 = the table's bound.
  classes/rowcls.rs (not verified) finds, for every row of a capacity
  table, its class and a group element onto the representative: all
  3,781,613 kept rows (8 s) and all 595,806 rows of the 88 IPs; every
  capacity agrees with the class table, but for 40,992 kept rows of
  five classes (363, 375, 400, 409, 452, capacities 3, 4, 2, 3, 1):
  Tomar's closure classes. `rowcls mono` finds his 23 monotone classes,
  each with his larger class. STAGE R3 (src/ladder.rs, 35 items): the
  premise RR (Ladder::rr_ok: every representative has RR's bound);
  row_bound (a class and a symmetry give a row its bound: sym_tables,
  maps_onto, lemma_lb_transport); rows_bounded (the rows of an IP,
  row_mask); raise (check_raise, the rows, E = the representative,
  ip_prove, theorem_raise); mono (lemma_lb_sub: a bound of a subspace
  is a bound of every subspace inside). RUNS (runs/ladder): the dry
  run with the table's bounds: 88 of 88 IPs with every row bounded, and
  3,740,621 kept rows; THE LADDER FROM RR'S BOUNDS ON THE SMALL
  CLASSES: 66 classes RAISED by their IPs (21 of dimension 5, then 36
  of dimension 4, then 9 of dimension 3) and 22 by monotonicity, 0
  steps failed, all 88 at the bound of Tomar's table; class 245 goes
  from RR's 16 to 18 in one step; in all 66 runs the nodes, leaves,
  check value and kernel counts equal the record of the entry point
  (compare.py); 56.5 minutes on 12 threads and 3.32 CPU-hours (the
  run of 2026-12-16 from the final build; a run of 2026-12-15 from an
  earlier build gave the same lines). STAGE R4 (src/reduce.rs 19 items,
  src/reduce_run.rs 13 items): cap_ok (capacities for distinct first
  factors), lemma_distinct (from the bound 21 of the points; Tomar's
  Corollary 3.2), lemma_cap_transport, theorem_closure (the closure
  classes, by a pigeonhole lemma), theorem_reduction: rank_ge_23 from
  the points, the kept rows, a table of symmetries, the premise on the
  types, and two premises on the search: admis_complete (every
  admissible sequence has a symmetry whose image is listed) and
  listed_refuted (premise 2 for parts 0 and 1). At run time
  (runs/reduce), with the table's bounds: the 56,448 symmetries, the
  five closure classes, the 511 points and the 3,781,613 kept rows are
  checked in 6 s and reduction_check returns true. THE TYPE CONDITION:
  Tomar's Definition 6.1 has it in case II (condition (c), his
  Corollary 4.6), and the route's search of case II has it too (admis
  --typecut, 295,465 subtrees cut; cases I and I' ran without it). So
  the route differs from his search by the line cap only, as written.
  But the route does not repeat the computation behind that corollary
  (his Proposition 4.5), and the lists of what premise 1 rests on did
  not name it. My first `admissible` lacked it; now it has the flag tc,
  and types_ok is a premise. The comments of top.rs and the top README
  name it now; the paper (a fork's file) does not yet. Verus: 1,081
  verified, 0 errors (1,014 before); 21 negative controls rejected (9
  for the ladder, 12 for the reduction), on the final code. A
  CORRECTION: I had cited the types as Corollary 4.7 and the distinct
  first factors as Corollary 3.3 (the second in PLAN_reduction.md of
  32fa979); they are 4.6 and 3.2 in paper/main.pdf of his repository.
  NOT DONE: the raises of the 21 large classes, of the point and of
  class 479 in the ladder (they need the 158 CPU-hours of their IPs:
  stage R6); one verified call for the whole ladder (now the driver
  calls the steps); the premise RR is in the kernel's form, and its
  match with RR's Lean statement is on paper. AN EXPERIMENT FOR R5
  (scratch): the search at rank 22 of case I as an IP of the zero
  subspace (511 labels, the kept rows, the group of 56,448) through
  ipenum built for 512 elements: 6,975,195 nodes and 20,880 solutions,
  the nodes and sets of admis, in 303 CPU-seconds (admis: 102 to 147).
  With the rows of the five closure classes at their class capacity:
  50,213,329 nodes. So the main search is one more IP, node for node in
  case I, and R5 can start from the verified IP search, widened to 512
  elements. Its cost on case II, where admis has a two-row bound and
  merged rows in the rank-one phase, is not measured. Committed with
  this entry on Greg's "Yes, commit and push, then start stage R5".

- **THE PAPER, REVISED: THE DEFINITIONS THAT A PERSON MUST READ, AN
  APPENDIX WITH THE STATEMENT OF THE RANK BOUND, CODE IN EDITOR COLORS,
  AND A SCHEME WITH 11 TERMS FOR <2,2,3> (2026-12-16, 08:36; a session
  forked from the matmul_f2 session)**: Greg's questions on the paper,
  in turn. (1) The worked example of <2,2,2> now uses zero-based
  indices, as the bit rule does; the factors stay 9-bit numbers, the
  size of a 3x3 matrix (committed with the paper in 21d4e2f). (2) "the
  definitions in the statement, which a person must read" means the
  Verus spec functions that a statement uses: Verus proves that the
  code meets the statement, not that the statement says what we mean.
  Section 2.3 now says so and gives their size: rank_ge_23 uses 11
  definitions in 53 lines, ip_proved 58 in 335 (it speaks of the built
  model); doc/verus_rank23_specs.py counts them (it follows the spec
  functions that a body calls, tells methods from free functions, and
  reads a git revision with --rev; the same counts at 21d4e2f and
  32fa979). A first version matched names as words and counted a free
  function kept_ok of the uncommitted reduce.rs (66 definitions in 382
  lines). (3) New Appendix B: the 11 definitions of rank_ge_23 (the same
  957 tokens as the source, only the line breaks changed), how to read
  the code, and how the definitions give the rank bound; the names are
  now Appendix C. (4) The code listings are in the colors of Visual
  Studio Code (Light+), with the package listings: Rust and Verus in
  Code, shell commands in Shell, data in Plain; a token that starts
  with a digit is a number, so 0u16 is one literal and u16 stays a type.
  (5) <2,2,3> at R = 11: the cell of Table 12 says "schemes found" (was
  "NOT proved"), and a new Table 13 shows a scheme with 11 terms. The
  verified driver counts the 522 schemes but does not print them, so
  ipenum (not verified; the source of 50137ad, built again) printed
  them with --schemes-out on one thread: the same counts (4,456,878
  refuted, 522 with a scheme, 142,531 kernel nodes), the first 100
  schemes in the same order in two runs and two builds
  (doc/verus_rank23_scheme223.txt). doc/verus_rank23_scheme223.py checks
  all 100 by multiplying matrices (16 x 512 pairs modulo E, 16 x 64 as
  <2,2,3>; 3 s) and prints Table 13; two controls with one changed bit
  fail. NOT DONE: printing the schemes from the verified driver; its
  file examples/ipenum_v.rs still holds uncommitted changes of the
  matmul_f2 session (311 lines moved to examples/common/), so this
  session left it alone. The paper has 27 pages. Committed on Greg's
  "add this scheme to Section 5.4 of the paper, change the R = 11 cell
  of Table 12, put the run's record and the check script beside the
  paper, and rebuild the PDF, and commit." Not pushed.
- **PREMISE 1, THE REDUCTION: THE PLAN AND ITS FIRST TWO STAGES, THE
  MATHEMATICS IN VERUS AND THE RAISE OF A CLASS (2026-12-15, 21:55;
  matmul_f2 session)**: Greg: "Can you work on 'Not proved: premise 1
  (the reduction)' from our agenda?" while he reads the paper. Read
  Tomar's paper (Sections 2, 3 and 6), the top of his Lean proof
  (Top/Base, R22B/FinalRun; RT/Defs: each row of his capacity table
  carries a class and a group element that maps the row into the
  class's subspace), our kept table (3,781,613 rows: 8,232 of dimension
  2 to 511 hyperplanes; no points) and the 88 IP files (rows carry their
  dimension). THE PLAN (verus_ckern/PLAN_reduction.md): premise 1 is the
  mathematics (lemma cap, padding, the coset profiles, the point and
  distinctness, admissible sets, the orbit argument), facts about the
  input files, and the completeness of admis; refined into premises RR
  (their table, external), raises (proved here from ip_proved), rows
  (from RR and the raises by transport, one class and one group element
  a row), points, the group (checked at run time), admis (a verified
  copy later) and refuted (the kernel on the 470,178,295 sets). Stages
  R1 the mathematics, R2 the raise theorem, R3 the ladder, R4 the main
  theorem, R5 a verified admis, R6 the theorem in one run. STAGE R1 DONE
  (src/quot.rs, 49 items): decomp_mod (a decomposition modulo a
  subspace, given by its nonzero elements: T(X) for the functionals X
  that kill it), lb_ok (Tomar's R(S) >= l), lemma cap (dropping the
  terms in a larger subspace), padding (a term splits), the quotient
  target, the transport of a decomposition modulo S along a symmetry
  witness in three steps (P by the quotient target and the adjoint
  identity, the swap, Q and R), avoid under an injective P, and
  lemma_lb_transport (a bound of one subspace holds for every image of
  it under the group). STAGE R2 DONE (src/raise.rs, 42 items):
  theorem_raise: ip_proved, the structure of the inputs (span_list,
  labels_cover, slice_nonzero) and the bounds R - cap of the rows'
  spaces give lb_ok(E, R + 1); the counts of the labels of the first
  factors form a solution (lemma_lsum_count), whose instance is a
  rearrangement of the quotient of the decomposition (lemma_inst_perm);
  check_raise tests the structure at run time; raise_prove = ip_prove +
  check_raise; examples/ipenum_v.rs --raise. RUNS (runs/raise): classes
  150 and 406 RAISED to Tomar's 17 and 19 under their rows' bounds;
  <2,2,3> at R 10 RAISED to 11 WITH NO PREMISE (its IP has no rows: the
  rank of <2,2,3> is at least 11 for schemes with nonzero factors, on
  the trust base of the kernel), R 11 not raised. 6 negative controls
  rejected. Verus: 1,014 verified, 0 errors (923 before). Decoded
  Tomar's class table for R3: 496 classes, 111 raised, bounds equal to
  his routes.tsv. NEXT: R3, the ladder (RR's table as data and premise,
  a class and a group element for each of about 4.7 million rows, the
  raises in decreasing order of dimension). Committed and pushed on
  Greg's "Yes, commit and push both, then start stage R3".
- **A PAPER ON THE VERIFIED CODE (doc/verus_rank23.tex and .pdf), WITH
  TWO NEW SMALL RUNS: THE VERIFIED CODE DECIDES <2,2,2> (RANK 7) AND
  <2,2,3> (RANK 11) WITH NO CHANGE (2026-12-15, 09:45; matmul_f2
  session)**: Greg: "Keep these on the agenda \"Not proved: premise 1
  (the reduction), and premise 2 for the searches of admis in parts 0
  and 1.\". But first, write me a .tex paper built into .pdf in
  simplified technical english with lots of figures, tables, and worked
  examples. Describe what our Verus verified Rust code accomplishes, how
  much of Tomar's rank > 22 result it independently proves, high level
  Verus lemmas and theorems that connect the mathematical result to the
  code proving it, and how long and how much computing resources it
  takes to do it, CPU and CPU+GPU. Indicate if it is generalizable to
  other shapes such as 4x4x4, 3x3x4, and 3x3x6 and if and how it finds
  schemes where the rank is feasible, such as 2x2x2 rank 7 and 4x4x4
  rank 46 if it exists." THE PAPER: 25 pages, 8 figures, 3 listings, 17
  tables, 4 worked examples; built with tectonic -C; prose in Simplified
  Technical English (ste_check: no prose sentence over 25 words, no
  paragraph over 6 sentences). ITS ANSWERS: the verified program proves
  the result of all 88 enumerations of his class raises again
  (6,204,899,021 leaves, 93% of the 6,675,077,316 instances of the
  route, 36% of its CPU time), not the search at rank 22 and not the
  reduction; a chain of 14 statements from theorem_rank_ge_23 to
  Kern::solve, with premise 1 and premise 2 for parts 0 and 1 open, and
  with the last step from the 88 run results to premise 2 on paper (a
  run result is not a fact inside Verus); cost: Verus 923 items in 10.2
  s; the 88 proofs 162.3 CPU-h with the system time (the logs give user
  time, 162.1), 12 h 22 min on the machine, 0.8% over ipenum's 161.0;
  the route 451.9 CPU-h, or 218.8 CPU-h and 5.05 GPU-h with case II on
  the GPU (sums of parts that ran at different times); other shapes: the
  code is fixed to 9-bit vectors, 9x9x9 targets, 32 terms, 256 elements
  and GL3, so <3,3,4>, <3,3,6>, <3,4,4> and <4,4,4> need wider code, new
  proofs and the mathematics of premise 1 for the shape; schemes: the
  kernel finds a completion when the first factors have one (verdict 3,
  proved), and a complete search over the lists of first factors is
  possible only where capacities cut the lists (about 10^164 multisets
  of 46 first factors for <4,4,4>). NEW RUNS for it, with no change of a
  verified source: (1) verus_ckern/examples/mm2.rs and runs/mm2: <2,2,2>
  in the 2x2 block of the kernel's 9x9x9 target; refute_all true on all
  54,263 multisets of 1 to 6 nonzero 2x2 first factors; 6 of the 116,280
  multisets of 7 have a scheme (48 nodes), one with Strassen's first
  factors, and doc/verus_rank23_examples.py multiplies the 256 pairs of
  matrices with it; 0.8 s on an efficiency core. (2) runs/mm223: <2,2,3>
  is the quotient of <3,3,3> by the five matrix units outside the 2x2
  block; ip_prove PROVED for R = 1 to 10 (3,268,759 multisets) and NOT
  proved for R = 11, where the verified search finds 522 of 4,457,400
  multisets with a scheme; 5 s on the efficiency cores. (3) runs/c406:
  class 406 as a worked example (one leaf, 36,706 kernel nodes). A FRESH
  AGENT fact-checked about 500 numbers and the listings against the
  records: 25 points, all corrected (three arrows of the chain figure,
  the place of the completeness of admis in premise 1, CPU-hours with
  system time, the order of the group check in ip_prove, the group of
  56,448 elements acts on the first factors). FOUND ON THE WAY: a
  threaded run of the driver that is not proved prints zero counts and a
  wrong node count; noted in the README, not changed. AGENDA after the
  paper, on Greg's word: premise 1 and premise 2 for admis. LATER
  (21:51) a fork of the session made the worked example and the
  paragraph on the bit vectors zero-based (x00 to z11), on Greg's word;
  the example script prints the same names. Committed and pushed on
  Greg's "Yes, commit and push both, then start stage R3".
- **THE RUN SCRIPTS OF STEP 3 WORK FROM ANY COPY OF THE REPOSITORY; THE
  HOME-FOLDER PATHS IN THE OLDER RECORDS STAY (2026-12-15, 08:34;
  matmul_f2 session)**: After the push of 57f1a15 I told Greg that about
  400 lines of older records and scripts hold the home-folder path.
  Greg: "what should we do about" them? FACTS: 401 lines (443 places) in
  122 tracked files; only the short user name and folder names (the
  repository, Tomar's clone, logic, the Verus and Lean tools); no
  address, no machine name, no secret in any tracked file; the top
  README already says that the scripts under runs/ are records and hold
  the paths of the machine. MY ANSWER: no rewrite of the history (every
  commit hash that the documents cite would change, for a name that the
  account and the commits show), the 95 log and result files stay, and
  one real defect gets a fix. THE DEFECT: the 21 order records
  matmul/r22/tomar_port_2026-12-08/classes/runs/full/order_C.chosen hold
  the absolute path of the chosen order file, and four scripts gave it
  to the programs as it stands, so they ran only in this folder of this
  machine: classes/runs/full/j639/run.sh and, in verus_ckern/runs,
  ipenum_stage7/group_all.sh, ipenum_stage8/theorem_large.sh (also run
  by ipenum_entry/run_all.sh) and ipenum_stage8/nodes_check.sh. Greg:
  "Yes, change the five scripts and test them". A fifth reader,
  ipenum_stage4/compare.sh, already mapped the path; I had counted it
  before reading it, so four scripts changed. THE CHANGE: each takes the
  part of the recorded path after the folder of the port, which names
  the same file in any copy (16 order files are files of the repository,
  5 are Tomar's o_tighta under inputs/); the order records are
  unchanged. THE TEST (verus_ckern/runs/any_copy/test.sh, test.txt): the
  five scripts in the repository, in a clone at another path, and in a
  clone whose order records name a folder that does not exist (a
  reader's machine), each result against a committed record; the four
  scripts of 57f1a15 are the control in the third place. 20 of 20 checks
  passed: class 460 PROVED in the three places with the line of
  ipenum_entry/theorem_large.log (in the first clone through
  run_all.sh); the node check; the group check on all 88 files; the
  models of all 88 IPs; j639/run.sh reads its 6,050 finished parts back
  with the route's total and, without its job log, searches (stopped
  after 25 s, 33 parts equal to the route's lines); the four old scripts
  fail, because the programs cannot read the order file. A first pass
  from the scratchpad stopped the helper process of caffeinate instead
  of the search, which then ran on in a clone until I stopped it by its
  PID after 3.4 minutes (218 parts, all equal); the test of the
  repository stops the descendant that runs ipenum_bin. ALSO TOLD GREG,
  his call, nothing changed: three load records of the Lean session
  (leancal/runs/time_*/load.txt) name the apps that were open on the
  machine, names only. No source changed, so no Verus run. Committed and
  pushed on Greg's "Yes, commit and push" (2026-12-15).
- **STEP 3, THE ENTRY POINT: THE 21 LARGE CLASSES PROVED THROUGH IT, SO
  ONE BUILD PROVED ALL 88 IPS OF PARTS 2 TO 4 (2026-12-15, 02:36;
  matmul_f2 session)**: The second part of
  verus_ckern/runs/ipenum_entry/run_all.sh ran from 15:15:04 on
  2026-12-14 to 02:36:21: the 21 large classes, one at a time, the
  smallest first, 14 threads at nice 10, the jobs from the shared
  counter, with the build of the sources of 87cf44a (923 items). 21 of
  21 PROVED (theorem_large.log). In all 21, five counts equal the
  route's records (the leaves, the leaves refuted inside the node limit,
  no satisfiable leaf, the leaves over the limit, the nodes of the
  completion search), and the nodes of the search and the check value
  equal ipenum's: the TOTAL line of its route log in 20 classes, and the
  sums over its job log in class 487, whose route log has no TOTAL line.
  check_values.sh and check_values.txt (new) support that reference: the
  sum modulo 2^64 of the check values of the jobs equals the check value
  of the TOTAL line in 20 of 20 classes, and the check value of the
  entry point's run in 21 of 21. Sums: 6,180,960,325 leaves,
  6,180,960,269 refuted inside the limit, 56 over it and refuted with
  the limit 2,000,000,000; 127,772,690,511 nodes of the completion
  search; 45,035,596,500 nodes of the search; 361 group elements, all
  passed the verified check; 5,090,907 jobs after 218 heavy jobs were
  split again. TIME: 11.35 hours on the machine and 153.2 CPU-h (stage
  8: 12.55 and 152.2; ipenum in the route: 16 and 152.6); classes 485,
  490 and 487 took 4,952 s, 13,097 s and 13,149 s (stage 8: 5,702 s,
  13,616 s and 15,695 s). ALL 88 IPS through the entry point, with the
  first part (theorem_small_point.log): 88 PROVED by one build, 162.1
  CPU-h (stage 8: 161.3; ipenum in the route: 161.0), 12.4 hours on the
  machine with one IP at a time. The README section "The entry point"
  of verus_ckern has the table. No source changed, so no Verus run.
  Committed and pushed on Greg's "Yes, commit and push" (2026-12-15).
- **STEP 3, THE ENTRY POINT: ONE VERIFIED CALL WITH NO PRECONDITION
  BUILDS THE MODEL OF AN IP, SETS UP THE LEAF, CHECKS THE GROUP AND RUNS
  THE THEOREM; THE 66 SMALL CLASSES, CLASS 460 AND THE POINT PROVED
  THROUGH IT (2026-12-14, 15:20; matmul_f2 session)**: Greg: "Yes,
  commit and push, then do the verified entry point." (stage 8 pushed as
  ab40334 at 14:02). Before, the driver, which is not verified, called
  the verified steps one by one, and only a check by hand said that it
  gave the same IP, model and leaf to the check of the group and to the
  theorem. verus_ckern/src/ip_entry.rs (200 verified lines; 923 items, 0
  errors, verified at the first run): ip_prove(ip, order, vecs, e,
  maxnodes, wits, split, heavy, split2, nt, round_robin, hardmax) calls
  build, IpLeaf::new, GroupCheck::check for each witness, then
  ip_theorem_queue, ip_theorem_threads or ip_theorem_run. It has no
  precondition. It ensures ip_proved(ip, vecs, e), which names only the
  IP, the vectors of the labels and the vectors that span E: there are a
  built model (build_ok), a linear map that is zero on E, and the
  quotient of <3,3,3> under that map, such that no solution over the
  labels has an instance with a completion. lemma_ip_proved gives these
  witnesses to lemma_ip_refuted (premise 2 of top.rs). The driver's
  --theorem calls ip_prove; --group-only and --jobs-only keep their own
  calls and prove nothing. 7 controls
  (verus_ckern/runs/ipenum_entry/controls.py): 6 rejected, each where
  its bug is (the leaf set up for other labels or for another E; the
  group marked as checked without a check; the theorem on another leaf
  or another model than those of the group check; true returned whatever
  the theorem returned), 1 accepted as planned (without the entry
  point's own test that every group element passed, which the theorem
  functions make themselves). At run time, spoiled witnesses or the E of
  another class give NOT proved. RUNS (verus_ckern/runs/ipenum_entry,
  run_all.sh: all 88 IPs through the entry point, 14 threads at nice 10,
  the shared counter): the 66 small classes, class 460 and the point are
  PROVED, with ipenum's nodes, leaves, check values and counts of the
  completion search in all 68 (theorem_small_point.log); the point took
  26.5 min and 5.29 CPU-h (ipenum in the route: 27.5 min, 4.75 CPU-h),
  the small classes 34 min and 3.63 CPU-h. The 21 large classes run
  through it since 15:15 and end about 04:30 on 2026-12-15. The run of
  the large classes with the build of ab40334 was stopped at 14:14 after
  13 classes, all PROVED with ipenum's nodes and check values, in favour
  of this run. STILL TRUSTED in a run: the driver reads the file, the
  vectors and E, so the theorem is about the IP as read; the definitions
  of the statement, Verus and the Rust compiler. 14:03 to 15:20, no
  failed Verus run. Committed and pushed on Greg's "Yes, commit and
  push".
- **STEP 3, STAGE 8: THE VERIFIED IPENUM PROVED ALL 88 IPS OF PARTS 2 TO
  4 (THE POINT, THE 21 LARGE CLASSES, THE 66 SMALL CLASSES) WITH
  IPENUM'S COUNTS, IN 161.3 CPU-H (IPENUM: 161.0); THE THEOREM OF AN IP
  RUNS ON THREADS INSIDE THE PROOF (2026-12-14, 13:00; matmul_f2
  session)**: Greg: "Let's go with a verified threaded theorem run, so
  the point and the 21 large classes can be proved in reasonable elapsed
  time; then stage 8". THREADS (verus_ckern/src/ip_threads.rs, 940
  verified lines; 920 items, 0 errors): each thread runs jobs of the
  split on its own search, with its own leaf on the main leaf's target
  (IpLeaf::from_parts), and refutes its own hard list; vstd spawn and
  join with Arc and ghost captures. The jobs come from a shared counter
  (ip_theorem_queue, the default; vstd atomic_ghost) or in fixed shares
  (ip_theorem_threads, --round-robin: thread t of n takes the jobs t, t
  + n, ...). The proof does not use the counter: each thread lists the
  jobs it ran, and the main thread checks at run time that every job is
  in a list. refine splits chosen heavy jobs again at a deeper depth,
  with a proof that the new list still covers every solution (run_job
  now takes a splitting leaf); the driver chooses the heavy jobs from an
  earlier job log (--refine; the choice needs no proof). 16 controls: 14
  rejected, each where its bug is, 2 accepted as planned. GATE
  (verus_ckern/runs/ipenum_threads): the final driver (counter, 12
  threads) PROVED the 66 small classes, class 460 and the point with
  ipenum's nodes, leaves, check values and completion counts
  (theorem_queue.log); with fixed shares the same 68 were PROVED before
  (theorem_threads.log). TIME on a quiet machine, 10 threads
  (timing_modes.txt): class 460: ipenum 30.5 and 30.2 s, the theorem
  with the counter 30.4 and 30.7 s (1.01 times ipenum's time), with
  fixed shares 33.3 and 33.6 s (1.10 times); class 303 with its 4 heavy
  jobs split again: 489 s with the counter, 633 s with fixed shares
  (4,032 s on one thread in stage 7; ipenum in the route 1,503 s, its
  longest job 1,489 s). STAGE 8 (verus_ckern/runs/ipenum_stage8): the 21
  large classes PROVED with the route's counts: 6,180,960,325 leaves,
  6,180,960,269 refuted inside the node limit, 56 over it and refuted
  with the limit 2,000,000,000, 127,772,690,511 kernel nodes
  (theorem_large.log); the route's orders and splits, with the 218 jobs
  over 300 s of the route's job logs split again 4 levels deeper; 20
  classes on 52 threads with fixed shares at nice 10, class 487 on 14
  threads with the counter (4.36 h, 50.2 CPU-h); 152.2 CPU-h and 12.5 h
  on the machine (ipenum in the route: 152.6 CPU-h and 16 h; class 485
  took 3.9 h there on 4.2 cores on average, 1.6 h here). The nodes of
  the search equal ipenum's totals in all 21 classes (nodes_check.txt):
  the builds of the night left out the nodes between the two split
  depths, and the script adds them; the route's log of class 487 has no
  total (the route split its last job by hand), so its reference is the
  top search's nodes plus the jobs' nodes, a sum that equals the total
  in the other 20 classes. With the point (5.2 CPU-h) and the small
  classes (3.8 CPU-h), the 88 IPs took 161.3 CPU-h. PREMISE 2 of top.rs
  now holds at run time for parts 2 to 4. THREE BUILDS ran, each of code
  that Verus had verified: 20 large classes with the build before the
  counter (914 items), class 487 with the counter build (920), the gate
  with the final build (920), which alone prints the check value. NOT
  PROVED: premise 1 (the reduction); premise 2 for parts 0 and 1
  (admis); the driver, which reads the files, finds the group's
  witnesses, and gives the same IP, model and leaf to the check of the
  group and to the theorem (I checked its calls against the
  preconditions by hand). A RUN OF THE 21 LARGE CLASSES WITH THE FINAL
  BUILD (counter, 14 threads, nice 10) started at 12:57; it will add
  their check values, and it ends about 01:30 on 2026-12-15. 21:52 on
  2026-12-13 to 13:00 on 2026-12-14, 1 failed Verus run. Committed and
  pushed on Greg's "Yes, commit and push, then do the verified entry
  point."
- **STEP 3, STAGE 7: THE ORBIT ARGUMENT VERIFIED, WITH THE GROUP
  CHECKED AT RUN TIME; THE THEOREM OF EACH IP PROVED AT RUN TIME: PREMISE
  2 OF TOP.RS FOR THE IPS OF PARTS 2 TO 4 (2026-12-13, 21:45;
  matmul_f2 session)**: Greg: "start stage 7" (stage 6 pushed as 4f49e2f
  at 20:00). ipenum lists only the canonical solutions, so each group
  element must keep the rows of the file with their capacities and map
  a solution whose instance has a completion to another; the files give
  only permutations of the labels. A prototype (examples/ipgroup.rs, not
  verified) found every one of the 1,933 permutations of the 88 IP files
  of the route to come from a symmetry of <3,3,3> fixing E (X -> A X
  B^-1, or A X^T B^-1 for half of them, which swaps the second and third
  factors); 6 small classes list fewer permutations than the symmetries
  induce (sound: less pruning). Verified (906 items): src/ip_sym.rs, the
  symmetry of the quotient target (P on the first factor through k
  functionals and lemma_quotient of stage 5, the swap, Q and R through a
  two-target form of sym.rs's lemma; check_sym, check_values at run time;
  sums and completions do not depend on the order of the terms);
  src/ip_orbit.rs: GroupCheck::check (the element is the lift of a
  permutation of the file that keeps the rows, with a witness row for
  each row; the symmetry maps each element's value to its image's),
  lemma_lfeasible_act, theorem_ip (the descent: a solution that is not
  canonical moves to a smaller set of its orbit, again a solution with a
  completion; the set read as a binary number grows and is bounded), and
  ip_theorem_run (the search on one thread, the hard list refuted by the
  kernel with the node limit 2,000,000,000, then theorem_ip: true only
  when no solution over the labels has an instance with a completion);
  lemma_ip_refuted gives premise 2 of top.rs for the IP's instances. 16
  controls: 15 rejected, 1 accepted as planned (no split); at run time
  --spoil-rows and --spoil-sym make every group element fail. RUNS
  (verus_ckern/runs/ipenum_stage7; examples/ipenum_v.rs --theorem,
  --group-only): the verified group check passed on all 88 IP files
  (1,845 group elements of the models; the point, 1,151 elements and
  417,198 rows, 115 s); the verified theorem (one thread a class)
  PROVED on the 66 small classes and on class 460, with ipenum's counts
  from the route, the 211 hard leaves of the small classes refuted with
  the node limit 2,000,000,000; 3.2 CPU-h in 73 min, classes 303 and 321
  4,032 and 4,377 s on one thread (the threads of stage 6 are outside the
  proof). Not proved: the driver (the file, the witnesses' search,
  passing the same IP and leaf to the check and the theorem). Next: a
  verified threaded run (vstd threads) for the point and the 21 large
  classes, then stage 8. 20:05 to 21:45, 4 failed Verus runs;
  ip_sym.rs 576 and ip_orbit.rs 933 verified lines (ip modules 8,194,
  crate 19,540). Committed and pushed 2026-12-13 on Greg's "And commit
  and push stage 7.".
- **STEP 3, STAGE 6: IPENUM'S SPLIT INTO JOBS VERIFIED: THE TOP SEARCH
  LISTS THE NODES OF DEPTH D, AND THE REPLAY OF A JOB'S PREFIX REBUILDS
  ITS STATE; SAME COUNTS AND SAME JOB LINES AS IPENUM ON THE 66 SMALL
  CLASSES AND ON CLASS 460 (2026-12-13, 16:25; matmul_f2 session)**:
  Greg: "Yes, commit and push, then go on with stage 6" (stage 5 pushed
  as 825bd72 at 14:58). verus_ckern/src/ip_job.rs: at depth D, dfs
  lists the prefix (IpLeaf::job), and the ghost set of leaves gets every
  sequence that extends it (an ISet: this Verus's Set holds only finite
  sets), so the proof that dfs misses no solution stays as it was;
  leaves_done also says that every member extends a job. IpSearch::ready:
  every depth up to the prefix holds the state of that part of the prefix
  (rows, pool, live list). replay_step is one step of ipenum's run_job:
  in the pool, a first copy or the next copy of the last element,
  canonical; neither the count test nor the look-ahead, as ipenum
  (child_rows takes a flag). run_split: every feasible canonical sequence
  extends a job. run_job: every feasible canonical sequence that extends
  the job is a leaf of the thread's search, and the search stays ready; a
  prefix that is not a node returns false, and no feasible canonical
  sequence extends it. run_jobs, run_split_search: the split search on
  one thread proves what run_search proves. The leaf also keeps ipenum's
  check value. 837 items; ip_job.rs 624 verified lines (ip modules
  6,606, crate 17,950); 18 controls: 17 rejected, 1 accepted as planned
  (the replay from the root). Not proved: the driver's threads (each
  calls run_job; the driver checks that every job ran once). RUNS
  (verus_ckern/runs/ipenum_stage6; examples/ipenum_v.rs takes --split,
  --threads, --job-stats): the 66 small classes at split 5 and class 460
  at split 6, against ipenum's records from the route: all 67 runs give
  its nodes, solutions, check value, kernel counts and hard leaves, and
  all 43,529 job lines equal ipenum's in every field but the seconds. The
  67 runs took 20.8 min (stage 5: 71 min); classes 303 and 321 ran at
  once beside the others, 1,140 s on 4 threads and 1,250 s on 5 (stage 5:
  3,774 and 4,251 s on one); each ends with one long job of depth 5 (in
  the route 1,489 and 1,498 s), so more threads do not shorten them; at
  split 7 their longest jobs took 615 and 630 s (split 5: 1,130 and
  1,247 s), and the two at once on 6 threads each took 773 and 926 s,
  with the totals and hard leaves of split 5. Class 460 at split 6 on 10
  threads: 30.2 and 30.5 s, ipenum 30.0 and 30.0 s (1.01x). 14:58 to
  16:25, 2 failed Verus runs. Next: stage 7, the theorem of ipenum in
  top.rs (the orbit argument, premise 2 for parts 2 to 4). Committed and
  pushed 2026-12-13 on Greg's "commit and push stage 6".
- **STEP 3, STAGE 5: IPENUM'S LEAVES VERIFIED: THE INSTANCE THROUGH THE
  MAP MODULO E, THE VERIFIED KERNEL AND THE HARD LIST; SAME COUNTS AS
  IPENUM ON THE 66 SMALL CLASSES AND ON CLASS 460 (2026-12-13, 12:55;
  matmul_f2 session)**: Greg: "Yes, commit and push, then go on with
  stage 5" (stage 4 pushed as 8e829c9). verus_ckern/src/ip_leaf.rs is
  ipenum's leaf with --complete --E. The map modulo E is given by k
  functionals (bit i of the image of a is dot(a, fx[i])), so it is
  linear; the setup computes them as ipenum computes lt and checks at
  run time that they send E to 0. quot_tt builds the quotient of <3,3,3>
  (row y of slice i is T(fx[i]) for i < k), the kernel's target.
  lemma_quotient: a decomposition (a, b, c) of a target gives the
  decomposition (q(a), b, c) of its quotient; lemma_coset: two vectors
  of one coset of E have one image. IpLeaf::leaf: the instance (the
  image of each element's label vector) goes to Kern::solve_noroot (new
  in kload.rs: solve without the root test, as ipenum calls ckern; with
  the root test class 150 takes 4,008,415 kernel nodes, ipenum
  4,010,028); a leaf that the kernel does not refute goes to the hard
  list. dfs takes the leaf (its predicates opaque in dfs, rlimit 40).
  theorem_leaves: for every solution over the labels whose elements are
  canonical, its instance has no completion on the quotient, or its
  elements are in the hard list. 825 items; ip_leaf.rs 986 verified
  lines (ip modules 5,797, crate 17,140); 17 controls: 16 rejected, 1
  accepted as planned (the root test first). RUNS
  (verus_ckern/runs/ipenum_stage5; examples/ipenum_v.rs takes --complete
  --E, --maxnodes, --hard-out): all 67 runs (the 66 small classes and
  class 460, the route's options) give ipenum's solutions, refutations,
  leaves over the node limit, kernel nodes and hard files; the 66 small
  classes: 16,528,928 solutions (Tomar's leaves), 16,528,717 refuted, 211
  over the node limit, 5,874,532,316 kernel nodes; class 460: 2,037,189
  refuted, 50,551,201 kernel nodes; class 460 on one thread 141.0 s,
  ipenum 139.4 s. The 67 runs took 3.0 CPU-h in 71 min: 65 classes
  within 9 min, then classes 303 and 321 alone, one core each (3,774 and
  4,251 s). Greg saw the idle cores; the sessions now share a load file
  (machine_load.md in the side-session notes), and stage 6 (the split)
  lets one class use every core. 11:15 to 12:55, 4 failed Verus runs.
  Next: stage 6, the jobs (the split at depth D and the replay of a
  prefix). Committed and pushed 2026-12-13 on Greg's "Yes, commit and
  push, then go on with stage 6".
- **STEP 3, STAGE 4: IPENUM'S MODEL BUILT BY VERIFIED CODE FROM THE IP
  FILE; ITS FEASIBLE SEQUENCES ARE EXACTLY THE SOLUTIONS OVER THE LABELS
  (2026-12-12, 23:50; matmul_f2 session)**: Greg: "Yes, commit and
  push, then go on with stage 4" (stages 1 to 3 pushed as 71af320).
  verus_ckern/src/ip_build.rs: `build` does ipenum's load_model after
  the parse (bounds of the labels, copies in the run's order, rows that
  can bind, the group lifted to the copies, gsuf, above, pool0).
  theorem_lfeasible: the elements of every solution over the labels
  (every row of the file within its capacity) are a feasible sequence;
  theorem_efeasible: every feasible sequence is the elements of the
  solution that counts its copies (rows of one label and rows that
  cannot bind included). The build refuses what ipenum refuses, and a
  label out of range or twice in a row, a group element that is not a
  permutation, a negative capacity in a row of one label (ipenum reads
  0); none in the route. The dedup of the group is not part of the
  proof (a control that keeps repeats verifies). 789 items; 1,747
  verified lines (ip modules 4,778, crate 16,040); 17 controls: 16
  rejected, 1 accepted as planned. RUNS (verus_ckern/runs/ipenum_stage4,
  examples/ipenum_v.rs now uses the verified build; --check-model keeps
  the copy of load_model to compare): all 88 IPs of the route with the
  route's orders give a model equal to ipenum's in every field (point:
  417,198 rows, 252 elements, 415,988 rows that can bind, 1,151 group
  elements, built in 0.02 s); the search equals ipenum on 67 of 67
  with the group (class 460: 10,989,005 nodes, 2,037,189 solutions)
  and on 66 of 66 small classes without it (class 303: 167,269,565
  nodes, 58,389,929 solutions). 23:21 to 23:50, 4 failed Verus runs.
  Next: stage 5, the leaves (instance mod E, Kern::solve, the hard
  list). Committed and pushed 2026-12-13 on Greg's "Yes, commit and
  push, then go on with stage 5".
- **STEP 3 STARTED: IPENUM'S SEARCH VERIFIED WITH VERUS, CANONICITY
  TEST INCLUDED; SAME NODES AND SOLUTIONS AS IPENUM ON THE 66 SMALL
  CLASSES AND ON CLASS 460 (2026-12-12, 21:40; matmul_f2 session)**:
  Greg: "Start step 3: verify the ipenum programs with Verus". The route
  runs one ipenum, classes/ipenum.rs (point and class raises; --split,
  threads, --complete --E, --maxnodes, --hard-out; never --dual).
  verus_ckern/PLAN_ipenum.md: 8 stages; 1 to 3 done. STAGE 1
  (ip_bits.rs, ip_spec.rs, ip_seq.rs): 256-element sets as the route's
  builds, count_ones = number of set bits (from vstd's nat_count_ones),
  a strictly increasing sequence inside a set has at most its count of
  terms; the IP over elements (first-copy rule, row capacities). STAGE 2
  (ip_search.rs): candidates, forb, pool, count test, rows that can
  still bind and the look-ahead; dfs proved complete. STAGE 3
  (ip_canon.rs): sets ordered by the least element of the symmetric
  difference, canonical = no listed g gives a smaller image; first_diff;
  canon_child with a proof for each of ipenum's cases (the in_image case
  needs a pigeonhole step: |g(S)| = |S|); dfs proved to reach every
  feasible canonical solution. 741 items; 3,031 verified lines in the
  ip modules (crate 14,292); 7 + 9 negative controls rejected. RUNS
  (verus_ckern/runs/ipenum_stages_1_3, examples/ipenum_v.rs with a copy
  of ipenum's load_model): equal nodes and solutions with ipenum on all
  66 small classes, with and without their group (up to 167,269,565
  nodes without the group, class 303), and on class 460: 10,989,005
  nodes and 2,037,189 solutions, his leaves. 21:00 to 21:40, 14 failed
  Verus runs. Next: stage 4, the model from the parsed IP. Committed
  and pushed 2026-12-12 on Greg's "Yes, commit and push, then go on
  with stage 4".
- **THE VERIFIED KERNEL PROVES ITS FOUND SCHEMES, AND THE RANK BOUND IS
  STATED IN VERUS FROM TWO NAMED PREMISES (2026-12-12, 20:50; matmul_f2
  session)**: Greg: "Yes, prove the found side and write the top theorem"
  (after he asked whether there is a Verus statement of the rank bound,
  and a proof that the code refutes rank r or builds a scheme). FOUND
  SIDE: the leaf copies its pairs into sol_b and sol_c (ckern's sol);
  solve now proves verdict 3: the scheme gives T(X) for every functional
  X, and it is a decomposition of T when every slice whose unit vector is
  not below xl is zero (always for xl = 512); 612 items, 0 errors at the
  first run; 7 negative controls rejected. TESTS
  (verus_ckern/runs/found_side): ckern's 20 scheme-print tests and the 1,253
  leaves of class 436 through vs_ckern (now with --E, --maxnodes and a check of every scheme): equal
  verdicts and node counts everywhere; 102 schemes, all pass the check of
  the 729 entries and equal ckern's (83 in the plane-cap leaves of class
  436, 10,322,967 nodes). TOP THEOREM (verus_ckern/src/top.rs): is_mm3,
  decomp_of, rank_le and rank_ge_23 in Verus; theorem_rank_ge_23 from
  premise 1, reduction(parts) (a decomposition of <3,3,3> into at most 22
  terms with no zero factor gives a completion of an instance of one of
  the 5 parts of the route), and premise 2, refuted(parts(p)) (no
  instance of part p has a completion). Proved: lemma_drop_zero_terms;
  check_mm3 with lemma_target_mm3 (ckern's tt passes, all 729 one-entry
  changes fail); refute_all and refute_all_mm3 (premise 2 for a list of
  instances). Open: premise 1 (Tomar's mathematics, checked in his Lean
  development for his route with the line cap and the L479 tier, and the
  enumerations of admis, the ipenum programs and decode_lean_ip.py), and
  the drivers' share of premise 2. 628 items; 10 negative controls
  rejected; 594 verified lines more (11,256); 22 minutes, no failed
  Verus run. Committed and pushed 2026-12-12 on Greg's "Yes, commit and
  push".
- **CKERN SHARES THE INSTANCES OF A FILE AMONG ITS THREADS: THE 22 HARD
  FILES OF THE ROUTE TAKE 415 S OF WALL TIME, NOT 1,787; SAME NODE FILES
  EVERYWHERE (2026-12-12, 14:43; matmul_f2 side session, Greg: "Yes,
  make ckern share small files across all threads")**: kernel/README.md,
  section "One instance at a time"; records
  kernel/runs/share_threads_2026-12-12/. CHANGE: par_map in
  kernel/ckern.rs hands out one instance at a time (was 64, so a file of
  at most 64 instances ran on one thread: 21 of the 22 hard files of the
  route; e303, 92, on two). TESTS AND REGATE (run.sh, run.out; old
  binary = 2cb9670): T, the 20 tests of the scheme print on 14 threads:
  node files and SCHEME lines as before, check_scheme_lines.py ok. A,
  the four families of the 2026-12-09 gate on 10 threads, 3 rounds of
  both binaries: node files equal to that gate's, the 83 schemes of
  cap436_hard printed in every run. B, leancal's three families on 1
  thread: node files equal to leancal's. C, the 22 hard files on 14
  threads one after another, as in the route: "instances" and "nodes"
  lines as the full runs, node files as with 1 thread. WALL TIME: the 22
  files 1,787 s -> 415 s; the 7 plane files 689 -> 233 s (a new run of
  the route 7.6 min shorter), the 15 small 1,098 -> 182 s; c485 506 ->
  183 s (its largest instance has 35% of the nodes, about 177 s alone);
  files of one instance unchanged; A: cap436_hard 3.5 -> 2.6 s,
  class485_line 0.70-0.91 -> 0.45-0.47 s. COST: on 1 thread none
  (class460_20k 7.292-7.295e9 instructions against 7.293-7.296e9, 0.48
  s); on A user times within 3%, instructions within 0.5%; a file that
  ran on one thread uses more CPU time: same-day A/B on c420 and e321 on
  14 threads, instructions equal within 0.05%, cycles +5-7% and +15-16%,
  user time +17-19% and +31% (likely the E-cores and the lower clock
  with all cores busy, not measured one by one); the 22 files take 1,869
  s of user and system time, against 1,818 s in the full runs; at most
  about 0.16 CPU-h more.
- **CKERN PRINTS AND CHECKS TWICE EVERY SCHEME IT FINDS; LADERMAN AND
  CONTROL TESTS AND THE REGATE ON ALL 22 HARD FILES OF THE ROUTE PASS,
  NO COST (2026-12-12, 12:00; matmul_f2 side session, Greg: "Yes, add
  the print to ckern.rs too")**: kernel/README.md, section "Printing a
  found scheme"; records kernel/runs/scheme_print_2026-12-12/. CHANGE:
  kernel/ckern.rs prints "SCHEME n line L terms R E e1,e2,..
  kernel-check ok IsDecomp-mod-E-check ok: a:b:c .." (with --target:
  "target FILE .. target-check ok") on stderr and with --schemes-out F
  in F, at most 100 lines, then a count line; L = the instance's line,
  a = its values as read (9-bit, not reduced mod E). Second checks:
  is_decomp_mod (ipenum's) and the new is_decomp_target (the terms sum
  to the XOR of the target file's lines "x y z"). Gate at every start:
  ipenum's 5 cases plus 2 (Laderman against the 27 lines of <3,3,3>
  accepted, one bit changed refused). TESTS (run_tests.sh, 22, new and
  pre-print binaries): Tomar's 13 positive controls (lader.a as <3,3,3>
  and with --E 0, pos0-pos11 with their targets: 1 scheme each, nodes
  = runs/positive_controls_13.out) and ipenum's LA tests (R 23: 25
  nodes; the 23 drop-one sets refuted, 4; <1> R 22: 32, also with odd
  v as v xor 1; <1,2> R 21: 4,516,450; <1,2,4> R 20: 39): every scheme
  printed, both checks ok, check_scheme_lines.py ok, node files of new
  and old equal. REGATE (regate.sh): A, the four families of the
  2026-12-09 gate on 10 threads: node files equal to that gate's,
  against leafreasons no verdict or refuted node count differs; the 83
  schemes of the cap-436 leaves printed and checked. B, leancal's three
  families on 1 thread: node files equal to leancal's (class460_all by
  sha256). C, the route's 22 hard files (56 + 211 solutions, flags of
  the full runs, 1 thread): "instances" and "nodes" lines of both
  binaries equal to the full runs (267 refuted, 662,262,647 nodes, no
  scheme); the first run (E-cores, 4 at once, 90 min limit) stopped
  after 10 files, PARTS=C did the other 12 on the P-cores in 4 min.
  COST (cost_extra.sh and the regate logs): start +8M instructions (the
  gate, ~2M cycles); class460_20k +0.2-0.3% instructions in 3 rounds,
  cycles and user time overlapping; route files new/old instructions
  1.000003-1.00033, cycles 0.996-1.005. SIDE FINDING: par_map's chunk
  of 64 runs a hard file of at most 64 instances on one thread (21 of
  the 22; e303, 92, ran on two); c485 took 506 s on one thread in the
  full run (fixed: one instance at a time, entry above). Committed and
  pushed as 2cb9670.
- **THE VERIFIED KERNEL IS WITHIN 1% OF CKERN: GAP CLOSED, ALL
  VERIFIED, SAME NODES (2026-12-12, 10:33; matmul_f2 session)**: Greg:
  "Yes, commit and push, then close the gap" (and asked whether the Verus
  overhead is not ghost code that is erased: it is; the gap was in the
  executable code). README of verus_ckern, section "Closing the gap";
  PLAN.md stage 9 and changes 7, 12, 15 to 17; effort_log.txt. CAUSES
  (profiles with sample, examples/one_kern.rs): allocation 9% of the time
  on class 460 and 4% on the full tensor (classify's two vectors per
  call, the root test's copies of Info and masks, load's five vectors per
  instance); the loops over a term's functionals read the list through
  the kernel, which owns its target, so the compiler re-read the list's
  address after each store (ckern reads its target through a shared
  reference). FIXES, all verified (603 items, 0 errors, 6.5 s): classify
  fills lists given by reference, count and list lend it the kernel's
  lists for one call (mem::swap); the root test lists functionals by
  index into the same lists; load fills in place; the four bookkeeping
  loops are helpers that take the list as a reference of their own, as
  flip does. A first form (lists read through the kernel in count) was 7%
  slower on the full tensor; 8 variants without proofs found the fast
  form. RESULT (vk/ck, least of 3 interleaved rounds): full tensor 1.011
  (was 1.043-1.052), class 460 1.008 (was 1.109-1.120); all of class 460
  (306,094 instances, 4,083,291 nodes in both) 12.18 s against 12.10 s,
  0.7% (was 9.9%). Same verdicts and node counts on all three families.
  8 planted bugs rejected; removing a filter (sound weakening) accepted,
  correctly. 256 verified lines more (10,662); 38 minutes. Committed and
  pushed 2026-12-12 on Greg's "Yes, commit and push".
- **IPENUM PRINTS AND CHECKS TWICE EVERY SCHEME ITS COMPLETION SEARCH
  FINDS, MODULO E; LADERMAN TESTS WITH E OF DIMENSION 0 TO 3 AND THE
  REGATE PASS, NO COST (2026-12-11, 23:45; matmul_f2 side session,
  Greg: "Add the scheme print to ipenum too")**: classes/README.md,
  section "Printing a found scheme"; records
  classes/runs/scheme_print_2026-12-11/. CHANGE: classes/ckern_lib.rs
  is now the same file as admis/ckern_lib.rs (Solver::sol, sol_ok);
  classes/ipenum.rs prints "SCHEME n LABEL terms R E e1,e2,..
  kernel-check ok IsDecomp-mod-E-check ok: a:b:c ..." (LABEL `job J`
  or `top`; a = the matrices of the solution, b and c from the kernel)
  on stderr and with --schemes-out F in F, at most 100 lines.
  is_decomp_mod = IsDecomp of lean/RootSound/Tensor.lean weighted by
  every P with <P,e> = 0 on E (all 512 tried): sum_s <P,a_s>
  b_s(j',k) c_s(k',i') = [k = k'] P(i',j'), which holds exactly when
  the terms and <3,3,3> differ by a tensor with first factors in E;
  E = {0} gives IsDecomp. A gate before every --complete search
  (Laderman LA/LB/LC: accept with {0}, refuse one bit changed, accept
  without the a = 1 term modulo <1>, refuse that with {0} and <2>).
  TEST (make_laderman_ips.py, run_laderman_test.sh): IPs from LA with
  one solution each: E = {0} R 23 (labels top and job 0, 25 nodes),
  R 22 (the 23 drop-one sets, all refuted, 4 nodes), <1> R 22 (32; as
  cosets of <1>, 53), <1,2> R 21 (4,516,450 nodes, 19.7 s), <1,2,4>
  R 20 (39): every expected scheme printed, both checks ok;
  check_scheme_lines.py (sum + <3,3,3>, each (y,z) fiber in E by
  elimination; first factors = the IP's solution) ok on all 6; old and
  new binaries equal in every count. A first test modulo <161,68,10>
  (class 460's E, holding none of LA: 23 terms against the class's 19)
  did not finish in 2 min and was replaced. REGATE (regate_ab.sh,
  compare_jobs.py, 10 threads, flags of the full runs): class 460
  whole (twice each), class 420 jobs 6756-6758 (3 hard), small class
  e159 whole (1 hard), point jobs 0-99: all 10 runs give the full
  runs' job lines in every field but the seconds; hard files equal and
  inside the full runs' files; no scheme, schemes file empty. A/B:
  instructions equal within 0.01%, CPU within 3% both ways (class 460:
  142.25 / 143.32 new against 143.72 / 147.44 old). NOT DONE:
  kernel/ckern.rs, the standalone kernel that takes the hard
  solutions, still only counts a find and checks it (verify). Nothing
  committed.
- **ALL OF CKERN VERIFIED WITH VERUS: THE VERIFIED KERNEL GIVES CKERN'S
  VERDICTS AND NODE COUNTS ON THE GATE FAMILIES, 4 TO 12% SLOWER
  (2026-12-12, 01:17; matmul_f2 session)**: Greg: "Yes, commit and push,
  and verify all of ckern". Plan in verus_ckern/PLAN.md (stages 1-8),
  README section "All of ckern". THEOREM (postcondition of Kern::solve):
  results 0 (hyperplane count), 1 (root test), 2 (search) mean no b, c of
  nonzero 9-bit vectors make (a, b, c) a decomposition of the target
  (is_decomp32 on the 81 rows that Target::new forms from tt; r <= 32).
  Proved from the definitions: Info and its masks, rank subadditivity
  (count test), row rank = column rank, the tight rule on both sides,
  c.x = 1, the slack-1 rule, the caches per level (ghost snapshots of the
  residuals per level), the order of equal first factors (every
  decomposition can be sorted), the GL3 symmetry at depth 0 (the action
  maps decompositions to decompositions; run-time checks give the facts
  the proof needs and turn the symmetry off if one fails). 592 items,
  5.7 s of Verus; 10,406 verified lines (with both pilots) for ckern's
  942, about 11 per line; 1 h 36 min of my time (23:41-01:17), about 45
  failed runs. Negative controls in every stage, all rejected. RUNS
  (examples/vs_ckern.rs, symmetry on): full_tensor_3k 3,000 instances,
  64,060 nodes in both, ckern 0.574 s, verified 0.607 s; class460_20k
  20,000 instances, 189,937 nodes in both (the gate's numbers), 0.505 s
  against 0.565 s; class460_all 306,094 instances, 4,083,291 nodes in
  both, 11.49 s against 12.63 s; every instance the same verdict and node
  count; the full tensor x6 interleaved: 3.38-3.40 s against 3.54-3.58 s.
  #[inline(always)] on the hot small functions took the ratio from 1.20
  to 1.05. 14 code changes from ckern, listed in PLAN.md, none changes a
  result. The proofs and the ghost fields compile to nothing; the time
  difference comes from the executable code (new vectors at each node,
  functions split for the proofs, copies in the root test). NOT VERIFIED:
  sol and sol_ok (the check of a found scheme), the drivers (admis,
  ipenum, classes). Committed and pushed 2026-12-12 on Greg's "Yes, commit
  and push, then close the gap"; the gap was closed at 10:33 (entry
  above): within 1% of ckern.
- **VERUS PILOT 2: A REDUCED SEARCH PROVED COMPLETE IN 7 MINUTES, 993
  VERIFIED LINES (2026-12-11, 23:15; matmul_f2 session)**: Greg: "Yes,
  commit and push, and start the second pilot". The search keeps ckern's
  residuals and count test, without caches, choice of term, symmetry or
  candidate filters (verus_ckern/src/search.rs): terms in order, every
  pair (b, c) of nonzero 9-bit vectors. THEOREM (dfs at depth 0): false
  means no b, c of nonzero 9-bit vectors complete the first factors a to
  a decomposition of the target (81 rows; r <= 15, because the term
  masks are u16). tensor.rs: decompositions, the contraction T(X), the
  residuals; for a decomposition, the residual after d terms is the sum
  of the terms from d on. dimgen.rs: the dimension lemma for masks with
  any support, and rank subadditivity (the soundness of the count test).
  206 items, 1.3 s; 5 failed runs. Negative controls rejected: a false
  contraction, a prune at rank >= u, a branch that starts c at 2. cargo
  test --release --offline (proofs erased): 3 runs pass (a 2-term target
  found and checked against the target, two refutations at the root).
  Estimate for all of ckern: one to three days of my time, 12,000 to
  15,000 verified lines; admis and ipenum larger; the canonicity proof
  unmeasured. Greg then: "Yes, commit and push, and verify all of
  ckern".
- **VERUS PILOT ON CKERN: 78 OF ITS 942 LINES AND ONE PRUNING RULE
  VERIFIED IN 16 MINUTES OF MY TIME; ABOUT 10 VERIFIED LINES PER LINE OF
  CODE (2026-12-11, 22:40; matmul_f2 session)**: Greg: "Yes, start a
  pilot that verifies ckern with Verus, to measure how much effort each
  line takes." Folder matmul/r22/tomar_port_2026-12-08/verus_ckern
  (README, effort_log.txt, build.sh; Verus 0.2026.11.22.1ce6a59 at
  ~/tools/verus, --no-cheating). VERIFIED: the 512-bit set operations
  (bits.rs); rank9 against an echelon-family witness; Info::pre_x (Res x
  = b for b in the span of the column family); flip (the residual
  update); the dimension lemma (an independent family below bit n has at
  most n members, also with zero entries skipped); the tight rule on the
  row side (rows of R combinations of u vectors c and rank u: every c in
  the row space of R); positive controls (concrete instances meet the
  preconditions of both lemmas). 134 items, 1.2 s of Verus, 1,336
  verified lines without blanks and comments, 11 failed runs (bit
  operations opaque outside bit-vector mode, trigger terms, shifts of 0,
  compute_only needs spec functions). About 10 verified lines per line
  of code; one rule took about 460 lines of mathematics. Three code
  differences (rank9's break as a flag, flip through Vec::set, u16 shift
  amounts): time them against ckern before any replacement. ESTIMATE for
  all of ckern: 12,000 to 15,000 verified lines; the search-level proof
  (dfs misses no completion, with the level caches and the symmetry) is
  not measured: a second pilot on a reduced solver would measure it. Not
  committed.
- **ADMIS PRINTS AND CHECKS TWICE EVERY SCHEME THE COMPLETION SEARCH
  FINDS; LADERMAN TEST AND REGATE PASS, NO COST (2026-12-11, 22:10;
  matmul_f2 session, Greg's earlier "Yes, add the print after the GPU
  run")**: admis/README.md, section "Printing a found scheme";
  records admis/runs/scheme_print_2026-12-11/. CHANGE: the kernel copy
  admis/ckern_lib.rs keeps the terms of a found scheme (Solver::sol,
  filled where dfs sets found; sol_ok = its check against t.tt);
  admis.rs prints "SCHEME n job J terms R kernel-check ok IsDecomp-check
  ok: a:b:c ..." (factor = 9 characters, character 3r+s = entry (r,s))
  on stderr and with --schemes-out F in F, at most 100 lines;
  is_decomp = IsDecomp of lean/RootSound/Tensor.lean, independent of the
  kernel; the current job is now set in the CPU loop and the GPU's
  Leaves and Sub work; new mode `admis complete SETS [--maxnodes N]`
  (gate: is_decomp accepts Laderman = LA/LB/LC of Tomar's
  lean/R22B/Corollaries.lean and refuses a copy with one bit changed).
  TEST (laderman_sets.txt): LA's 23 first factors complete in 25 nodes,
  both checks ok, and check_scheme_lines.py confirms IsDecomp from the
  printed text with first factors = LA; the 23 drop-one sets are all
  refuted (19 hyperplane count, 4 root test). REGATE (regate_ab.sh, 2
  threads, flags of nocap_full): job 515 CPU x4 and jobs 515 + 5357
  with --gpu x2: all 8 lines equal nocap_full.jobs but the seconds; no
  scheme, the schemes file empty. A/B against gpu_full/admis_bin,
  interleaved: CPU user+sys 70.61 / 73.07 (new) against 72.68 / 73.00
  (old); with the GPU 21.30 against 21.57; under 3% both ways = no cost.
  Job 515 on its thread: 2.4 s with the GPU, 53-55 s without. NOT
  TESTED: a find inside the search itself (none can exist at rank 22);
  its path is the same report_scheme call as in `complete`.
  classes/ckern_lib.rs is unchanged and now differs from the admis copy
  by sol/sol_ok only. Nothing committed (each commit and push needs
  Greg's go).
- **CASE II WITH THE GPU IN FULL: GATE OK ON ALL 5,406 JOBS; 7 H 18 MIN,
  56.25 CPU-H AND 5.05 GPU-H, AGAINST 21 H 07 MIN AND 289.3 CPU-H
  WITHOUT THE GPU (2.89 TIMES LESS WALL TIME, 5.14 TIMES LESS CPU). THE
  ROUTE WITH THE GPU: 217.5 CPU-H AND 5.05 GPU-H (2026-12-11, 21:30;
  matmul_f2 session)**: admis/runs/gpu_full (README there;
  admis/README.md, section "The full run of case II with `--gpu`").
  run.sh = the command of nocap_full + --gpu, 14 threads, binary 4
  (its three sources equal admis.rs, gpu_lib.rs and ckern_lib.rs now);
  started by start_after_chain.sh at 13:45:22, exit 0 at 21:03:25.
  GATE (gate.sh): nocap_gate.sh ok (5,406 jobs once; 470,028,396 final
  sets, all refuted, 0 satisfiable, 0 over the limit; 75,177,701 respect
  the 441 rows = his) AND all 5,406 lines equal to nocap_full.jobs in
  every field but the seconds. The nodes of every depth (157,628,740,607
  in all) and the check values 0acae5cfebfcd27f (final sets) and
  7b8c9ae8ac2810ab (441 rows) are equal; only the columns of children
  tried and of rejections differ (with --gpu they count the CPU's work
  only). TIMES: real 26,283.71 s; user 201,908.69 + sys 578.18 =
  202,486.87 CPU-s; GPU 18,170.6 s (69% of the wall); thread-s 205,517.7
  (1,061,610 without the GPU); 7.7 cores busy on average (13.7 without
  the GPU). GPU: 1,063,546 subproblems in 346 batches; 2,881,300,047 of
  the 2,896,155,411 sets; 1,750,099 dispatches, 98,313 of them run again
  with fewer nodes; 0 subproblems on the CPU, 0 failed. Memory: 15.3 GB
  resident, 21.7 GB peak footprint (the GPU arena is 12 GB). The CPU was
  busy at the start (13.7 cores at 13:48, GPU 80%) and nearly idle at the
  end (under 0.2 cores after 20:50, GPU 94-97%). Other load was not
  logged; this session ran a zstd compression on the E-cores at
  background priority, 20:56-20:58. THE ROUTE WITH THE GPU: 0.29 (cases
  I and I') + 56.25 (case II) + 4.75 (the point) + 3.61 (66 small
  classes) + 152.6 (21 large classes) = 217.5 CPU-h, plus 5.05 GPU-h
  (214.8 CPU-h without the stopped first run of job 639). NEXT for the
  wall time: 217.5 CPU-h need at least 15.5 h on 14 cores; the class
  raises (CPU only) can run beside the GPU run of case II and fill the
  idle cores, and the tails of the classes need a deeper split (as job
  639). Commit 64c3beb (2026-12-11 20:58, on Greg's go: the route
  without the GPU, the class job logs as .zst) is not pushed; this run's
  folder is not committed yet. Next by Greg's earlier yes: the print of
  a found scheme in admis.
- **THE ROUTE HAS RUN ONCE IN FULL, WITHOUT THE GPU: 450.6 CPU-H AND
  ABOUT 38 H ON THE M4. THE 21 LARGE CLASSES: ALL 21 GATES PASS, HIS
  6,180,960,325 LEAVES CLASS BY CLASS, EVERY ONE REFUTED, 152.6 CPU-H;
  CASES I AND I' WITH COMPLETIONS: HIS 3,580 AND 146,319, EVERY ONE
  REFUTED (2026-12-11, 14:00; matmul_f2 session)**: THE CHAIN
  runs_after_nocap.sh (2026-12-10 21:04:34 to 2026-12-11 13:45:13, 14
  threads): the point (21:32 done, earlier entry), then
  classes/run_classes.sh (21:32:07 to 13:38:41), then
  admis/runs/small_cases_complete.sh (13:38:43 to 13:45:13). THE 21
  CLASSES (classes/README.md, last section; classes/runs/full/results.txt):
  per class a pilot of up to 3 orders (least CPU a solution), the class
  with --complete (limit 1e6 inside), ckern on the solutions over the
  limit (limit 2e9). Gates: every class solutions = his leaves
  (runs/his_totals_per_class.txt), all refuted, none completed; 56 over
  the limit inside (420: 30, 485: 19, 470 and 490: 2, 455, 465 and 487:
  1), all refuted by ckern; sum 6,180,960,325 = his. COST 549,378 CPU-s
  = 152.6 CPU-h: class runs 547,185, pilots 1,504, ckern 689; line
  classes 487 52.9, 490 48.4, 485 16.5 CPU-h (77%), 18 planes 34.2;
  127.8e9 completion nodes inside, 20.7 a solution, 89 us a solution.
  Estimates were 110-130 (2026-12-09) and 160-225 (2026-12-11 morning).
  ELAPSED 16 h 07 min, 9.5 of 14 cores busy on average: tails of a few
  big jobs (485: 4.2 cores on average, 455: 4.5); with all cores busy,
  about 11 h. JOB 639 OF 487 (classes/runs/full/j639/, README there): at
  13:05 54,906 of 54,907 jobs done, job 639 alone on one thread for
  about 2.5 h, 2 to 4 h left (Greg's standing rule: relaunch tails
  fanned). j639/ipenum_dump.rs (copy of classes/ipenum.rs with
  --dump-job/--dump-depth/--dump-out) wrote its 6,050 nodes of depth 9
  (785 nodes above); the class run's binary ran them with --prefixes on
  13 threads, 13:14:01 to 13:38:00, 18,362 CPU-s: 138,077,035 solutions
  = his total less the other jobs, all refuted, 437,208,200 nodes, check
  value 9074c56ca0122c53. GATE OF THE METHOD first: jobs 637, 636, 649,
  642 cut at depths 7 and 8 (636, 649 also 9), sums equal to the job
  lines in nodes, solutions, check value, refuted, satisfiable, over,
  completion nodes, 10 of 10 (j639/check_on_finished_jobs.txt; the check
  value of a job is a wrapping sum over its leaves, so it adds). SPLICE:
  j639/splice.sh appended one line with the sums (12th field
  parts:j639/c487_j639.jobs) to c487.jobs, then TERM to the first run
  (its CPU 172,106 s includes about 9,600 s on job 639);
  run_classes.sh then wrote 487 GATE ok. CASES I AND I' (admis/README.md,
  new section; admis/runs/small_cases/): binary built from the GPU run's
  sources (equal to it but for LC_UUID and signature). Case I 6,975,195
  nodes, 20,880 leaves, 3,580 pass the root test, all refuted, 67 CPU-s;
  case I' 217,399,436 nodes, 939,185 leaves, 146,319 pass, all refuted,
  991 CPU-s (tail: 2-3 of 107 jobs of depth 3; use --split 5 next time).
  THE ROUTE MEASURED: case II without the line cap 289.3 + point 4.75 +
  66 small classes 3.61 + 21 large classes 152.6 + cases I and I' 0.29 =
  450.6 CPU-h (447.9 without the stopped first run of job 639); about 38
  h wall (21.1 + 16.7; the small classes ran beside case II). Under
  Greg's 500. Not a proof: no certificates, no checker; counts equal to
  his are the evidence. NEXT: case II with the GPU
  (admis/runs/gpu_full/, started by itself 13:45:22, 14 threads, GPU
  device utilization 79%, first job lines equal to nocap_full);
  gate.sh when it ends.
- **THE RANK-ONE PHASE OF THE RANK-22 SEARCH RUNS ON THE GPU, INSIDE
  ADMIS (`--gpu`): THE JOB LOG LINE FOR LINE ON 50 JOBS; THE GPU
  SEARCHES ABOUT 100 NS A NODE (2026-12-11, 01:10; matmul_f2 session)**:
  Greg, 2026-12-10 22:15: "Did you find a way to do some of it on the
  GPU?" Answer: no, nothing ran on the GPU. Then: "Yes, prototype it."
  and at 23:40 "Integrate the GPU search into admis". THE PART: admis
  takes rank 3, 2, then rank 1; the rank-one phase (dfs_tail) holds
  almost all nodes (job 4: all but 5 of 12.2e6), its candidates are bits
  14..62 of one word, a row is a word with what is left of its capacity.
  A SUBPROBLEM is a node of that phase whose live list (group elements
  that can still make a completion non-canonical) has at most 64
  elements; the list only shrinks along a path. In 15 sampled jobs every
  node of the phase lies below one (gpu/runs/probe3). Canonicity below
  it = no live element, as a permutation of the 64 bits, maps the
  rank-one part to a smaller one (the live elements fix the rank-3/2
  part, their first difference lies in the rank-one class); tested from
  scratch for each child, it rejects the same children as admis's
  first-difference test (gate). THE SPLIT (gpu/runs/split/summary.txt;
  jobs 4, 105, 515, one thread): leaf work (root test, completions) 65%,
  27%, 5% of a job; weighted by the three parts of the frontier the
  search is about 80% of the stage (about 235 of 289 CPU-h), the leaf
  work 20%. THE PROTOTYPE (gpu/: make_probe.py writes admis with a probe
  that dumps subproblems with the nodes, sets and check value admis
  counts below them; tailgpu.rs = a CPU reference and five Metal
  versions): a thread a node reading the subproblem's rows (3,400 ns a
  node, slower than a CPU thread); a list for every node (arena fills,
  batches shrink); a region of the arena per level (gpu4: two kernels,
  140 GB/s, reads a node's list once per child); gpu5: one SIMD group a
  node, lanes over 32 consecutive rows, each row read once for all
  children, four passes (forbidden candidates, look-ahead, two-row
  bound, the children's rows by a prefix sum). Jobs 4 / 105 / 515: CPU
  one thread 18.3 / 28.5 / 53.5 s, gpu5 0.94 / 1.15 / 1.93 s wall (0.58
  / 0.74 / 1.50 s GPU); the stream test reads rows at 200-220 GB/s. GATE
  of the prototype: 15 jobs (4, 105, 515, three random moderate jobs and
  one big job per part), 3,387 subproblems, 367,264,967 nodes, 7,212,565
  sets: nodes, sets and check values equal subproblem by subproblem. THE
  INTEGRATION (admis/gpu_lib.rs, admis.rs): CPU threads search job tops
  and hand subproblems to a queue; one thread feeds the GPU in batches;
  the kernel also writes every set (the word t0 | X); CPU threads do the
  leaf work on the sets; a job's line is written when its top,
  subproblems and sets are done, same fields; --gpu-steal lets an idle
  CPU thread search a subproblem; a failed GPU batch fails its jobs only
  (no line, the run goes on). GATES (admis/runs/gpu_2026-12-11/,
  gpu_gate.sh): every line equal to nocap_full.jobs but the seconds on
  jobs 4, 105, 515, 500-531 (twice, with and without stealing, then with
  the tuned build), and the 15 sampled jobs (2.15e9 nodes, 66.3e6 sets);
  without --gpu the changed program gives job 515's line; with a 1 MB
  arena three jobs fail and the run goes on. The source builds the
  binary of the last gates byte for byte. TIMES, LOADED MACHINE (the
  class chain on 14 threads), 3 CPU threads: jobs 500-531 575 s wall,
  1,338 CPU-s, 197 s GPU against 10,164 thread-s without the GPU; the 15
  jobs 1,973 s, 4,825 CPU-s, 214 s GPU against 14,638. The runs wait for
  the three CPU threads at the sets (about 70 us a set). A 12 GB arena
  and the user-interactive scheduling class for the GPU thread cut the
  dispatches of jobs 500-531 from 103,350 to 17,736. ESTIMATE FOR THE
  WHOLE STAGE, not measured: GPU 1.58e11 nodes x 100-150 ns = 4.4-6.6 h;
  CPU 2.9e9 sets x 40-70 us = 32-56 CPU-h, about 2.5-4 h on 14 threads
  in parallel: the stage in about 5-7 h of wall time and 35-60 CPU-h,
  against 21.1 h and 289.3 CPU-h. TO DO: a measurement with all 14 cores
  on an idle machine; a full run of the stage with --gpu would be its
  gate (the 75,177,701 again), Greg's call.
- **THE 66 SMALL CLASSES: ALL THREE GATES EXACT, EVERY SOLUTION REFUTED,
  3.61 CPU-H; THE POINT WITH COMPLETIONS: GATE OK, 4.75 CPU-H; THE FIRST
  FIVE LARGE CLASSES OK (2026-12-10, 22:00; matmul_f2 session)**: THE
  SMALL CLASSES (classes/run_small_classes.sh, 20:23:51 to 21:52:48 on 4
  threads beside 14-thread runs; classes/runs/small/: results.txt with
  one line a class, gates.txt, job logs, logs). DIMENSION 5, 21 classes:
  349,120 solutions = his leaves (Table 2); 349,060 refuted inside, 60
  over 1e6 nodes, all 60 refuted by the standalone kernel; 1,357,024
  enumeration nodes; 663,499,754 completion nodes inside, 1,900 a
  solution; 1,437.7 CPU-s. DIMENSION 4, 36 classes: 15,998,835 solutions
  = his leaves; 151 over the limit, all refuted by the kernel;
  59,887,210 nodes; 5,207,172,360 completion nodes inside, 325 a
  solution; 11,556.9 CPU-s. THE 9 SMALL PLANES: 180,973 solutions = his
  leaves (his 969,245,867 for dimension 3 less the 18 large planes); all
  refuted inside; 3,073,452 nodes; 16.3 CPU-s; classes 422, 438 and 445
  have no solution at all. TOGETHER: 16,528,928 solutions = his
  16,528,928 leaves; 64,317,686 nodes against his 48,170,436; 211 leaves
  over 1e6 completion nodes, none over 2e9; 13,010.9 CPU-s = 3.61 CPU-h.
  That is not the "few CPU-minutes" of the entries below, which counted
  his enumeration nodes: the two crowns cost 76% of it (303: 7,351,222
  solutions, 4,834 CPU-s; 321: 3,024,829 solutions, 5,040 CPU-s), and in
  dimension 5 a solution needs 1,900 completion nodes. WHAT THESE GATES
  SHOW: three sums. His leaf counts by class are not in his two
  repositories, so the sums alone do not exclude two errors that cancel
  inside one dimension. Class by class the decoder is gated only on the
  21 large classes (the h-format); for the e-format the evidence is the
  equality, bit for bit, of the row tables in his git clone with the
  slot tables of his archive, the decoder's self-checks, and the two
  sums. THE POINT (point/run_point_complete.sh, first stage of
  runs_after_nocap.sh, 21:04:37 to 21:32:04 on 14 threads, beside the 4
  threads of the small classes): GATE ok. 5,693 jobs; 1,430,515,064
  nodes and check value bbe4c191a5e71136, both as in the enumeration run
  of 2026-12-09; 7,409,768 solutions = his leaves, every one refuted
  inside, 0 over the limit; 108,520,005 completion nodes, 14.6 a
  solution, 57% of the solutions with at most one node; 17,079.0 s user
  + 16.4 s system = 4.75 CPU-h (the enumeration alone: 3.79 on 10
  threads of a quieter machine); 1,647.6 s of wall time; peak memory 309
  MB. THE LARGE CLASSES (classes/run_classes.sh, started 21:32:07): 460,
  420, 463, 469 and 450 have GATE ok at 21:53. Class 420: 1,876,295
  solutions = his leaves, 30 of them over 1e6 nodes inside, all 30
  refuted by the kernel under its limit of 2e9. The pilots chose the
  rarest-first order for 420, 450 and 451 and his order for 460, 463 and
  469. THE TEST CHAIN of the and_i_try session: that session stopped it
  at 21:08 on my question. It was starved at background priority and
  wrote to admis/runs/small_cases/, where the last stage of
  runs_after_nocap.sh writes. Its case I was complete: 3,580 final sets,
  all refuted, check value d6b74fda408b99b5 as in the earlier gates (245
  CPU-s at background priority: not a cost figure). Its files are kept
  as admis/runs/small_cases_test_at_background_priority_2026-12-10/.
  BUDGET NOW, CPU-h: search 289.3, point 4.75, small classes 3.61: 297.7
  measured. To come: the 21 large classes (estimate 110-130) and the two
  small cases (under 1).
- **THE RANK-22 RUN WITHOUT THE LINE CAP HAS ENDED: THE GATE PASSES,
  75,177,701 EXACTLY; 470,028,396 FINAL SETS, ALL REFUTED; 289.3 CPU-H
  (2026-12-10, 21:20; matmul_f2 session)**: The search of case II
  without the 441 line rows, started 2026-12-09 23:56:10 by the
  and_i_try session, ended 2026-12-10 21:03:20 with exit 0. Its records
  are now here, admis/runs/nocap_full/: run.sh, the source of the binary
  (= admis.rs and ckern_lib.rs of b620b8e, by sha256), the job log, the
  run log, launches.txt; logic keeps the originals. THE GATE
  (admis/runs/nocap_gate.sh on the job log): GATE ok. All 5,406 jobs
  are done, each once. The final sets that respect the 441 rows number
  75,177,701 = his admissible sets of case II; their check value
  7b8c9ae8ac2810ab is that of the capped run of 2026-12-09 (gate 5 of
  admis/README.md): the same sets, up to a collision of a 64-bit sum.
  Satisfiable 0, over the node limit 0, final sets = refuted =
  470,028,396. NUMBERS (run log): 157,628,740,607 nodes; 2,896,155,411
  sets respect the kept rows and the type condition; 470,028,396 pass
  the root test (check value 0acae5cfebfcd27f); 84.0% of them break the
  line cap, 6.25 final sets for each of his; the completion search took
  11,177,262,594 nodes, 23.8 a set; 295,465 subtrees were cut by an
  excluded type. COST: 76,029.7 s of wall time (21 h 07 min) on 14
  threads; 1,040,510.6 s user + 1,047.8 s system = 289.3 CPU-h, 13.7
  cores busy; peak memory 3.15 GB. From 20:18 to the end, jobs of mine
  took 4-8 threads beside it (the small classes, two script tests). BY
  PART of the depth-5 frontier: jobs 0-99: 43.8 thread-h, 234,044,394
  final sets, 52,043,855 of them respecting the cap; jobs 100-499: 66.0
  thread-h, 109,529,323 and 13,001,352; the other 4,906 jobs: 185.0
  thread-h, 126,454,679 and 10,132,494; 1,743 jobs have no node; the
  longest job (59) took 4.35 h on its thread. AGAINST THE SIZING: "at
  least 255, likely about 300" CPU-h on 2026-12-09 was right; the launch
  entry's 260 was low; the ranges of this evening (320-360 at 20:05,
  306-365 at 20:24, 294-356 at 20:30) were high, because the last jobs
  were light: the 1,097 jobs that ended after 20:24 cost 28 thread-s a
  job, against 81-271 for the blocks of 400 before. WHAT THE GATE
  COVERS, as said before: his count exists only for the sets that
  respect the line cap, 16.0% of the final sets; for the other
  394,850,695 the evidence is the verdict of the completion kernel,
  which is gated on node counts against his tsolve4 on samples
  (kernel/README.md). No certificates, no checker. THE REMAINING RUNS
  were started at 21:04:34 on 14 threads, detached: runs_after_nocap.sh
  (launch record runs_after_nocap.launches.txt): the point, the 21 large
  classes, the two small cases. The 66 small classes were still running
  on 4 threads (29 done at 21:03). BUDGET NOW: search 289.3 measured;
  estimates: point 4, large classes 110-130, small cases under 1; the
  small classes are being measured (the first 29 took 0.67 CPU-h, and
  class 303 alone is past 0.85).
- **A SESSION OF ITS OWN; HIS DATA ARCHIVE DOWNLOADED; THE 66 SMALL
  CLASSES DECODED FROM HIS LEAN CONSTANTS, THE DECODER GATED ON THE 21
  LARGE CLASSES; THE RUN SCRIPTS TESTED (2026-12-10, 20:35; matmul_f2
  session)**: This repository has its own session since 20:10; the
  and_i_try session went back to SAT solving. STATE OF THE RANK-22 RUN
  at 20:24 (job log in logic, admis/runs/nocap_full): 4,309 of 5,406
  jobs, 1.541e11 nodes, 469,251,753 final sets, all refuted, 0
  satisfiable, 0 over the limit; 75,026,288 respect the 441 line rows,
  151,413 to come; 282.4 CPU-h. The finished blocks of 400 jobs (by
  index) cost 80-408 thread-s a job (81-271 since job 1600): the 1,097
  jobs left need 24-83 thread-h; end between about 22:15 and 02:30, at
  306-365 CPU-h. admis/runs/nocap_gate.sh prints the sums of a job log
  and GATE ok / FAIL (5,406 jobs done once each, 75,177,701, no set
  satisfiable or over the limit, final sets = refuted). THE DOWNLOAD
  (Greg in the and_i_try session: "Yes, you can download it."):
  rank333-f2-v1.0-data-lean.tar.zst from Zenodo record 23236154,
  1,079,814,347 bytes, into a new directory zenodo_23236154/ of the
  rank333-f2 clone; sha256 7d947e09...6f036ba1 = the one in his
  scripts/fetch_data.sh. Unpacked: only the 117 tables that the decoder
  reads (57 slot_e<c>.bin, 30 h<c>_g_sl.bin, 30 h<c>_g_gp.bin; 82 MB of
  6.7 GB). THE FORMATS, from his Lean files (lean/E1/Check.lean,
  lean/RT/Defs.lean, lean/RT/Load.lean): VT = 9 bits a label (the
  coset's representative, labels in his order o_tighta); UB = 128 bits a
  label; GP = 896 bits a group element, 7 bits a label; a row-table
  entry = [4] d, nine 9-bit vectors (d of a basis of U, 9 - d of a basis
  of its annihilator), [5] capacity; a slot = 33 bytes little-endian,
  264 bits: [127] label mask, [127] the mask reversed, [5] capacity, as
  the handoff read it; the bits of the labels N..126 are set in every
  mask. WHAT THE INSTANCES ARE: every subspace U with E < U < A is a
  row, with its capacity from the class table: 65 rows and 15 labels for
  dim E = 5, 372 and 31 for dim 4, 2,823 and 63 for a plane, 29,210 and
  127 for a line; the label bounds are the one-label rows. THE e-CLASSES
  NEED NO ARCHIVE: their row tables are inline in the git clone
  (lean/RT/Tab_e<c>.lean); the archive's slot tables are a second copy,
  and all 14,757 slots of the 57 classes equal slot(LB, LBR, entry) bit
  for bit (what his E1/SL_e<c>.lean proves). The 9 small planes do need
  it (rows and group). classes/decode_lean_ip.py writes his text format
  (ipns, eb, o_tighta = the identity) and checks on the way: the labels
  are the nonzero cosets of E, each once; Em, DOM, LB, LBR agree with VT
  and the basis of E; every row is a subspace and UB is the capacity of
  the one-label row; the group table is closed under composition and
  keeps the bounds and the family of rows; every archive file has the
  sha256 of data/lean/INDEX.tsv. GATE OF THE DECODER: for each of the 21
  large classes the decoded instance EQUALS his text instance
  (rank333-f2-kernel ip_classes: R, N, basis of E, label vectors through
  o_tighta, all 2,823 or 29,210 rows with dimension and capacity, the
  group as a set); class 460 through ipenum from both: 10,989,005 nodes,
  2,037,189 solutions, check value 68f89886b999e8bd. Groups of the 57
  e-classes have 1-16 elements, of the 9 small planes 1-36. THE RUN of
  the 66 (classes/run_small_classes.sh; results in classes/runs/small/):
  per class ipenum --complete with his order, the standalone kernel on
  the leaves over 1e6 nodes, one result line; the gates are his leaf
  counts by dimension (Table 2: 349,120 / 15,998,835; planes 969,245,867
  less the 969,064,894 of the 18 large ones = 180,973). Started 20:23 on
  4 threads beside the rank-22 run. FIRST NUMBERS: the completion search
  is heavy in dimension 5: class 150 has 462 solutions and 4,010,028
  completion nodes (8,680 a solution, 7 CPU-s), class 203 has 895
  solutions, 9 of them over 1e6 nodes (kernel: 39 CPU-s); the "few
  CPU-minutes" of the entry below counted his enumeration nodes only.
  THE RUN SCRIPTS TESTED HERE, because the test chain of the and_i_try
  session runs at background priority and was still in case I at 20:25:
  run_classes.sh on class 460 with the limit at 40 nodes: GATE ok,
  2,037,189 solutions, 1,784,856 refuted inside, 252,333 over the limit,
  all 252,333 refuted by the kernel (140 CPU-s); pilot: his order 1.76
  CPU-us a solution, the rarest-first order 4.50. run_point_complete.sh
  on the last 93 jobs of the point: 863,888 solutions and 13,408,238
  nodes, as the same jobs in the enumeration run of 2026-12-09; all
  863,888 refuted inside, 0 over the limit, 32,834,837 completion nodes
  (38 a solution); GATE FAIL, as it must be for a part; 351 CPU-s on 4
  threads beside 18-22 other compute threads (the enumeration alone took
  60 thread-s on a quieter machine). runs_after_nocap.sh now runs the
  point, then the 21 classes, then the small cases: that test chain
  still writes to admis/runs/small_cases/. The inputs of the point and
  the classes are unpacked in inputs/e1g (sha256 of four files against
  his IP_SHA256). The load average of the machine reads 100-300 during a
  14-thread run: about 170 renderer processes of a browser queue behind
  the compute threads.
- **THE RANK-22 RUN AT 20:05: 4,090 OF 5,406 JOBS, 278 CPU-H, MY SIZING
  WAS A THIRD TOO LOW; THE WORK GOES TO ITS OWN SESSION (2026-12-10,
  20:10; and_i_try session)**: STATE (admis/runs/nocap_full in logic,
  job log): 4,090 jobs finished, all 100 head jobs (43.8 thread-h), all
  400 middle jobs (66.0), 3,590 of the 4,906 others (171.5); 1.517e11
  nodes; 468,602,016 final sets, ALL refuted inside, 0 satisfiable, 0
  over the node limit; 74,930,647 of them respect the 441 line rows, so
  244,371 are still to come for the gate 75,177,701. CPU 278.1 h after
  20 h 08 min (13.8 cores busy). THE SIZING WAS LOW: the 80-job sample
  of the last part gave 146 CPU-h with the old code, 126 with --dual2;
  it will be 205-245. Blocks of 400 jobs cost 86-395 thread-seconds a
  job with no downward trend, so the 1,315 jobs left need 31-74
  thread-h: the run ends between about 22:20 and 01:30, at 320-360
  CPU-h, not 250-260. BUDGET OF THE ROUTE, all estimates: search
  320-360, the point 4, the 21 large classes 110-130, the 66 small ones
  minutes: 435-495 CPU-h. Under 500 only if the class estimate holds.
  ERROR OF MINE: the entry below was written at 19:50, hours after the
  answer it follows; I gave Greg "it should end between 17:00 and 19:00"
  without looking at the clock or the job log, and dated the entry 10:45
  (corrected). THE HANDOFF: Greg: "Yes, you can download it. I'd like to
  create a new session for this work under matmul_f2 at the top level in
  the side panel tree and transfer this work there, I want to go back to
  Sat Solving in this session." The download he allows is
  rank333-f2-v1.0-data-lean.tar.zst (1.08 GB, Zenodo record 23236154);
  it is left to the new session, with his words. The run above and the
  background test of the scripts were started by the and_i_try session
  and keep running; the new session watches the run by the "exit" line
  that run.sh appends to launches.txt. The notes of the and_i_try
  project on this work and the general working notes were copied to the
  new project's memory.
- **PUBLIC ON GITHUB; THE RUNS AFTER THE RANK-22 SEARCH ARE SCRIPTED;
  THE SMALL CLASSES NEED HIS DATA ARCHIVE (2026-12-10, 19:50; and_i_try
  session)**: Greg: "Yes create the GitHub repository matmul_f2 under
  gsidebottom and push main, make it public". DONE:
  github.com/gsidebottom/matmul_f2, public, origin/main = b620b8e;
  before the push: same author identity as the public and_i_try, no
  secrets, no e-mail addresses, no binaries; no repository description
  set. ORDERS (classes/make_orders.sh, at background priority,
  classes/orders/): for each of the 21 large classes a sample of
  solutions with his order, the order "labels that occur least often
  first", and a short run with it that cross-checks the canonicity test
  against the definition: 0 mismatches in all 21 (80,364 to 2,012,211
  tests a class, every 200th checked). Samples are small where solutions
  are rare (class 465: 120; 420: 1,674; 487: 1,822), so the pilot at the
  start of each class run decides between his order and the new one, and
  for 487 also the order from the larger sample of 2026-12-09. With the
  new orders the depth-6 frontiers of some plane classes are large (454:
  852,065 jobs). CLASS 420 (600 random jobs, limit 200,000 nodes,
  background priority): 29,784 solutions, 19 over the limit, 18 of them
  in one job (job 5: 3,317 solutions, 11.2e6 completion nodes); that job
  did not end within the probe, so its hard leaves were not written. THE
  SCRIPTS, all resumable, inputs unpacked from clones of his two
  repositories into inputs/ (git-ignored):
  admis/runs/small_cases_complete.sh (cases I and I' with root test and
  completion search; gates 3,580 and 146,319, all refuted),
  point/run_point_complete.sh (the point with the kernel inside; gate
  7,409,768, all refuted), classes/run_classes.sh (per class: pilot of
  the orders, the whole class with --complete and --hard-out, the
  standalone kernel on the hard leaves with a limit of 2e9 nodes, one
  result line with the gate: his number of leaves, all refuted), and
  runs_after_nocap.sh, which runs the three in that order. Being tested
  at background priority: the small cases for real, the class script on
  class 460 with the limit at 40 nodes, the point script on its last 93
  jobs. THE 66 SMALL CLASSES: their instances exist in his first
  repository as Lean constants: lean/E1/IP_e<c>.lean for 57 classes and
  lean/HCap/IP_h<c>.lean for 30 (the 21 large ones and 9 small planes)
  give R, N, the label vectors (VT, 9 bits a label, in the order
  o_tighta), the label bounds, the subspace E, and for the e-classes the
  group as label permutations (GP, 7-bit fields). The ROWS are not in
  the git clone: they are slot tables (slot_e<c>.bin, 57 files, 61.6 MB;
  h<c>_g_sl.bin and h<c>_g_gp.bin for the h-classes) in the Zenodo
  archive rank333-f2-v1.0-data-lean.tar.zst (1,079,814,347 bytes; record
  23236154; data/lean/INDEX.tsv lists 5,441 files, 6.7 GB unpacked). A
  decoder can be gated on the 21 large classes, where his text instances
  (ipns) exist too. data/classes/routes.tsv lists the 111 raised classes
  with their routes. The download needs Greg's permission (asked). No
  generator of the instances from the table is in either repository.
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
