# Verifying ipenum: the plan (started 2026-12-12)

Greg: "Start step 3: verify the ipenum programs with Verus".  Step 3 is
the third of the steps that the section "The theorem of the route" of
README.md leaves open: the driver programs.  The route runs one ipenum,
`../classes/ipenum.rs` (1,250 lines): the point (part 2 of the route) and
both sets of class raises (parts 3 and 4) use it.  `../point/ipenum.rs`
is its earlier copy without the kernel; the route does not run it.

## What ipenum computes

An instance (an "IP", Tomar's format) has labels (the nonzero cosets of a
subspace E of the 3x3 matrices), a size R, rows (sets of labels, each
with a capacity) and a group (permutations of the labels).  A solution
is a multiset of R labels with at most cap(U) of its labels in each row
U.  ipenum lists the solutions up to the group: for each orbit, the one
whose sorted sequence is the smallest.  With `--complete --E`, every
solution goes to the completion search at once.  Its target is <3,3,3>
with the first factor taken modulo E, and its first factors are the
matrices of the solution's labels.

The search (`Search::dfs`) works on elements: the copies of the labels,
in the chosen order.  A solution is a set of R elements in which the
copies of a label come first-copy first.  At each depth it keeps:
- the pool: the elements that a completion can still take;
- the rows that can still bind, with what is left of their capacity;
- the group elements that can still make a completion non-canonical
  (`canon_child`, with the table `gsuf` of the smallest later image).

It prunes a child by four tests, in this order: too few elements left
in the pool (`cnt < need2`); the canonicity test; a row that cannot take
what cannot go outside it (the look-ahead); and, with `--dual`, a bound
over several rows.  The route never used `--dual`.

## The theorem

For an IP and a group, after the search:

1. (Stage 2, without the group) Every feasible sorted sequence of R
   elements that extends the prefix reaches a leaf.
2. (Stage 3, with the group) Every feasible sequence that is canonical
   for the listed group elements reaches a leaf.
3. (Stage 5) At each leaf the verified kernel refutes the solution's
   instance, or the leaf goes to the hard list.  So when the hard list
   is empty, no feasible canonical solution has a completion.
4. (Stage 7) When the group keeps the rows and their capacities, the
   least set of each orbit is feasible and canonical.  So no feasible
   solution has a completion.  With the hard files refuted by
   `refute_all`, this is premise 2 of `top.rs` for the point and the
   class raises, and the enumeration half of premise 1 for them.

## Stages

| Stage | Content | State |
|---|---|---|
| 1 | Sets of 256 elements (`M256`, as ipenum's build without `--cfg wide`): membership, the counts of members (popcount = number of members), and a strictly increasing sequence inside a set has at most its popcount of terms.  The IP over elements: sorted sequences, the first-copy rule, row counts, feasibility. | done 2026-12-12 21:14 (ip_bits.rs, ip_spec.rs, ip_seq.rs): `lemma_count_ones` (vstd's count_ones = the number of set bits), `i_pop` = the number of elements, `lemma_scount_le`; 691 items |
| 2 | The search without the group: candidates (first copies and the next copy of the last element), `forb`, the pool, the count test, the rows that can still bind and the look-ahead; `dfs` proved complete, with leaves recorded in a ghost set. | done 2026-12-12 21:25 (ip_search.rs): 714 items; 7 negative controls rejected; `examples/ipenum_v.rs` against ipenum on the small classes with their group removed (G 0): equal nodes and solutions, up to 167,269,565 nodes (class 303) |
| 3 | The canonicity test: the order of sets (smallest element of the symmetric difference), `first_diff`, the live list and `gsuf`, `canon_child`; no canonical feasible sequence is pruned. | done 2026-12-12 21:40 (ip_canon.rs, `dfs` in ip_search.rs): 741 items; 9 negative controls rejected; equal nodes and solutions with ipenum on the 66 small classes with their group, and on class 460: 10,989,005 nodes and 2,037,189 solutions, Tomar's leaves |
| 4 | The model from the parsed IP: elements, the kept rows, the bounds of the labels, the group on elements, `gsuf`, `above`, `pool0`; feasibility over elements equals feasibility over labels (every row of the file, one-label rows included). | done 2026-12-12 23:50 (ip_build.rs): `build`, `theorem_lfeasible` (the elements of each solution over the labels are feasible) and `theorem_efeasible` (each feasible sequence is the elements of a solution over the labels); 789 items; 16 negative controls rejected, 1 accepted as planned (repeated group elements kept); the verified build accepts the 88 IPs of the route and equals ipenum's model in every field |
| 5 | The leaves: the instance through the map mod E, the verified kernel (`Kern::solve`), the hard list. | done 2026-12-13 12:48 (ip_leaf.rs; `Kern::solve_noroot` in kload.rs; the leaf in `dfs`): the map modulo E by functionals, linear by definition and checked at run time to send E to 0; the quotient of <3,3,3>; `lemma_quotient`, `lemma_coset`; `IpLeaf::leaf`; `theorem_leaves`; 825 items; 16 negative controls rejected, 1 accepted as planned (the root test first); on the 66 small classes and class 460 the driver gives ipenum's solutions, refutations, leaves over the node limit, kernel nodes and hard files (16,528,928 solutions in the small classes, Tomar's leaves); class 460 on one thread 141.0 s, ipenum 139.4 s |
| 6 | Jobs: the split at depth D and the replay of a prefix (`run_job`) rebuild the node's state. | done 2026-12-13 15:52 (ip_job.rs; the split in `dfs`; the jobs in `IpLeaf`): `ready` (every depth up to the prefix holds its state), `replay_step`, `run_job`, `run_split`, `run_jobs`, `run_split_search`; the leaves are a ghost `ISet`; 837 items; 17 negative controls rejected, 1 accepted as planned (the replay from the root); split 5 for the 66 small classes and split 6 for class 460, on threads: ipenum's counts, check value, hard leaves and all 43,529 job lines; the 67 runs took 20.8 min (stage 5: 71 min); at split 7 the longest jobs of classes 303 and 321 took 615 and 630 s (split 5: 1,130 and 1,247 s) |
| 7 | The theorem of ipenum in `top.rs`: the orbit argument, and premise 2 for parts 2 to 4. | done 2026-12-13 21:42 (ip_sym.rs, ip_orbit.rs; see "Stage 7" below): the group checked at run time (`GroupCheck::check`: the lift of a permutation of the file that keeps the rows, and a symmetry of the quotient target that maps the values); `theorem_ip`, the descent; `ip_theorem_run`, the theorem at run time; `lemma_ip_refuted`, premise 2 of `top.rs` for the IP's instances; 906 items; 15 negative controls rejected, 1 accepted as planned (no split); the group check passed on all 88 IP files (1,845 group elements); the theorem PROVED on the 66 small classes and class 460, with the route's counts, 3.2 CPU-h in 73 min |
| 8 | Runs against ipenum: the gate of class 460 (2,037,189 solutions, his number), the point (7,409,768), the small classes; equal solution counts, check values, node counts and kernel verdicts; time. | done 2026-12-14 12:32 (see "The theorem on threads" and "Stage 8" in README.md): the theorem on threads first (ip_threads.rs: the jobs from a shared counter or in fixed shares, the heavy jobs split again; 920 items; 14 negative controls rejected, 2 accepted as planned); the gate of the final driver: the 66 small classes, class 460 and the point PROVED with ipenum's nodes, leaves, check values and completion counts; the 21 large classes PROVED with the route's counts and ipenum's node totals (152.2 CPU-h and 12.5 h on the machine; ipenum in the route: 152.6 CPU-h and 16 h); all 88 IPs of parts 2 to 4 in 161.3 CPU-h (ipenum: 161.0) |
| after 8 | The entry point (added 2026-12-14): one verified function with no precondition does the build, the leaf setup, the check of the group and the theorem. | done 2026-12-14 14:14 (ip_entry.rs; see "The entry point" below and in README.md): `ip_prove` with the contract `ip_proved` on the IP, the vectors of the labels and E; 923 items, verified at the first run; 6 negative controls rejected, 1 accepted as planned; the 66 small classes, class 460 and the point PROVED through it with ipenum's nodes, leaves, check values and completion counts (the point in 26.5 min on 14 threads); the 21 large classes PROVED through it on 2026-12-15 02:36, with the route's counts and ipenum's nodes and check values (11.35 hours on the machine, 153.2 CPU-hours); so one build proved all 88 IPs, in 162.1 CPU-hours |

## Decisions

- One crate: the modules `ip_*.rs` go into this crate, beside the
  verified kernel that the leaves call.
- Sets of 256 elements, as the route's builds (`W = 4`).  The wide build
  (`W = 8`) can follow with the same proofs.  It did on 2026-12-16
  (stage R5 of PLAN_reduction.md): `ip_bits.rs` has the number of words
  as the constant `IW`, 8 with the cargo feature `wide`, and Verus
  verifies each build.
- `--dual` is left out: the route never used it.
- The driver stays outside the proof: reading the files, the threads,
  the job files, the statistics and the time limits.  The driver splits
  each line of the IP file into numbers; the verified build does the
  rest of ipenum's `load_model` (stage 4).  Stage 6 proves the parts
  that a driver must call: the split and the replay.
- The build refuses a negative capacity in a row of one label (ipenum
  reads it as 0).  Without this rule the solutions over the elements and
  over the labels would differ.  No IP of the route has one.
- The candidates, their order and every test stay as in ipenum, so the
  solution counts and node counts can be compared exactly.
- The leaf calls the kernel without the root test, as ipenum calls ckern
  (`Kern::solve_noroot`).  With the root test the verdicts stay, and the
  kernel visits fewer nodes.
- The functionals of the map modulo E come from ipenum's computation of
  lt.  The proofs need only the check at run time that they send E to 0.
- A job is the other end of a search.  At depth D, `dfs` lists the
  prefix (`IpLeaf::job`), and the ghost set of leaves gets every
  sequence that extends it.  So the proof that `dfs` misses no solution
  stays as it was.  That set is infinite: the leaves are a ghost `ISet`.
- The replay makes neither the count test nor the look-ahead, as
  ipenum's run_job (`child_rows` takes a flag).  Every job of a split is
  a node, so these tests would not change its state.
- The driver's threads take the jobs one at a time, as ipenum's, and the
  driver checks at run time that every job ran once.  The proofs cover
  each call of `run_job`, and `run_split_search` covers the split search
  on one thread as a whole.

## Stage 7 (started 2026-12-13)

Greg: "start stage 7".  The orbit argument needs two facts about each
permutation of the file's group.  It keeps the rows of the file with
their capacities.  And it maps a solution whose instance has a
completion to one whose instance has a completion.  The IP files give
only the permutations of the labels.

A check of all 88 IP files of the route (`examples/ipgroup.rs`, not
verified) found both facts for every one of their 1,933 permutations.
Each permutation comes from a symmetry of <3,3,3> that fixes E:
X -> A X B^-1 or X -> A X^T B^-1.  The permutation is the symmetry's
action on the labels, the nonzero cosets of E.

Half of the permutations need the transpose, which swaps the second and
third factors.  In 6 small classes the file lists fewer permutations than
these symmetries induce.  That is sound: a smaller group prunes less.

The steps:
1. Checks at run time, verified, with witnesses from the driver.  Each
   permutation keeps the rows: for each row, the witness is a row of its
   preimage with at most its capacity.  And each permutation is a
   symmetry of the quotient target that maps the value of each label to
   that of its image.
2. Lemmas: a decomposition stays a decomposition under the symmetry (the
   map on the first factor through `lemma_quotient`, the swap, and the
   maps on the second and third factors through a form of
   `lemma_sym_transform` with two targets); a sum keeps its value when
   its terms are put in another order.
3. The orbit descent: when the elements of a feasible solution are not
   canonical, some listed group element maps them to a smaller set.  The
   image is feasible, keeps a completion, and is larger in a bounded
   measure, so the descent ends at a canonical solution.
4. The theorem of an IP.  Its premises: the search left every feasible
   canonical sequence refuted or in the hard list, the hard list is
   refuted, and the checks of step 1 pass.  Then no feasible solution
   over the labels has an instance with a completion.  This is premise 2
   of `top.rs` for the IPs of parts 2 to 4.

## The theorem on threads (2026-12-13)

Greg: "Let's go with a verified threaded theorem run, so the point and
the 21 large classes can be proved in reasonable elapsed time; then
stage 8".  `src/ip_threads.rs` runs the jobs of the split on threads
inside the proof.  Each thread builds its own leaf on the target of the
main leaf and refutes its own hard list.  `refine` splits chosen heavy
jobs again at a deeper depth, with a proof that the new list still
covers every solution.

The threads take the jobs from a shared counter (2026-12-14), as
ipenum's threads do.  The proof does not use the counter: each thread
lists the jobs that it ran, and the main thread checks at run time that
every job is in a list.  With `--round-robin`, each thread has a fixed
share of the jobs instead.  With fixed shares, a thread behind a heavy
job keeps the rest of its share, so the run ends late.

## The entry point (2026-12-14)

Greg: "Yes, commit and push, then do the verified entry point."
`src/ip_entry.rs` has one verified function for an IP, `ip_prove`.  It
builds the model, sets up the leaf, checks the group with the witnesses
that the driver found, and runs the theorem.  It has no precondition.
Its contract, `ip_proved`, names only the IP, the vectors of the labels
and the vectors that span E.

The driver's `--theorem` calls it.  Before, the driver made these calls
itself, and a check by hand had to confirm that they fit together.

All 88 IPs of parts 2 to 4 ran through it, with one build, from 14:14 on
2026-12-14 to 02:36 on 2026-12-15.  All 88 are PROVED.  The nodes of the
search, the leaves, the check values and the counts of the completion
search equal ipenum's route records in every run.  The runs took 162.1
CPU-hours (ipenum in the route: 161.0).  The records are in
`runs/ipenum_entry`.

## Effort, estimated before the start

ipenum's model, search, canonicity test and leaf have about 470 lines
without the driver.  At the rate of the kernel (about 11 verified lines
for each line), that is about 5,000 verified lines.  The counting and the
canonicity order need new mathematics, perhaps 1,000 to 2,000 lines more.
