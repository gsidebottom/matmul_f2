# ckern with Verus (2026-12-11 and 12)

Greg asked on 2026-12-11: "start a pilot that verifies ckern with Verus,
to measure how much effort each line takes."  ckern is the completion
search of `../kernel/ckern.rs` and `../admis/ckern_lib.rs` (942 lines
without blanks).  This folder verifies a sample of it with Verus, from
each kind of code it has, and measures the effort.

Verify with `sh build.sh`.  It needs Verus 0.2026.11.22.1ce6a59 at
`~/tools/verus` (the release of the SAT checker in and_i_try) and runs
with `--no-cheating`: no `assume`, `admit` or `external_body` in this
code.  vstd's own specifications (for example of `u64::count_ones`) are
trusted.

## What is verified

| Module | ckern code | Specification proved |
|---|---|---|
| `bits.rs` | `m_and`, `m_andn`, `m_pop`, `m_is_zero`, `m_tst`, `par16` (lines 2-36) | each operation on the set view of a 512-bit mask; `m_pop` is 0 exactly for the empty set |
| `linalg.rs` | `rank9` (lines 38-54) | the returned rank r has a witness: an echelon family with r nonzero entries, each a combination of the rows, and each row a combination of the family |
| `linalg.rs` | `Info::pre_x` (lines 143-154) | for b in the span of an echelon family of columns, the result x has Res x = b |
| `resid.rs` | `flip` (lines 689-703) | the residual of every functional through the first factor gains b c^T, its transpose gains c b^T, and the others are unchanged |
| `dim.rs` | none (mathematics) | an independent family of vectors below bit n has at most n members (also with zero entries skipped) |
| `tight.rs` | none (mathematics) | the tight rule, row side: if the rows of a residual R are combinations of the u vectors c, and R has rank u, every c lies in the row space of R |
| `controls.rs` | none | concrete instances that meet the preconditions of the dimension lemma and of the tight rule, so these are not true only because their preconditions cannot hold |

Three lines differ from ckern: the inner loop of `rank9` ends by a flag in
place of `break`; `flip` copies a row, updates it and writes it back in
place of updating it through a mutable reference; two shifts take a `u16`
amount.  Before verified code replaces ckern, the two binaries must be
timed against each other.

## Effort

The effort log is `effort_log.txt`.  Lines are counted without blanks and
comments.

| Part | ckern lines | Verified lines | My time | Failed Verus runs |
|---|---|---|---|---|
| bit sets (`bits.rs`) | 34 | 178 | 2 min | 3 |
| rank9 and its lemmas | 17 | 365 | 4 min | 3 |
| flip (`resid.rs`) | 15 | 115 | 1 min | 0 |
| pre_x and its lemma | 12 | 113 | 4 min | 3 |
| dimension lemma (`dim.rs`) | 0 | 321 | 3 min | 0 |
| tight rule (`tight.rs`) and the controls | 0 | 238 | 2 min | 2 |
| **All** | **78** | **1,336** | **16 min** | **11** |

Verus checks all 134 items in 1.2 s.

- The code parts give about 10 verified lines for each line of ckern.
- One pruning rule needed about 460 lines of mathematics: the dimension
  lemma and the rule itself.  ckern has no code for this, because the
  mathematics is in Tomar's paper.
- The failed runs had four causes. Bit operations outside bit-vector mode
  are opaque to the solver. Quantifiers need trigger terms. A shift of 0
  must be proved in bit-vector mode. `compute_only` cannot see `let`
  values.

## What the pilot does not measure

The sample has the self-contained parts.  The parts that are still to do
are larger and depend on each other:

1. **The rest of the linear algebra:** `Info::compute` (column and row
   echelon bases with kernels), `pre_y` and `masks_of`.  They are like
   `rank9` and `pre_x`.
2. **The tables:** `Tables::new` (the hyperplanes, the 168 invertible 3x3
   matrices, the smallest element of each orbit) and `Target::new` (the
   slices T(X), the symmetry check, the masks of each functional).
3. **The mathematics of the other rules:**
   - the count test needs rank subadditivity;
   - `rank_of` takes the row rank while the masks use column spaces, so
     row rank must equal column rank;
   - the tight rule needs its column side and the condition c·x = 1;
   - the slack-1 rule;
   - the symmetry at depth 0 and the order of terms with equal first
     factors.
4. **The search:** the caches per level of the solver (each cached rank
   and mask must belong to the current residual), `count` and `list`, and
   the proof that `dfs` misses no completion.  This is the step that
   joins all the others, and the pilot has not measured it.

## Estimate for all of ckern

- **Size:** about 9,000 to 10,000 verified lines for the code, at 10 lines
  for each line of ckern, plus 2,500 to 4,500 lines of mathematics for 6
  to 10 rules.  That is about 12,000 to 15,000 lines.
- **My time:** at the pilot's pace (about 80 lines a minute), the
  linear algebra, the tables and the mathematics take some hours.  Step 4
  is the large unknown.  Proofs that join many invariants are where
  verification usually stalls, and the pilot has no measurement of them.
- **Check time:** seconds, for Verus.  The verified program runs at about
  the speed of ckern, because Verus removes the proofs when it compiles.

For the whole route, admis and ipenum add the orderly generation, whose
completeness under the group of order 56,448 is the hardest proof.  The
pilot gives no basis to estimate it.  A second pilot could measure step 4
on a reduced solver (no caches, no symmetry), which would show the cost
of the search-level proofs.

## Pilot 2: the search, proved complete (2026-12-11)

Greg: "start the second pilot".  It measures step 4 above, the proof that
joins the others, on a reduced search (`search.rs`):

- the terms are assigned in order, so there is no choice of the next term;
- there are no caches, no symmetry at depth 0, and no candidate filters:
  for term d the search tries every pair (b, c) of nonzero 9-bit vectors;
- it keeps ckern's residuals, one 9x9 matrix per functional X, updated by
  `flip`;
- it keeps ckern's count test: the residual of X must have rank at most
  the number of terms still to come that reach X.

**The theorem** (the postcondition of `dfs` at depth 0): if the search
returns false, no b and c of nonzero 9-bit vectors complete the first
factors a to a decomposition of the target.  The target is any 81 rows.
The terms are at most 15, because the masks over the terms are u16; the
real search, with 22 terms, needs u32 masks.

What the proof needed:

| Module | Content | Verified lines |
|---|---|---|
| `tensor.rs` | the target as 81 rows, decompositions, the contraction T(X) by a functional, residuals; for a decomposition, the residual after d terms is the sum of the terms from d on | 314 |
| `dimgen.rs` | the dimension lemma for masks with any support; rank subadditivity, which is the soundness of the count test | 250 |
| `search.rs` | the search (about 120 lines of code) and the induction over the search tree | 429 |
| **All** | | **993** |

- **Effort:** 7 minutes of my time (23:08 to 23:15), 5 failed Verus runs
  (two trigger terms, loop measures, loop isolation, and a xor with 0).
  Verus checks the whole crate, 206 items, in 1.3 s.
- **Negative controls**, in a scratch copy: Verus rejects a false
  contraction lemma, a count test that prunes at rank >= u in place of
  rank > u, and a branch that starts c at 2.  So the proof depends on the
  soundness of the count test and on covering every candidate.
- **Runs:** `cargo test --release --offline` compiles the same source with
  the proofs erased and runs `tests/search_small.rs`.  On the target
  e0 x e0 x e0 + e1 x e1 x e1, the search finds b and c for the first
  factors (e0, e1), and the terms it returns give the target again.  It
  refutes (e0) alone and (e0, e0) at the root by the count test.  The
  imports that only proofs use are marked `#[cfg(verus_keep_ghost)]`, so
  that the cargo build compiles.

## What the two pilots say

The step that joins the others did not stall: the induction over the
search tree took about 150 lines and two of the failed runs.  For all of
ckern, the parts still to do are:

- the choice of the next term: the residual must be defined over a set of
  assigned terms in place of a prefix;
- the candidate filters: the tight rule on the column side, the condition
  c.x = 1, and the slack-1 rule;
- the duality of Info's masks (the column space as the annihilator of the
  left kernel), and row rank = column rank;
- the symmetry at depth 0 (the group GL3 acting on (b, c)) and the order of
  terms with equal first factors;
- the caches per level.

My estimate for ckern is now one to three days of my time.  This is a
guess from the two pilots, not a measurement.  The size stays about 12,000
to 15,000 verified lines.

admis and ipenum are larger, and they need more of Tomar's mathematics:
the capacity lemma, the class tables and the type condition.  Their
orderly generation under the group of order 56,448 is still the hardest
proof, and neither pilot measures it.

## All of ckern (2026-12-11 23:41 to 2026-12-12 01:17)

Greg: "verify all of ckern".  The plan and the decisions are in
`PLAN.md`.  The verified kernel is a complete search of its own: it runs,
and on the gate's instances it gives ckern's verdicts and ckern's node
counts.

### The theorem

The postcondition of `Kern::solve` (`kload.rs`):

> Let T be a target and a_0 .. a_{r-1} first factors (r <= 32).  When
> `solve` returns 0 (the hyperplane count), 1 (the root test) or 2 (the
> search), no b and c of nonzero 9-bit vectors make (a, b, c) a
> decomposition of T.

- T is the 81 rows that `Target::new` forms from the 0/1 entries tt; the
  postcondition `rows_of` states bit z of row 9 x + y is tt[81 x + 9 y + z].
- A decomposition is `is_decomp32` (`kterm.rs`).  For every slice x and
  row y of T, with sums over F2:

$$T_{x,y} = \sum_{t:\ a_t[x] = 1,\ b_t[y] = 1} c_t .$$

- The proof uses Tomar's rules (the count test, the tight rule on rows and
  columns, c.x = 1, the slack-1 rule), the symmetry (b, c) -> (b S, S^-1 c)
  at depth 0, and the order of terms with equal first factors.  Each rule
  is proved from the definitions; none is assumed.

Result 4 (aborted) carries no claim.  Since 2026-12-12 result 3 (found)
carries a claim too: see "The found side" below.

### What is verified

| Module | ckern code | Content |
|---|---|---|
| `info.rs` | `Info::compute`, `pre_y`, `masks_of` | the echelon families, kernels and masks; col(M) in the column mask, row(M) in the row mask |
| `kterm.rs` | none | sums over up to 32 terms, residuals over a set of assigned terms, rank subadditivity (the count test) |
| `rank2.rs`, `rules.rs`, `filters.rs` | none | row rank = column rank; the tight rule on both sides, c.x = 1 and b.y = 1, the slack-1 rule |
| `kern.rs` | `Solver`, `apply`, `unapply`, the level store | the state, its invariant, the caches per level and their invariant (ghost snapshots of the residuals per level) |
| `cands.rs` | `rank_of`, `ensure_info`, `classify`, `count`, `list` | every completion's pair passes the filters; a zero count means no completion; the list holds every completion's pair |
| `order.rs` | none | swapping the pairs of terms with equal first factors keeps a decomposition, so every decomposition can be sorted |
| `sym.rs`, `symtab.rs` | `Tables::new` (GL3, orbit_min), the symmetry check of `Target::new` | the action maps a decomposition to a decomposition; checks at run time give the facts the proof needs |
| `ksearch.rs` | `dfs` | the search misses no sorted completion; at the root the symmetry and the sort give every completion |
| `target.rs`, `kload.rs` | `Tables::new`, `Target::new`, `Solver::new`, `load`, `root_alive` | the tables, T(X) and its data, the hyperplane count, the root test, `solve` |

### Changes from ckern

`PLAN.md` lists 17 changes.  Each keeps ckern's results; the node counts
below check this.  The main ones:

- The symmetry check compares the image of each slice row by row.  New
  checks turn the symmetry off unless every S keeps nonzero vectors
  nonzero and every nonzero b has an S that takes it into orbit_min.  For
  GL3 they always pass.
- Some functions are split for the proofs: `dead_scan`, `choose_term`,
  `branch` (apply, search, unapply), `enter` and `leave` (the level
  bookkeeping of apply and unapply, in loops of their own).
- `count` clamps its cap at 2^40 and tests "no c but 0" in place of "one
  c"; `list` returns a new vector; hyp0 and xs_of take the dot product bit
  by bit.
- The kernel owns its target (ckern keeps a reference).  The changes of
  the section "Closing the gap" below make up for this.

### Runs against ckern

`examples/vs_ckern.rs` runs ckern (`../admis/ckern_lib.rs`) and the
verified kernel on the same instances, with the symmetry on as the drivers
run ckern.  The verified kernel of 2026-12-12 01:17 (`runs/stage8_vs_ckern`)
and the kernel after the section "Closing the gap" (`runs/gap_vs_ckern`):

| Family | Instances | Nodes (both) | ckern | Verified, 01:17 | ckern | Verified, gap closed |
|---|---|---|---|---|---|---|
| `full_tensor_3k` (the 3x3 tensor) | 3,000 | 64,060 | 0.574 s | 0.607 s | 0.590 s | 0.600 s |
| `class460_20k` (Tomar's class 460) | 20,000 | 189,937 | 0.505 s | 0.565 s | 0.520 s | 0.523 s |
| `class460_all` (class 460, the first 4 jobs) | 306,094 | 4,083,291 | 11.487 s | 12.625 s | 12.099 s | 12.181 s |

- Every instance has the same verdict and the same number of nodes.  The
  node totals are the gate's numbers for the runs with the root test first
  (`../leancal/runs/gate/gate.txt`); the drivers run ckern that way.
- A system process used about 1.8 cores during the later runs.  Compare
  the times of one run, not the times of different runs.
- At 01:17, with the full tensor six times over, three interleaved pairs:
  ckern 3.384 to 3.398 s, the verified kernel 3.542 to 3.582 s.
- `#[inline(always)]` on the small hot functions (as ckern inlines) took
  the ratio from 1.20 to 1.05.  Earlier stages: no caches 1.9 times, caches
  without the inlining 1.2 times.
- With the symmetry off (`--nosym`) the two kernels also agree, on every
  instance (`runs/stage7_vs_ckern`).

### Closing the gap (2026-12-12)

Greg: "Yes, commit and push, then close the gap".  The proofs, the
specifications and the ghost fields compile to nothing.  So the gap was in
the executable code.  Profiles (`sample`, `examples/one_kern.rs`) showed
two causes:

- Memory allocation took 9% of the time on class 460 and 4% on the full
  tensor.  `classify` made two vectors per call, the root test copied each
  functional's Info and masks into new vectors, and `load` made five
  vectors per instance.  ckern reuses its vectors.
- The loops over the functionals of a term read the list through the
  kernel, which owns its target.  After each store into memory, the
  compiler read the list's address again.  ckern reads its target through
  a shared reference and keeps the address in registers.

Four changes, all verified (603 items, 0 errors):

1. `classify` fills two lists given by reference.  `count` and `list` lend
   it the kernel's lists `tl` and `sl` for one call.  `Kern::new` makes the
   lists once.
2. The root test lists the functionals of a term by index into the same
   two lists, in place of copies.
3. `load` fills the kernel's vectors in place.
4. The loops of `apply`, `unapply`, `enter` and `leave` are four small
   functions.  Each takes the list and the fields that it changes as
   references of their own, as `flip` does.

A first form of change 1 kept the lists in the kernel during the loops of
`count`.  It removed the allocations, but the full tensor became 7%
slower.  Variants built without the proofs then found the fast form.  The
effort log records each variant.

The verified kernel's time over ckern's time, the least of 3 interleaved
rounds of 4 passes over each family (`examples/one_kern.rs`, raw rounds in
`runs/gap_vs_ckern`):

| Verified kernel | Full tensor | Class 460 (20k) |
|---|---|---|
| Before the changes (66fe12b) | 1.043 to 1.052 | 1.109 to 1.120 |
| Changes 1 to 3 | 1.023 to 1.025 | 1.013 to 1.016 |
| Changes 1 to 4 | 1.011 | 1.008 |

- In these runs ckern is the copy in `../admis/ckern_lib.rs`, unchanged
  since 2026-12-11.
- On all of class 460 (306,094 instances), ckern took 12.10 s and the
  verified kernel 12.18 s, 0.7% more.  Before the changes it was 9.9% more.
- The changes add 256 verified lines (10,662 in all).  They took 38
  minutes of my time (09:55 to 10:33), with 4 failed Verus runs and 8
  variants built without the proofs.
- Verus checks the 603 items in 6.5 s (19 s of CPU), the same over three
  runs.
- Negative controls: Verus rejected each of 8 bugs planted in the new code:
  - a count that adds in `apply`;
  - a wrong level in `enter`, a wrong slot in `leave`;
  - swapped tight and slack lists in `classify`;
  - a column mask for a row mask, and an inverted slack condition, in the
    root test;
  - two vectors not emptied in `load`.
- One more control removed the slack filter from the root test, and Verus
  accepted it.  This is correct: a missing filter lets more pairs pass, so
  the test prunes less but never prunes wrongly.  The theorem claims only
  that a "no completion" result is right.

### Effort

| | ckern lines | Verified lines | My time | Failed Verus runs |
|---|---|---|---|---|
| All of ckern, with both pilots | 942 | 10,406 | 1 h 36 min (stages 1 to 8) | about 45 |

- Lines are counted without blanks and comments: about 11 verified lines
  for each line of ckern, as the pilots estimated.
- Verus checks the 592 items in 5.7 s (18 s of CPU).  After the section
  "Closing the gap": 603 items, 10,662 lines.
- Each stage ran negative controls in a scratch copy; Verus rejected every
  one (a flipped filter, a skipped candidate, a leaf without `found`, a
  prune at count 1, an order test with a flipped comparison, the
  symmetry scan at every depth or on every term, no invariance check, no
  clearing of a new level's valid bits, levels restored wrong, ranks read
  from the wrong level).
- The failed runs had the pilots' causes (triggers, loop isolation, bit
  operations outside bit-vector mode), plus one resource limit (`load`,
  split into functions) and two fragile steps (moved into lemmas of their
  own).

### Not verified

- ckern's own `sol_ok`, the run-time check of a found scheme.  The
  verified kernel proves its found schemes (see "The found side" below),
  so a driver of the verified kernel does not need the check.
- The drivers: admis, ipenum and the classes, which make the instances and
  join the results into rank >= 23.  The section "The theorem of the
  route" below states what they must give as two premises.
- vstd's specifications (for example of `count_ones` and
  `trailing_zeros`) and the Verus toolchain are trusted.

## The found side and the theorem of the route (2026-12-12)

Greg: "Yes, prove the found side and write the top theorem".  Both parts
verify with `--no-cheating`: 628 items, 0 errors, in 6.5 s.

### The found side

The verified kernel now keeps the scheme that it finds, as ckern does.
The scheme is the first factors `a` with the vectors `sol_b` and
`sol_c`.  For an instance with first factors a_0, ..., a_{r-1}, the
postcondition of `Kern::solve` now gives both directions:

$$\mathrm{solve}\in\{0,1,2\}\ \Longrightarrow\ \text{no nonzero } b_t,\,c_t \text{ give } \sum_{t<r} a_t\otimes b_t\otimes c_t = T,$$

$$\mathrm{solve}=3\ \Longrightarrow\ \sum_{t<r} a_t\otimes \mathrm{sol\_b}_t\otimes \mathrm{sol\_c}_t = T,\ \text{with every } \mathrm{sol\_b}_t \text{ and } \mathrm{sol\_c}_t \text{ nonzero}.$$

- The search reaches a leaf when it has assigned every term.  At a leaf
  where every residual is zero, it copies its pairs into the scheme, as
  ckern copies them into `sol`.
- `lemma_leaf_found` (`ksearch.rs`) turns the zero residuals into T(X)
  for every functional X of the search.  `lemma_decomp_on_full`
  (`kterm.rs`) turns T(X) at the unit vectors into the 81 rows of T.
- The second claim has one condition: every slice of T whose unit
  vector is not below xl is zero.  With xl = 512, as for <3,3,3>, the
  condition always holds.  ckern and vs_ckern choose xl so that it
  holds for their smaller targets too.
- The search is unchanged.  `load` empties the scheme, as ckern's `load`
  empties `sol`.  The change adds 202 verified lines.

**The tests** (`runs/found_side`, `run_found_tests.sh`).  These are the 20
tests of ckern's scheme print and the leaves of class 436 from its
regate (`../kernel/runs/scheme_print_2026-12-12`), run through
`examples/vs_ckern.rs`.  vs_ckern now checks each scheme of
the verified kernel against the 729 entries of the target, and compares
it with ckern's scheme.  It also takes ckern's options `--E` and
`--maxnodes`.

| Tests | Instances | Result, the same for both kernels | Nodes |
|---|---|---|---|
| Laderman, also with `--E 0`, and Tomar's 12 positive controls | 14 | 1 scheme each | 32 each for Laderman, 24 to 923 for the controls |
| Laderman's first factors (`la_r23`), and 4 quotients with `--E` | 5 | 1 scheme each | 25, 32, 32, 4,516,450 and 39 |
| The 23 sets of 22 of Laderman's first factors (`la_drop22`) | 23 | 19 refuted by the hyperplane count, 4 by the root test | 0 |
| The leaves of the plane cap of class 436, `--E 1,34,80`, at most 300,000 nodes | 1,253 | 83 schemes; 1,156 refuted by the search and 8 by the root test; 6 stopped at the cap | 10,322,967 |

- In every test, the two kernels gave the same verdict and the same node
  count on every instance.
- All 102 schemes of the verified kernel passed the check of the 729
  entries.  Each one is equal to ckern's scheme.
- Negative controls: Verus rejected each of 7 bugs:
  - the scheme's b copied from c;
  - a leaf test that skips the last functional, or row 8;
  - a found scheme that keeps the old vectors;
  - the decomposition claimed without the condition on the slices;
  - the lemma without the condition a_t < xl;
  - the unit vector of i taken as i.

### The theorem of the route

`src/top.rs` states the rank bound in Verus.  It proves the bound from
two named premises, so the premises list what is still open.

**The statement.**
- `is_mm3(ts)`: ts holds the 81 rows of <3,3,3> as ckern builds it.
  Entry (3i+j, 3j+k, 3k+i) is 1 for i, j, k < 3, and every other entry
  is 0.
- `decomp_of(ts, a, b, c, r)`: r terms of 9-bit vectors whose sum is
  ts.  Zero vectors are allowed.
- `rank_le(ts, r)`: some decomposition of ts has r terms.
- `rank_ge_23()`, the theorem: for every ts with `is_mm3(ts)` and every
  r <= 22, `rank_le(ts, r)` is false.

**The premises.**  `parts(p)` is the set of instances that the programs
of part p give to the kernel.  The 5 parts are those of the table "What
is here" in the repository's README: case II without the line cap,
cases I and I', the point, and the two sets of class raises.

1. `reduction(parts)`: every decomposition of <3,3,3> into at most 22
   terms with no zero factor gives a completion of an instance of some
   part.
2. `refuted(parts(p))`, for each part p: no instance of part p has a
   completion.

`theorem_rank_ge_23` proves `rank_ge_23()` from the two premises.  It
first removes every term with a zero factor (`lemma_drop_zero_terms`).

**What is proved, and what is open:**

| Piece | State |
|---|---|
| The <3,3,3> of the statement is ckern's target | proved for every tt that passes `check_mm3` (`lemma_target_mm3`); ckern's 729 entries pass |
| Terms with a zero factor can be removed | proved (`lemma_drop_zero_terms`) |
| The theorem from the two premises | proved (`theorem_rank_ge_23`) |
| One instance has no completion, at the verdicts 0, 1 and 2 | proved (`Kern::solve`) |
| No instance of a list has a completion, on one target | proved (`refute_all`, and `refute_all_mm3` for <3,3,3>) |
| A found scheme is a decomposition | proved (`Kern::solve`, verdict 3) |
| Premise 1, its mathematics: the classes of Rudich and Rousseau's table and their bounds, the capacities, and the cases I, I' and II | Tomar's Lean development proves it for his route. Here, since 2026-12-15 ("Premise 1, the reduction", below): `theorem_reduction` proves the rank bound from three smaller premises, which are the table of Rudich and Rousseau, the types of Tomar's Corollary 4.6, and the completeness of the search for the admissible sets. The ladder of class raises has run from the bounds of Rudich and Rousseau on the 66 small classes; the 21 large classes and the point are not yet run through it |
| Premise 1, its enumerations: admis, the two ipenum programs and `decode_lean_ip.py` | open for admis and `decode_lean_ip.py`; closed for ipenum by stage 7 of step 3 (below): the instances of an IP are now those of all its solutions over the labels, not those that a program listed |
| Premise 2: each program gave every instance of its part to the kernel | for parts 2 to 4, proved at run time for each IP by the verified ipenum (stages 7 and 8 of step 3: all 88 IPs PROVED); open for parts 0 and 1 (admis) |
| Verus, vstd's specifications, the Rust compiler, and the reading of instance files | trusted |

- Tomar's final theorem `R22B.rank_ge_23` comes from
  `R22B.FinalRun.rankGe23_cases`.  Its hypotheses include a line cap and
  an L479 tier.  This route searches case II without the line cap and
  has no L479 tier.  So the mathematics of its premise 1 is not exactly
  the one that his Lean development proves.
- `refute_all` is the step that a verified driver would take: it runs
  `Kern::solve` on a list of instances and proves premise 2 for that
  list.  The programs of the route still use ckern, not this step.

**Run-time controls** (`examples/top_check.rs`, `runs/found_side/top_check.out`):
- `check_mm3` accepts ckern's 729 entries of <3,3,3>.  It refuses each
  of the 729 copies with one entry changed.
- `refute_all_mm3` returns true on the 23 sets of 22 of Laderman's first
  factors, and false on all 23 of them.
- `solve` finds a scheme for Laderman's 23 first factors in 25 nodes.
  The scheme passes the check of the 729 entries.
- So the definitions are not empty: ckern's target passes `check_mm3`,
  and the verdict 3 gives it a decomposition into 23 terms.

**Negative controls.**  Verus rejected each of 10 bugs planted in
`top.rs`:
- the theorem without premise 2 or without premise 1;
- premise 2 for 4 parts only, or premise 1 for 21 terms only;
- a removal of zero terms that removes none;
- the sum lemma without its zero term;
- the bit lemma without bit 8, once in a proof step and once in its
  bit-vector claim;
- `check_mm3` without its test;
- `refute_all` that accepts a found scheme.

**Effort.**

| Part | Verified lines | Items after it | My time | Failed Verus runs |
|---|---|---|---|---|
| The found side | 202 | 612 | 20:28 to 20:42, with the tests | 0 |
| The theorem of the route | 392 | 628 | 20:42 to 20:50, with the controls | 0 |

The crate now has 11,256 verified lines, without blanks and comments.

## ipenum (step 3, started 2026-12-12)

Greg: "Start step 3: verify the ipenum programs with Verus".  The route
runs one ipenum, `../classes/ipenum.rs`, for the point and for both sets
of class raises.  `PLAN_ipenum.md` has 8 stages, and all 8 are done.
The search, the build of its model, the leaves, the split into jobs,
the orbit argument and the threads are verified.  The theorem of each IP
is proved at run time, and stage 8 proved it for all 88 IPs of the
route.  After stage 8, one verified entry point runs every step of an IP
(the last section).

**The theorem so far** (`IpSearch::dfs`, `src/ip_search.rs`).  Every
solution of the IP that extends the prefix, and that is canonical for
the listed group elements, reaches a leaf.
- A solution is a strictly increasing sequence of R elements, the copies
  of the labels.  Its copies of a label come first copy first, and it
  has at most cap(U) elements in each row U.
- Two sets compare by the least element of their symmetric difference:
  the set that holds it is the smaller.  A solution is canonical when no
  listed group element maps it to a smaller set.

**What is verified:**
- ipenum's tests, in its order: too few elements left in the pool, the
  canonicity test, and the look-ahead on the rows that can still bind.
  `--dual` is left out, because the route never used it.
- The pool and `forb`: what a candidate forbids is exactly the union of
  the rows with one place left that hold it.
- The live list of the canonicity test (`src/ip_canon.rs`).  Each kept
  entry is right for the child.  A dropped group element makes no
  completion non-canonical.  A refuted child has no canonical
  completion.  One step needs a count: a set and its image under a group
  element have the same size.
- The counts (`src/ip_bits.rs`): `count_ones` of a word is the number of
  its set bits.  A strictly increasing sequence inside a set has at most
  as many terms as the set has elements.

**Checks:**
- Negative controls: Verus rejected each of 7 planted bugs in stage 2
  and 9 in stage 3.  The ninth ignores a refutation by the canonicity
  test.  It fails where the child needs its complete live list: the test
  completes that list only when it passes.
- Runs (`runs/ipenum_stages_1_3`, `examples/ipenum_v.rs`): the verified
  search and ipenum give the same nodes and solutions on all 66 small
  classes, with their group (stage 3) and without it (stage 2).
- On class 460, the gate, both give 10,989,005 nodes and 2,037,189
  solutions, Tomar's number of leaves.
- In these runs, a copy of ipenum's `load_model` builds the model.
  Stage 4 verifies that part (next section).

**Effort:** stages 1 to 3 took 21:00 to 21:40 of my time, with 14 failed
Verus runs.  The `ip_*.rs` modules have 3,031 verified lines, and the
crate has 14,292.

### Stage 4: the model from the IP file (2026-12-12)

`src/ip_build.rs` builds the model of the search from the IP file, as
ipenum's `load_model` does.  The driver still reads the file.  It splits
each line into numbers and passes every row on, rows of one label
included.  The verified function `build` does the rest.

- The bound of each label: the least of R and of the capacities of the
  rows that hold the label.
- The elements: the copies of the labels, in the order of the run.
- The rows that can bind, over the elements.
- The group on the elements, `gsuf`, `above` and `pool0`.

**The theorem.**  The feasible sequences of the model are exactly the
elements of the solutions over the labels.
- A solution over the labels takes c[l] copies of each label l, R in
  all.  Each row of the file holds at most its capacity of them.
- The elements of such a solution are the first c[l] copies of each
  label l, in increasing order.

`theorem_lfeasible` proves that these elements are a feasible sequence.
`theorem_efeasible` proves the converse: each feasible sequence holds the
elements of the solution that counts its copies.  Every row of the file
counts.  This includes the rows of one label and the rows that the model
leaves out.

**What the build refuses.**  It returns None, and the driver stops, on
the inputs on which ipenum also stops.
- More than 256 copies.
- A negative capacity in a row of more than one label.
- An order that does not list each label once.
- A group element that changes the bound of a label.

It also refuses inputs that ipenum does not check.
- A label out of range, or twice in one row.
- A group element that is not a permutation of the labels.
- A negative capacity in a row of one label.  ipenum reads it as 0, so
  its solutions would differ from those over the labels.

No IP of the route has any of these.  The build keeps each group element
once, as ipenum does.  The proof does not need this: each kept element
is the lift of a permutation of the file.

**Negative controls** (`runs/ipenum_stage4/controls.py`).  Verus
rejected 16 planted bugs.  One of them drops a row that can bind.  Another reads a negative capacity as 0.  The
17th control keeps the repeated group elements.  It verifies, as
planned.

**Runs** (`runs/ipenum_stage4`).  The build accepts all 88 IPs of the
route, with the orders of the route's runs.  Its model equals that of
ipenum's `load_model` in every field (`compare_models.log`).

The point's IP has 417,198 rows.  Its model has 252 elements, 415,988
rows that can bind and 1,151 group elements.  The build takes 0.02 s.

With the verified build, the search and ipenum give the same nodes and
solutions on the 66 small classes and on class 460
(`compare_with_group.log`).  They also agree on the small classes
without their group (`compare_without_group.log`).

**Effort:** stage 4 took 23:21 to 23:50 of my time, with 4 failed Verus
runs.  `ip_build.rs` has 1,747 verified lines.  The `ip_*.rs` modules
have 4,778, and the crate has 16,040.

### Stage 5: the leaves (2026-12-13)

`src/ip_leaf.rs` is ipenum's leaf with `--complete --E`.  The leaf's
instance goes to the verified kernel.  The kernel's target is the
quotient of <3,3,3> by E, the span of the given vectors.  The kernel
refutes the instance, or the leaf goes to the hard list.  The hard list
holds the leaves with a scheme found and the leaves over the node limit.

**The map modulo E.**  k functionals fx[0..k) give the map: bit i of the
image of a 9-bit vector a is the dot product of a and fx[i].  So the map
is linear.  `IpLeaf::new` computes the functionals as ipenum computes its
table lt.  Then it checks at run time that the map sends each vector of
E to 0.  The proofs need only this check, not the computation.

**The quotient.**  Row y of slice i of the quotient of a target T is
T(fx[i]) for i < k, and 0 for the other slices.  `quot_tt` builds the
quotient of <3,3,3>, and the kernel gets it as its target.

**What is proved** about the map and the quotient:
- `lemma_quotient`: a decomposition (a, b, c) of a target T gives the
  decomposition (q(a), b, c) of the quotient, with q(a) the images of a.
- `lemma_coset`: two vectors that differ by an element of the span of E
  have the same image.  So the instance depends only on the cosets.

**What is proved** about the leaves:
- `IpLeaf::leaf`: the kernel refutes the leaf's instance, the images of
  the vectors of its labels, or the leaf goes to the hard list.
- `run_search` and `theorem_leaves`: take a solution over the labels
  whose elements are canonical.  After the search from the root, its
  instance has no completion on the quotient, or its elements are in the
  hard list.

**Changes:**
- The leaf calls `Kern::solve_noroot` (`src/kload.rs`): `solve` without
  the root test, as ipenum calls ckern at a leaf.  Its claims are those
  of `solve`.
- `dfs` takes the leaf as a parameter.  The facts about the leaf are
  opaque in `dfs`, and lemmas carry them.  `dfs` needs `rlimit(40)`, 4
  times the default.

**What the setup refuses.**  It refuses a vector of E or of a label that
is 0 or not below 512.  It also refuses a map that does not send E to 0,
an element whose image is 0, and R above 32.  No IP of the route has any
of these.

**Negative controls** (`runs/ipenum_stage5/controls.py`).  Verus
rejected 16 planted bugs.  One of them counts a leaf over the node limit
as refuted, and another builds the instance from the next element.  The
17th control puts the root test first.  It verifies, as planned: the
root test refutes more instances and changes only the kernel's node
counts.

**Runs** (`runs/ipenum_stage5`).  `examples/ipenum_v.rs` now takes
`--complete --E`, `--maxnodes` and `--hard-out`, as ipenum.  It ran on
the 66 small classes and on class 460, with the options of the route.
The references are ipenum's records from the route.  All 67 runs give
ipenum's solutions, refutations, leaves over the node limit and nodes of
the kernel (`compare_complete.log`).  Their search nodes equal those of
stage 4, and each element's value equals ipenum's lt.

The 66 small classes:
- 16,528,928 solutions, Tomar's number of leaves.  The kernel refutes
  16,528,717 of them and stops 211 at the node limit.
- 5,874,532,316 nodes of the kernel and 211 hard leaves, as ipenum.

Class 460, the gate:
- 2,037,189 solutions, all refuted, and 50,551,201 nodes of the kernel,
  as ipenum.
- On one thread it took 141.0 s, and ipenum 139.4 s
  (`timing_c460.txt`).

**Time.**  The 67 runs took 3.0 CPU-hours in 71 minutes, 12 at a time.
65 classes finished within 9 minutes.  Classes 303 and 321 took 3,774 s
and 4,251 s, each on one core.  For most of that hour the other cores
were idle.  Stage 6 lets the driver split a class into jobs, as ipenum
does.

**Effort:** stage 5 took 11:15 to 12:55 of my time, with 4 failed Verus
runs.  From 11:55 to 12:48 I waited for classes 303 and 321.  `ip_leaf.rs` has 986 verified lines, `dfs` 33 more and
`solve_noroot` 80.  The `ip_*.rs` modules have 5,797 verified lines, and
the crate has 17,140.

### Stage 6: the jobs (2026-12-13)

`src/ip_job.rs` verifies ipenum's split into jobs.  With `--split D`,
ipenum's top search stops at the nodes of depth D and lists them as
jobs.  Threads then take the jobs one at a time.  Each thread keeps one
search, and `run_job` rebuilds the state of a job's prefix before it
searches below it.  It keeps the depths that the prefix shares with the
thread's previous job.

**The split.**  At a node of depth D, `dfs` lists the prefix
(`IpLeaf::job`).  The ghost set of leaves then gets every sequence that
extends the prefix.  So the proof that `dfs` misses no solution stays as
it was.  `leaves_done` now also says that with a split, every member of
the set extends a job.  The set is infinite, so the leaves are now a
ghost `ISet`: in this Verus, `Set` holds only finite sets.

**The state between jobs.**  `IpSearch::ready` says that each depth up to
the prefix holds the state of that part of the prefix: the rows that can
still bind, the pool, and the live list of the canonicity test.  A new
search is ready, and `run_job` leaves its search ready.

**The replay.**  `replay_step` is one step of ipenum's run_job: the next
element of the prefix, its tests, and the state of the next depth.  It
makes ipenum's three tests.  The element must be in the pool, and a
first copy or the next copy of the last element.  The prefix must stay
canonical.  As ipenum, it makes neither the count test nor the
look-ahead, so `child_rows` now takes a flag for the look-ahead.

**What is proved** about the split and the jobs:
- `run_split`: every feasible canonical sequence extends a job.
- `run_job`: every feasible canonical sequence that extends the job is
  a leaf of the thread's search.  When the prefix is not a node of the
  search, `run_job` returns false, and no feasible canonical sequence
  extends it.

**What is proved** about the split search as a whole:
- `run_jobs` and `run_split_search`: the jobs in turn on one search, and
  the whole split search on one thread.  With the completion search,
  every feasible canonical sequence is refuted or in the hard list, as
  `run_search` proves without the split.

**Not proved:** the driver's threads.  Each thread calls `run_job` on the
jobs that it takes.  The driver checks at run time that every job ran
once, and it adds up the threads' counts and hard lists.

**Changes:** the leaf also keeps ipenum's check value, the sum over the
leaves of a hash of the vectors of their labels.  It is a statistic: the
proofs do not use it.

**Negative controls** (`runs/ipenum_stage6/controls.py`).  Verus rejected
17 planted bugs, each where its bug is.  Some leave a job out of the
list, skip a test of the replay, or keep a depth of the previous job.
The 18th control replays every
job from the root.  It verifies, as planned: keeping the shared depths
only saves time.

**Runs** (`runs/ipenum_stage6`).  `examples/ipenum_v.rs` now takes
`--split`, `--threads` and `--job-stats`, as ipenum.  It ran the 66 small
classes and class 460 with the route's options: split 5 for the small
classes, and split 6 for class 460.  The references are ipenum's records
from the route.

In all 67 runs, the counts, the check value and the hard leaves equal
ipenum's (`compare_split.log`).  So do all 43,529 job lines, in every
field but the seconds.

The 66 small classes have 16,528,928 solutions, Tomar's number of
leaves.  The kernel refutes 16,528,717 of them and stops 211 at the node
limit.  It takes 5,874,532,316 nodes.  Class 460 has 2,037,189
solutions, all refuted, in 3,201 jobs.

**Time.**  The 67 runs took 20.8 minutes, against 71 minutes in stage 5.
Classes 303 and 321 ran at the same time as the other 65 classes, on 4
and 5 threads.  Class 303 took 1,140 s, against 3,774 s on one thread in
stage 5.  Class 321 took 1,250 s, against 4,251 s.

Each of these two classes ends with one long job.  At depth 5, job 26 of
class 303 took 1,489 s in the route, and job 29 of class 321 took
1,498 s.  So the two runs end when their longest job ends, whatever the
number of threads.

**A deeper split** (`deeper_split.sh`, `deeper_split7.txt`).  At split 7
the two classes have 7,329 and 11,361 jobs.  Their longest jobs took
615 s and 630 s, against 1,130 s and 1,247 s at split 5.  The two classes
ran at once on 6 threads each and took 773 s and 926 s.  Their totals
and hard leaves are those of split 5: the split changes only how the
work is cut into jobs.

**Threads against ipenum.**  Class 460 at split 6 on 10 threads took
30.23 and 30.51 s, and ipenum took 30.03 and 30.04 s, in turn
(`timing_c460.txt`).  So the verified driver is 1.01 times slower, as on
one thread in stage 5.

**Effort:** stage 6 took 14:58 to 16:25 of my time, with 2 failed Verus
runs.  From 15:31 to 16:23 the gate, the timed pass and the other runs
went on; I wrote the records meanwhile.  `ip_job.rs` has 624 verified
lines, `ip_leaf.rs` 166 more and `ip_search.rs` 19 more.  The `ip_*.rs`
modules have 6,606 verified lines, and the crate has 17,950.

### Stage 7: the orbit argument and premise 2 (2026-12-13)

ipenum lists only the canonical solutions, those that no listed group
element maps to a smaller set.  So the theorem of an IP needs two facts
about each group element.  It keeps the rows of the file with their
capacities.  And it maps a solution whose instance has a completion to
another such solution.

The IP files give only the permutations of the labels, so stage 7 checks
these facts at run time.  A prototype (`examples/ipgroup.rs`, not
verified) first found them in all 88 IP files of the route.  Each
permutation comes from a symmetry of <3,3,3> that fixes E:
X -> A X B^-1, or X -> A X^T B^-1 for half of them.

**The group, checked** (`src/ip_orbit.rs`, `src/ip_sym.rs`).  For each
group element of the model, the driver finds witnesses
(`group_witnesses` in `examples/ipenum_v.rs`, not verified).
`GroupCheck::check` then tests three things:
- The element is the lift of a permutation p of the file, and pinv is
  the inverse of p.

- p keeps the rows: the labels of each row come from those of another
  row, the witness, whose capacity is at most that of the row.

- A symmetry of the quotient target maps the value of each element to
  the value of its image (`check_sym`, `check_values`).

The symmetry has three maps.  P acts on the first factor through k
functionals.  Q and R act on the second and third factors through the
images of the unit vectors.  For a transposed symmetry, the second and
third factors also change places.

**What is proved** about one group element:
- `lemma_sym_completion`: under a checked symmetry, an instance with a
  completion keeps one.

- `lemma_tsum_perm`, `lemma_completion_perm`: a sum, and so a
  completion, does not depend on the order of the terms.

- `lemma_lfeasible_act`: a permutation that keeps the rows maps
  solutions over the labels to solutions.

In `lemma_sym_completion`, P goes through `lemma_quotient` of stage 5,
the swap through `lemma_swap`, and Q and R through
`lemma_sym_transform2`.  That lemma is `lemma_sym_transform` of `sym.rs`
with two targets.

**What is proved** about the IP:
- `theorem_ip`: the theorem of the IP, from the check of the group and
  the refutations of the search.

- `ip_theorem_run`: the theorem at run time; it returns true only when
  the theorem holds.

- `lemma_ip_refuted`: then premise 2 of `top.rs` holds for the instances
  of the IP.

`theorem_ip` says: assume every group element of the model passed the
check, and no feasible canonical sequence has an instance with a
completion.  Then no solution over the labels has an instance with a
completion.  `ip_theorem_run` runs the search on one thread, refutes the
hard list with the kernel (node limit 2,000,000,000), and then applies
`theorem_ip`.

The proof of `theorem_ip` is a descent.  Take a solution with a
completion.  When its elements are not canonical, a group element maps
them to a smaller set: the elements of another solution, which also has
a completion.  The set read as a binary number grows at each step, and
it is bounded.  So the descent ends at a canonical solution, which the
search refuted.

**Not proved:** the driver.  It reads the file and searches for the
witnesses, and the check makes that search safe.  It must also pass the
same IP, model and leaf to the check and to the theorem.

**Changes:** the leaf keeps the rows of its target as a vector
(`rows_from_tt`), proved equal to the kernel's rows.  Four lemmas of
`sym.rs` and `qval_exec` of `ip_leaf.rs` are now public.

**Negative controls** (`runs/ipenum_stage7/controls.py`).  Verus
rejected 15 planted bugs, each where its bug is.  Some skip a part of
the check of the group.  Others keep the swapped factors in their order,
or take the descent's next step on the same solution.  The 16th control
runs the search without the split and verifies, as planned.

At run time, `--spoil-rows` and `--spoil-sym` spoil one witness of each
group element.  Then no element passes the verified check, and the
theorem is not proved.

**Runs** (`runs/ipenum_stage7`).  The verified check of the group passed
on all 88 IP files of the route: 1,845 group elements of the models,
the 1,933 permutations of the files less the 88 identities
(`group_all.log`).  The point, with 1,151 elements and 417,198 rows,
took 115 s.

The verified theorem ran on the 66 small classes and on class 460, with
the options of the route, one thread a class (`theorem_all.log`).  It
printed PROVED for all 67.  The counts of each search equal ipenum's
records from the route.  The 211 leaves of the small classes over the
node limit were refuted with the limit 2,000,000,000.

The 67 runs took 3.2 CPU-hours in 73 minutes, 12 at a time.  Classes 303
and 321 took 4,032 s and 4,377 s on one thread each.  The theorem runs on
one thread because the threads of stage 6 are outside the proof.

**Effort:** stage 7 took 20:05 to 21:45 of my time, with 4 failed Verus
runs.  From 20:44 to 21:42 classes 303 and 321 ran, and I wrote the
records.  `ip_sym.rs` has 576 verified lines, `ip_orbit.rs` 933, and
`ip_leaf.rs` 79 more.  The `ip_*.rs` modules have 8,194 verified lines,
and the crate has 19,540.

### The theorem on threads (2026-12-13 and 2026-12-14)

`ip_theorem_run` runs on one thread.  So classes 303 and 321 took more
than an hour each, and the point and the 21 large classes would take
days.  `src/ip_threads.rs` runs the theorem on threads, inside the proof.

**How it runs:**
- The top search splits the IP into jobs (`run_split`), and `refine`
  splits the jobs chosen as heavy again at a deeper depth (`make_jobs`).

- Each thread builds its own leaf on the target of the main leaf
  (`IpLeaf::from_parts`).  It runs jobs on its own search, and then it
  refutes its own hard list.

- The threads are vstd's spawn and join, with the shared data in Arc.

**Two ways to hand out the jobs:**
- A shared counter (`ip_theorem_queue`, the default): a free thread
  takes the next job, as in ipenum.

- Fixed shares (`ip_theorem_threads`, `--round-robin`): thread t of n
  takes the jobs t, t + n, t + 2n, and so on.

The proof does not use the counter.  Each thread lists the jobs that it
ran, and the main thread checks at run time that every job is in a list.

**What is proved:**
- `refine`: every feasible canonical sequence that extends a job
  extends a job of the refined list, whatever jobs are chosen.

- `thread_work_queue`: every job in the list of the thread is refuted
  (`ran_good`).  No feasible canonical sequence that extends it has an
  instance with a completion.

- `thread_work`: the same for the fixed share of a thread
  (`thread_good`).

- `ip_theorem_queue`, `ip_theorem_threads`: after the joins, every job
  is refuted.  So the premise of `theorem_ip` holds, and the function
  returns true only when no solution over the labels has an instance
  with a completion.

The driver chooses the heavy jobs from an earlier job log of the same
split (`--refine`, `--refine-secs`).  The choice needs no proof.

**Changes:** `run_job` takes a leaf that splits, when the split is at
least the length of the prefix.

**Negative controls** (`runs/ipenum_threads/controls.py`).  Verus
rejected 14 planted bugs, each where its bug is.  Some skip the
refutation of a thread's hard list, or give a thread the jobs of another
thread.  Others list a job that did not run, or skip the check that
every job is in a list.  Three plant a bug in the split of a heavy job.

Two more controls verify, as planned.  The first refutes the hard lists
with the node limit of the search.  The second ignores a thread of the
shared counter that stopped with an error.  The jobs of that thread are
then in no list, so the run fails.  With fixed shares, Verus rejects
the same change.

**Runs** (`runs/ipenum_threads`).  With fixed shares, the theorem ran on
the 66 small classes, class 460 and the point, one IP at a time on 12
threads (`theorem_threads.log`).  All 68 were PROVED, with the counts of
the single-thread theorem and, for the point, of ipenum's route log.
The point took 31 minutes, against 27 minutes for ipenum on 14 threads
in the route.

With the shared counter, the final driver ran on the same 68 IPs
(`theorem_queue.log`).  All 68 were PROVED again.  Four results equal
ipenum's route records in every run: the nodes of the search, the
leaves, the check value, and the counts of the completion search.

**Time with fixed shares.**  Class 303 took 4,032 s on one thread in
stage 7.  On 12 threads it took 966 s at split 7.  At split 5, with its
4 jobs over 300 s split again at depth 9, it took 752 s.  Those 752 s
are 4,465 CPU-seconds: the threads were busy only part of the time.  A
thread behind a heavy job keeps the rest of its share, and the free
threads cannot take it.

More threads than cores help.  On 48 threads at low priority (nice 10),
the system balanced the work: 444 s for 4,881 CPU-seconds, 9% more CPU
time.  Stage 8 ran 20 of the 21 large classes on 52 threads in this way.

**Time with the shared counter** (`timing_modes.txt`, a timed pass with
10 threads).  On class 460, ipenum took 30.5 and 30.2 s.  The verified
theorem took 30.4 and 30.7 s with the counter, and 33.3 and 33.6 s with
fixed shares.  So the theorem takes 1.01 times ipenum's time with the
counter, and 1.10 times with fixed shares.

On class 303 with its 4 heavy jobs split again, the theorem took 489 s
with the counter and 633 s with fixed shares.  With fixed shares, the
last 3 minutes ran on 4 threads or fewer.  In the route, ipenum took
1,503 s for this class, because its longest job took 1,489 s.

### Stage 8: the runs (2026-12-14)

The verified theorem ran on every IP of parts 2 to 4 of the route: the
point, the 21 large classes and the 66 small classes.  All 88 runs
printed PROVED: no solution over the labels of the IP has an instance
with a completion.  With `lemma_ip_refuted`, that is premise 2 of
`top.rs` for the instances of these 88 IPs.

| Part of the route | IPs | Leaves | Over the node limit | CPU-hours | CPU-hours of ipenum in the route |
|---|---|---|---|---|---|
| 2: the point | 1 | 7,409,768 | 0 | 5.2 | 4.75 |
| 3: the large classes | 21 | 6,180,960,325 | 56 | 152.2 | 152.6 |
| 4: the small classes | 66 | 16,528,928 | 211 | 3.8 | 3.6 |

The leaves are the canonical solutions that the search lists, and their
numbers are Tomar's.  The kernel refuted every leaf.  It refuted the
leaves over the node limit of 1,000,000 with the limit 2,000,000,000.

**Against ipenum's records from the route.**  For each of the 88 IPs,
five counts equal ipenum's:
- the leaves;

- the leaves refuted inside the node limit;

- the leaves over the node limit;

- the nodes of the completion search;

- the nodes of the search.

The check value equals ipenum's for the point, class 460 and the 66
small classes.  The builds that ran the 21 large classes did not print
it.  The runs through the entry point print it for all 88 IPs (see
"The entry point").

**How the large classes ran** (`runs/ipenum_stage8`).  Each class ran
alone, with the route's order of the labels and the route's split.  The
jobs that took more than 300 s in the route's job logs were split again
4 levels deeper.  That is 218 jobs in 6 classes, and 98, 83 and 24 of
them are in classes 487, 490 and 485.  20 classes ran on 52 threads with
fixed shares, at low priority.  Class 487, the largest, ran on 14
threads with the shared counter (`theorem_large.log`).

**The nodes of the search in the large classes** (`nodes_check.txt`).
In the builds of these runs, the node count left out the nodes between
the two split depths of a job that was split again.  `nodes_check.sh`
adds them with the final driver.  The sums equal ipenum's totals in all
21 classes.

The route's log of class 487 has no total, because the route stopped
that run to split its last job by hand.  The total of that class is the
sum of the nodes of the top search and of the jobs.  In the other 20
classes, that sum equals the total of the log.

**Time.**  The 88 runs took 161.3 CPU-hours, against 161.0 for ipenum
in the route.  The 21 large classes took 12.5 hours on the machine,
against 16 hours in the route.  The second split of the heavy jobs gives
most of that difference.  Class 485 took 3.9 hours in the route, with
4.2 busy cores on average, and 1.6 hours here.  The point and the small
classes ran beside class 487, so their elapsed times (64 and 77 minutes)
say little.

**The builds.**  The runs used three builds, each of code that Verus
had verified:
- the 20 large classes: the build before the shared counter (914
  items);

- class 487: the build with the shared counter (920 items);

- the point and the 67 classes of the last gate
  (`runs/ipenum_threads/theorem_queue.log`): the final build, which also
  fixes the node count and prints the check value (920 items).

**Not proved by these runs:**
- Premise 1 of `top.rs`, the reduction.  It says that these 88 IPs, with
  cases I, I' and II, hold every decomposition with 22 terms or fewer.

- Premise 2 for parts 0 and 1 of the route, the searches of admis.

- The driver.  It reads the files and searches for the witnesses of the
  group.  It also gives the same IP, model and leaf to the check of the
  group and to the theorem.  The entry point of the next section now
  does that last part inside the proof.

### The entry point (2026-12-14)

Greg: "Yes, commit and push, then do the verified entry point."

**Before.**  The driver called the verified steps one by one: the build,
the leaf setup, the check of each group element, and then the theorem.
The driver is not verified.  So no proof said that it gave the same IP,
model and leaf to the check of the group and to the theorem.  A check by
hand stood in for that proof.

**Now.**  `ip_prove` (`src/ip_entry.rs`) does every step in one verified
call.  It has no precondition, so a caller outside the proof cannot
break one.  Its inputs are what the driver reads or finds:
- the IP, the order of the labels, the vector of each label, and vectors
  that span E;

- the node limits, the split, the heavy jobs and the number of threads;

- the witnesses of the group elements.  A search that is not verified
  finds them, and the verified check tests each one, as before.

`ip_prove` returns true only when `ip_proved` holds.  The driver's
`--theorem` now calls it.

**The statement** (`ip_proved`).  It names only the IP, the vectors of
the labels and the vectors that span E.  It says that three things
exist:
- a model and a layout of the elements that `build_ok` ties to the IP;

- a linear map on the first factors that is zero on every vector of E;

- the quotient of <3,3,3> under that map.

With them, for every solution over the labels, the images of the vectors
of its elements have no completion on that quotient.  `lemma_ip_proved`
gives these three things back, in the form that `lemma_ip_refuted`
takes for premise 2 of `top.rs`.

**What a run still trusts.**  The driver reads the file, the vectors and
E, and it prints the result.  The theorem is about the IP as the driver
read it.  The definitions of the statement, Verus and the Rust compiler
are trusted as before.

**Negative controls** (`runs/ipenum_entry/controls.py`).  Verus rejected
6 planted bugs, each where its bug is:
- the leaf set up for other labels than those of the elements;

- the leaf set up for another E;

- every group element marked as checked, without a check;

- the theorem run on another leaf than the leaf of the group check;

- the theorem run on another model than the model of the group check;

- true returned whatever the theorem returned.

A seventh control verifies, as planned.  It drops the entry point's own
test that every group element passed.  The theorem functions make that
test themselves.

**At run time.**  With one witness of each group element spoiled, no
element passes, and the theorem is not proved.  With the E of another
class, the search finds no witness, and the theorem is not proved.

**Effort.**  `ip_entry.rs` has 200 verified lines.  Verus verified it at
the first run: 923 items, 0 errors.

**Runs** (`runs/ipenum_entry`).  `run_all.sh` ran all 88 IPs of parts 2
to 4 through the entry point, from 14:14 on 2026-12-14 to 02:36 on
2026-12-15.  It ran one IP at a time on 14 threads with the shared
counter, at low priority.  One build ran them all: the build of the
sources of commit 87cf44a (923 items).  All 88 runs printed PROVED.

| Part of the route | IPs | Leaves | CPU-hours | Time on the machine | Record |
|---|---|---|---|---|---|
| 2: the point | 1 | 7,409,768 | 5.3 | 26.5 minutes | `theorem_small_point.log` |
| 3: the large classes | 21 | 6,180,960,325 | 153.2 | 11.35 hours | `theorem_large.log` |
| 4: the small classes | 66 | 16,528,928 | 3.6 | 34 minutes | `theorem_small_point.log` |

**Against ipenum's records from the route.**  Four results equal
ipenum's in each of the 88 runs: the nodes of the search, the leaves,
the check value, and the counts of the completion search.  The route's
log of class 487 has no total, so its job log gives the reference of
that class.  Its nodes are the nodes of the top search plus the nodes of
the jobs, as in stage 8.  Its check value is the sum of the check values
of the jobs, modulo 2^64.

`check_values.txt` supports that reference.  In the other 20 large
classes, the same sum equals the check value of the route's total.

**Time.**  The 88 runs took 162.1 CPU-hours, against 161.3 in stage 8
and 161.0 for ipenum in the route.  The 21 large classes took 11.35
hours on the machine.  They took 12.5 hours in stage 8 and 16 hours for
ipenum in the route.  The point took 26.5 minutes, against 27.5 minutes
for ipenum in the route.

### The run scripts work from any copy (2026-12-15)

Greg: "Yes, change the five scripts and test them".

**The defect.**  An order record of the route,
`../classes/runs/full/order_C.chosen`, holds the path of the order file
of class C.  It is the path on the machine of the route's run.  Four scripts gave that path to the programs as it stands.
So they ran only in that folder of that machine:
- `runs/ipenum_stage7/group_all.sh`;

- `runs/ipenum_stage8/theorem_large.sh`, which
  `runs/ipenum_entry/run_all.sh` also runs;

- `runs/ipenum_stage8/nodes_check.sh`;

- `../classes/runs/full/j639/run.sh`, the run of job 639 of class 487 in
  parts.

A fifth script reads these records, `runs/ipenum_stage4/compare.sh`.  It
already mapped the path, so it needed no change.

**The change.**  Each of the four scripts now takes the part of the
recorded path after the folder of this port.  That part names the same
file in any copy of the repository.  The order records are unchanged.
For 16 classes the order file is a file of this repository.  For the
other 5 it is Tomar's order file under `inputs/`.

**The test** (`runs/any_copy/test.sh`, `test.txt`).  It runs the five
scripts in three places:
- the repository itself;

- a clone at another path, with the records as they are;

- a clone whose order records name a folder that does not exist.  That
  is the state of a reader's machine.

Each result is compared with a committed record.  In the third place,
the four scripts of the commit before the change are the control.

All 20 checks passed:
- **The theorem on class 460:** PROVED in the three places, with the
  line of `runs/ipenum_entry/theorem_large.log`.  In the first clone it
  ran through `run_all.sh`.

- **The node check** on those logs: equal to its record.  The check of
  the check values passes on the log of the first clone.

- **The group check on all 88 files:** equal to the record of stage 7
  in the three places.

- **The models of all 88 IPs** (`compare.sh models`): equal to the
  record of stage 4 in the three places.

- **Job 639 of class 487:** in both clones the script reads its 6,050
  finished parts back and gives the route's total.  Without its job log
  it searches.  The test stopped it after 25 s, and the 33 parts that it
  had finished equal the route's lines.

- **The controls:** in the third place, each of the four old scripts
  fails.  The programs cannot read the order file.

The script `j639/run.sh` writes into its own folder, so the test runs it
in the clones only.

**What a clone needs.**  The test gives the clones what a reader
provides: the inputs, the job log of class 460 from its compressed copy,
and the two programs.

### Other tensors with the same verified code (2026-12-15)

Greg asked for a paper on the verified code:
`doc/verus_rank23.tex` and `doc/verus_rank23.pdf` at the top of the
repository.  Two runs for the paper use the verified code on tensors
with a known rank.  No verified source changed, so the 923 items are as
before.

**<2,2,2> with the kernel alone** (`examples/mm2.rs`, `runs/mm2`).  The
kernel takes each target of 9 x 9 x 9 entries.  <2,2,2> is in the upper
left 2x2 block, and a first factor is one of the 15 nonzero 2x2
matrices.  The driver makes each multiset of r first factors.
- For each r from 1 to 6, `refute_all` returns true.  So none of the
  54,263 multisets has a completion, and <2,2,2> has no scheme with 6
  terms or fewer.

- For r = 7, `Kern::solve` finds a scheme for 6 of the 116,280
  multisets, with 48 nodes in all.  One of the 6 has the first factors
  of Strassen's algorithm.

- The run takes 0.8 s on one efficiency core (`mm2.log`).  The driver is
  not verified: it makes the 729 entries of the target and the
  multisets.

**<2,2,3> through the entry point** (`runs/mm223`).  <2,2,3> is the
quotient of <3,3,3> by E, the span of the five matrix units outside the
upper left 2x2 block of the first factor (`--E 4,32,64,128,256`).
`make_ip.py` writes an IP for each R from 1 to 11.

Each IP has 15 labels, no rows, and the identity as its only group
element.  Each multiset of R labels is then a solution.
- `ip_prove` returns true for each R from 1 to 10.  So none of the
  3,268,759 multisets has a completion, and <2,2,3> has no scheme with
  10 terms or fewer.

- For R = 11 it returns false, which is right.  The verified search
  without `--theorem` finds 522 solutions with a scheme among the
  4,457,400.

- The 11 runs take 5 seconds on the four efficiency cores.

**Class 406 as a worked example** (`runs/c406`).  The IP of class 406
has one leaf.  `run.sh` runs it through the entry point, and it lists
the leaf with ipenum: 18 labels, the label with the vector 2 twice.

**Two numbers for the paper.**
- Verus checks the 923 items in 10.2 s on the machine, with 46.6
  CPU-seconds (2026-12-15, beside jobs of another session).

- The CPU-hours of the runs through the entry point, in the section
  above, are user time: 162.1 for the 88 IPs.  With the system time
  they are 162.3: 5.29 for the point, 153.4 for the large classes and
  3.63 for the small classes.  The system time is 18 s, 641 s and 12 s.
  The route's 161.0 CPU-hours for ipenum are user plus system time.

**A limit of the driver.**  When a threaded run is not proved, the
verified function returns no counts.  The driver's line of counts then
shows zeros and a wrong node count.  `runs/mm223/run.sh` takes the
counts of such a run from the search without `--theorem`.

### The verified driver writes the schemes that it finds (2026-12-16)

Greg asked that the verified driver print the schemes that it finds.
Before, the search of <2,2,3> with 11 terms counted 522 schemes, but
only the unverified ipenum printed them (Table 13 of the paper).
- **The leaf** (`src/ip_leaf.rs`).  When the kernel finds a scheme, the
  leaf keeps the kernel's second and third factors, for the first
  `keep` schemes (0 by default).  They are data: no statement of the
  leaf uses them.  Three lists of the type of the hard list hold them.
  A first version with one list of triples broke the proof of
  `ip0_make` in `main_search.rs` in the wide build, with no change to
  that file.

- **The check** (`src/scheme.rs`).  `check_scheme(e, a, b, c)` reads
  only the terms.  It returns the nonzero elements of the span of E
  when, on each target that is <3,3,3>, the terms are a decomposition
  modulo E (`decomp_mod`), the first factors are nonzero 9-bit vectors
  outside E (`avoid`), and the second and third factors are nonzero
  (`nz_pairs`).  Then `lb_ok(ts, elist, r + 1)` is false: R(E) <= r.
  The check tries the 512 functionals of 9 bits.  A lemma says that
  only the 9 low bits of a functional count.

- **The driver** (`examples/ipenum_v.rs`).  `--schemes-out FILE` and
  `--schemes-max N` (100 by default, as ipenum), without `--theorem`.
  The first factors are the vectors of the labels.  Each line has the
  form of ipenum's lines, with one verified check in place of ipenum's
  two checks.  `--spoil-scheme K` is a control at run time.

- **Verus**: 1,164 items in each build (1,154 before).  Seven planted
  changes in `scheme.rs` are rejected (`runs/mm223_schemes/controls.py`
  and `controls.log`).

**Runs** (`runs/mm223_schemes`: `run.sh`, `run.log` and the 100 lines
`r11_schemes.txt`).
- On one thread, the 100 lines are equal to ipenum's 100 lines in
  `doc/verus_rank23_scheme223.txt`: the same jobs, in the same order,
  with the same 11 terms.  The counts are as before.

- All 522 schemes pass the verified check, on one thread and on four
  threads, with the same lines.  `doc/verus_rank23_scheme223.py` passes
  all 522 too.

- Controls at run time: a change of the first first factor or of the
  first third factor, an added term whose first factor is in E, and an
  added term with a zero second factor fail on all 522 schemes.  The
  two added terms keep a decomposition modulo E, so only the tests of
  the factors fail them.  A first factor plus a vector of E passes on
  all 522: it is the same scheme modulo E.

- With 10 terms the search finds no scheme.

So the verified code gives both sides for <2,2,3>.  The raise of stage
R2 proves R(E) >= 11 (`runs/raise`), and `check_scheme` proves
R(E) <= 11 for each written scheme.  The two are separate runs, joined
by their records.

## Premise 1, the reduction (started 2026-12-15)

Greg: "Can you work on 'Not proved: premise 1 (the reduction)' from our
agenda?"  `PLAN_reduction.md` has the plan: the mathematics of Tomar's
paper in the kernel's words (stage R1), the bound of a class from the
theorem of its IP (R2), the capacity table from RR's table and the
raises (R3), the main theorem (R4), a verified admis (R5) and the
theorem in one run (R6).

### Stage R1: the mathematics (2026-12-15)

`src/quot.rs`, 49 items.  A subspace is a list of its nonzero elements.
- `decomp_mod(ts, s, a, b, c, r)`: (a, b, c) is a decomposition of the
  target modulo the subspace s: T(X) is the sum of the terms with
  dot(a_t, X) = 1 for every functional X that kills s (Tomar's
  decomposition of the quotient tensor T_S).  With s empty it is
  `is_decomp32` (`lemma_mod_of_decomp`, `lemma_decomp_of_mod`).
- `lb_ok(ts, s, l)`: every decomposition modulo s whose first factors
  avoid s (nonzero 9-bit vectors not in s), with nonzero second and third
  factors, has at least l terms (Tomar's R(S) >= l).
- `lemma_cap` (his Lemma 2.1): dropping the terms whose first factor is
  in a list u that holds s gives a decomposition modulo u
  (`lemma_drop_in`), so at most r - l first factors lie in u when
  `lb_ok(ts, u, l)`.
- `lemma_pad`: a decomposition modulo s with 1 <= r <= n terms and
  nonzero factors gives one with n terms (a term splits as
  a (x) b (x) c' + a (x) b (x) (c + c')).
- `lemma_quotient_mod`: a decomposition modulo e gives a decomposition
  of the quotient target by functionals that kill e, with the images of
  the first factors (the general form of `lemma_quotient`).
- `lemma_transport`: a symmetry witness `sym_wit` with k = 9 (P by its
  nine functionals, Q and R by the images of the unit vectors, the swap)
  sends a decomposition modulo s to one modulo P(s) with the first
  factors P(a); in three steps, each the modulo-s form of a lemma of
  ip_sym.rs: `lemma_mod_first` (P, by the quotient target and the
  adjoint identity dot(v, comb(prow, X)) = dot(P(v), X)),
  `lemma_mod_swap`, `lemma_mod_second` (Q and R, by the contraction over
  y of the functional slices and the exchange of the two sums).
- `lemma_avoid_map`: when P is one to one on the 9-bit vectors
  (`injective9`), the images of first factors that avoid s avoid P(s).
- `lemma_lb_transport`: a bound of a subspace k holds for every list u
  that a symmetry with a one-to-one P maps onto k (as sets).  This is
  how a bound proved for one subspace of a class reaches every subspace
  of the class.

Verus: 972 verified, 0 errors (923 before).  No run-time code yet.

### Stage R2: the raise of a class (2026-12-15)

`src/raise.rs`, 42 items; 1,014 verified, 0 errors.  Tomar's Section 3.1
in Verus: the bound of a subspace E from the theorem of its IP.

**The theorem** (`theorem_raise`).  For the target <3,3,3>, an IP for E
with R terms, the vectors of its labels and vectors e that span E:
`ip_proved` (the entry point's conclusion), `span_list` (elist holds
the nonzero combinations of e), `labels_cover` (every nonzero vector
outside E lies in the coset of a label), `slice_nonzero` (some slice
T(X) with X killing E is nonzero) and the bound R - cap of every row
for its space give `lb_ok(ts, elist, R + 1)`: every decomposition of
<3,3,3> modulo E with first factors outside E has more than R terms.
The space of a row (`row_space`) is E with the cosets of the labels of
the row; its bound is a premise here, which stage R3 proves from RR's
table and the other raises.

**The proof.**  A decomposition modulo E with r <= R terms has r >= 1
(the nonzero slice) and is padded to R terms (`lemma_pad`).  Each first
factor gets the label of its coset (`labof`); the counts of the labels
(`lcount`) form a solution of the IP: the sum over the labels of a row
is the number of terms whose first factor lies in the row's space
(`lemma_lsum_count`), at most the capacity by lemma cap.  The quotient
of the decomposition (`lemma_quotient_mod`) completes the instance of
that solution, once the terms are put in the order of the elements
(`lemma_inst_perm`: the term of element x is the copy off(x) of its
label, a bijection by the strict order of `selq`); `ip_proved` says
there is no such completion.

**At run time.**  `check_raise` tests the three structural premises:
`span_exec` lists the nonzero combinations of e (`is_comb`),
`cover_exec` finds a label and a combination for every nonzero 9-bit
vector outside E, `nonzero_exec` finds a functional that kills e with a
nonzero row of T(X) on the rows of <3,3,3> (`mm3_rows`, equal for every
target that is <3,3,3>: `lemma_mm3_unique`).  `raise_prove` runs
`ip_prove` and `check_raise`; it returns the elements of E only when,
on <3,3,3>, the bounds of the rows' spaces give the bound R + 1 of E.
The driver `examples/ipenum_v.rs --raise` calls it in place of
`ip_prove` and prints RAISED or NOT raised.

**Runs** (`runs/raise/run.sh`, `run.log`; 4 threads, 5 s in all):
- class 150 (dimension 5, R 16): RAISED to 17 under the bounds of its
  65 rows; Tomar's table gives 17;
- class 406 (dimension 4, R 18): RAISED to 19 under the bounds of its
  372 rows; his table gives 19;
- <2,2,3> as the quotient of <3,3,3> by five matrix units (the IP of
  `runs/mm223`, no rows), R 10: RAISED to 11 with no premise.  So every
  scheme of <2,2,3> with nonzero factors has at least 11 terms, with
  the trust base of the kernel alone; Hopcroft and Kerr's rank is 11;
- the same at R 11: NOT raised (the theorem of the IP fails, as some
  multisets of 11 first factors have a scheme).

**Negative controls** (`runs/raise/controls.py`, `controls.log`): six
planted changes, each rejected by Verus: the theorem without the
nonzero slice; the row space without the elements of E; `labels_cover`
without the coset equation; `span_exec` keeping the zero combination;
`nonzero_exec` accepting a zero slice; `raise_prove` without the
theorem of the IP.

**What a raise now rests on.**  For a raised class c with the IP of
Tomar's run (the 88 IPs of the route), `raise_prove` gives
`lb_ok(ts, E_c, lb(c))` under the bounds of the IP's rows.  The rows
are subspaces U > E_c with capacities R - lb(U) from his class table,
so the premises are bounds of classes of higher dimension: RR's bounds
or other raises.  Stage R3 closes this chain in decreasing order of
dimension, with a class and a group element for every row.

### Stage R3: the ladder (2026-12-15)

`src/ladder.rs` (35 items), the driver `examples/ladder_v.rs`, and the
witness finder `../classes/rowcls.rs` with the class table
`../classes/class_table.tsv` (`../classes/README.md`, section "The class
of every row").

**The premise RR.**  `Ladder` holds the nonzero elements of a
representative of each of Wang's 496 classes of subspaces (`reps`), the
bound of Rudich and Rousseau of each class (`rr`) and the bound proved
so far (`lb`).  `rr_ok` says that every representative has RR's bound.
The invariant `inv` says: under `rr_ok`, every representative has the
bound `lb`.  `Ladder::new` starts with `lb = rr`.  So every result of
the ladder has one premise, RR's table on these representatives.

**The bound of a row** (`row_bound`, `bound_tabs`).  A row is a subspace
U, as a set of 9-bit vectors (`mask_is`).  Its witness is a class c and a
symmetry of <3,3,3> (`SymW`: the nine functionals of the map P on the
first factors, the images of the unit vectors under the maps on the
other factors, the swap).  `sym_tables` checks the symmetry (`check_sym`
of ip_sym.rs) and makes the table of P with an inverse table, which
shows that P is one to one.  `maps_onto` checks that P maps U onto the
representative.  Then U has the bound of the class
(`lemma_row_bound`, by `lemma_lb_transport` of quot.rs).

**The rows of an IP** (`rows_bounded`).  The space of a row is E with the
cosets of its labels; `row_mask` computes its set, with a proof against
`row_space` of raise.rs.  Every row with a capacity below R gets the
bound R minus its capacity by `row_bound`.

**The raise of a class** (`raise`).  The checks of the inputs
(`check_raise`), the rows (`rows_bounded`), E against the representative
of the class, the theorem of the IP (`ip_prove`), then `theorem_raise`:
the class gets the bound R + 1.  The premises of `theorem_raise` on the
rows are now proved by the ladder, from RR's bounds and the raises
before.

**Monotonicity** (`mono`, `lemma_lb_sub`).  A bound of a subspace is a
bound of every subspace inside it: a decomposition modulo the small one
gives, by the terms outside the large one, a decomposition modulo the
large one with no more terms.  A class whose representative a symmetry
maps into the representative of a class c2 gets the bound of c2.  These
are Tomar's 23 classes raised by monotonicity.

**Runs** (`runs/ladder/run.sh`; records `rows.log`, `ladder_small.log`,
`times.txt`).
1. A dry run of the witnesses, with the bounds of Tomar's table as the
   premise in place of RR's.  `rows_bounded` passes on each of the 88
   IPs of the route: 595,806 rows, 7.9 s on one thread.  `list_bound`
   gives the bound 22 minus the capacity to 3,740,621 of the 3,781,613
   rows of the kept table, in 8.1 s on 12 threads.  The 40,992 other
   rows are those of the five closure classes, which stage R4 proves.
2. The ladder from RR's bounds.  A short one: classes 203, 206, 213, 218,
   232, 234 and 239 of dimension 5 are RAISED by their IPs, and then
   class 406 of dimension 4 is RAISED to 19; its 25 rows that need
   those raises have their bounds from the ladder.  Class 406 alone is
   NOT raised.  The record of this short ladder is `runs/ladder_406`
   (`run.sh`, `ladder_406.log`, `times.txt`; run again on 2026-12-17 for
   the paper: the raised lines equal those of `ladder_small.log`; 277 s
   on 8 threads, 485 CPU-seconds).
   The full ladder on the small classes (`steps_small.txt`, 88 steps,
   `ladder_small.log`).  The 66 small classes are RAISED by their IPs:
   first the 21 of dimension 5, then the 36 of dimension 4, then the 9
   of dimension 3.  Another 22 classes get their bound by monotonicity.
   No step failed, and each of the 88 classes has the bound of Tomar's
   table.  Class 245 goes from RR's 16 to 18 in one step; each other
   class goes up by one.  In all 66 runs, the nodes of the search, the
   leaves, the check value and the counts of the kernel equal the
   record of the entry point (`compare.py`, `compare.txt`, against
   `runs/ipenum_entry/theorem_small_point.log`).  The run took 56.5
   minutes on 12 threads, beside other jobs of the session, and 3.32
   CPU-hours.  The driver does not split the heavy jobs of classes 303
   and 321 again, so their largest jobs each ran on one thread.  The
   record is of the run of 2026-12-16 with the final build.  A run of
   2026-12-15 with an earlier build gave the same lines.

**Negative controls** (`runs/ladder/controls.py`, `controls.log`): nine
planted changes, each rejected by Verus: `bound_tabs` without the test
of the bound against the class's bound; `sym_tables` without the test
that P is one to one, and without the check of the symmetry;
`maps_onto` that tests the images only; `raise` without the theorem of
the IP, and without the comparison of E with the representative;
`rows_bounded` that skips rows; `mono` with the two classes exchanged;
`row_mask` without the cosets of the labels.

**Limits.**  The 21 large classes, the point and class 479 (which gets
its bound from the large class 420) need the long runs of their IPs
(153 CPU-hours for the large classes and 5 for the point); they wait
for the run of stage R6.  The driver calls
the steps of the ladder one by one, and nothing checks that it keeps
their preconditions; stage R6 puts the steps in one verified call, as
`ip_prove` did for an IP.

### Stage R4: the reduction (2026-12-15)

`src/reduce.rs` (19 items, proofs) and `src/reduce_run.rs` (13 items,
checks at run time).  Verus: 1,081 verified, 0 errors.

**Capacities.**  `dec_distinct`: a decomposition of <3,3,3> into r terms
with nonzero factors and pairwise distinct first factors.
`cap_ok(ts, s, r, k)`: every such decomposition has at most k first
factors in the list s.
- `lemma_cap_of_lb`: the bound l of s gives the capacity r - l.
- `lemma_distinct` (Tomar's Corollary 3.2): when every point has the
  bound 21 (`points_ok`), the first factors of a decomposition into 22
  terms with nonzero factors are distinct.
- `lemma_cap_transport`: a symmetry with a one-to-one P carries a
  capacity from a list to every list that P maps onto it.
- `theorem_closure` (his Section 6.1): when every set of more than k
  entries of s has more than kk[j] entries in some sub-list j of
  capacity kk[j], s has the capacity k.  The proof counts the first
  factors against the sets of entries, in both directions, by a
  pigeonhole lemma (`lemma_inj_count`).

**The theorem** (`theorem_reduction`).  From `points_ok`, the capacities
of the rows of the kept table at 22 terms (`kept_ok`), a table of
symmetries with one-to-one maps (`gtab_ok`) and two premises on the
search for the admissible sets, <3,3,3> has no decomposition with 22
terms or fewer (`rank_ge_23` of top.rs).  The two premises:
- `admis_complete`: every admissible sequence (22 distinct nonzero
  matrices with at most cap of them in each row of the table) has a
  symmetry in the table whose image is a listed sequence, up to the
  order of its entries;
- `listed_refuted`: no listed sequence has a completion (premise 2 of
  top.rs for parts 0 and 1).

**The type condition, and a third premise.**  Tomar's Definition 6.1 of
an admissible set has a type condition in case II, and the route's
search of case II has it too (`admis --typecut`).  It drops the sets
with 14 or more matrices of rank one whose type his Corollary 4.6
excludes: the ranks sum to less than 28, or the type is (19,0,3),
(18,2,2), (17,4,1), (17,3,2) or (18,1,3).  The run cut 295,465 subtrees
that way (`../admis/README.md`).  Cases I and I' ran without the
condition.  The route does not repeat the computation behind that
corollary (his Proposition 4.5); his Lean proof has it.

So the theorem has a flag tc.  With tc, `admissible` has the type
condition (`type_excluded`, `rank3`, `cnt_rank`), and the theorem needs
the premise `types_ok`: no decomposition into 22 terms with nonzero
factors and distinct first factors has an excluded type.  Without tc,
the theorem is for a search with no type condition, which the route has
not run.  The first version of this stage lacked the condition.  The
top README and the comment of top.rs name it since 2026-12-16; the
paper of 2026-12-15 names only the line cap.

The proof: a decomposition with 22 terms or fewer has no zero factor
(`lemma_drop_zero_terms`), has a term (<3,3,3> is not zero), and is
padded to 22 terms (`lemma_pad`).  Its first factors are distinct and
admissible.  The symmetry sends it to a decomposition whose first
factors are a listed sequence in another order (`lemma_transport`,
`lemma_completion_same`).  So a listed sequence has a completion.

**At run time** (`reduce_run.rs`).  `SymTab::new` (ladder.rs) checks
each symmetry of a table and keeps the table of its P.
`closure_class` proves the capacity of the representative of a closure
class: each subspace inside it gets its capacity from the bound of its
class, and the closure test runs over every set of its entries.
`list_cap` gives a row its capacity from the bound of its class, or
from the capacity of its class's representative.  `points_check` and
`kept_check` do the 511 points and the rows of the kept table.
`reduction_check` returns true only when the rank bound follows from
the premise RR, the premise on the types and the two premises on the
search.

**Run** (`runs/reduce/run.sh`, `reduce_dry.log`, `times.txt`), with the
bounds of Tomar's table as the premise on the bounds:
- the 56,448 elements of the group pass the check of a symmetry of
  <3,3,3> with a one-to-one map on the first factors (0.6 s);
- the five closure classes have their capacities at 22 terms: 3 for
  class 363, 4 for 375, 2 for 400, 3 for 409, each from 50 subspaces
  inside, and 1 for class 452 from its 7 lines;
- the 511 points and the 3,781,613 rows of the kept table are checked
  on one thread, in 1.4 s to read the table and 3.6 s to check it;
- `reduction_check` returns true with the type condition: CHECKED.
  The statement holds under the premise on the bounds, the premise on
  the types, the completeness of the search with the type condition in
  case II, and no listed set with a completion.

**Negative controls** (`runs/reduce/controls.py`, `controls.log`):
twelve planted changes, each rejected by Verus: `theorem_reduction`
without the bound of the points, without the premise that no listed
sequence has a completion, and without the premise on the types;
`theorem_closure` without distinct
entries; `lemma_cap_transport` without a one-to-one P;
`lemma_inj_count` without a one-to-one map; `closure_class` that passes
every test, and with a sub-list capacity one too small; `list_cap` that
accepts a row with neither reason; `points_check` with the bound 20;
`kept_check` that skips the rows; `reduction_check` without the points.

**What premise 1 is now.**  With the ladder run on every raised class,
premise 1 of top.rs reduces to three statements that this crate does
not prove:
- RR's table (their Lean proof), `Ladder::rr_ok`;
- the types, `types_ok` (Tomar's Corollary 4.6, his Lean proof), as long
  as the search of case II has the type condition;
- `admis_complete`: the search for the admissible sets misses none, up
  to the group.
`listed_refuted` is premise 2 for parts 0 and 1.  A verified search
(stage R5) proves both `admis_complete` and `listed_refuted`.

### Stage R5: the search at rank 22 as IPs of the zero subspace (started 2026-12-16)

Greg: "Yes, commit and push, then start stage R5".  This stage replaces
the premise `admis_complete` and proves `listed_refuted`: no admissible
set has a completion.  The route's program admis is not verified.  Here
the verified IP search of step 3 does its work.

**The search is an IP.**  Take the zero subspace as E.  The labels are
the 511 nonzero matrices, and the target is <3,3,3> itself.  The rows
are the 3,781,613 rows of the kept table, a row of capacity 1 for each
label, and three rows for the ranks: at most r1, r2 and r3 matrices of
rank one, two and three.  The three numbers are a *box*.  The group is
the 56,448 symmetries of stage R4.  A solution of this IP is a set of
22 distinct matrices that respects the kept table and lies in the box.

Three changes to the verified code make the IP search fit.

**1. Two builds** (`src/ip_bits.rs`).  A set of the IP search had 256
elements.  Now it has `IW` words of 64 bits: 4 as before, and 8 with
the cargo feature `wide`.  Verus verifies each build:

    sh build.sh                            # 256 elements
    sh build.sh --cfg 'feature="wide"'     # 512 elements

A planted claim `IW == 8` passes with the feature and fails without it.
The build for 256 elements gives the lines of `runs/raise` again.  It
is as fast as before: class 460 through the entry point takes 30.5 s
on 10 threads with the build of commit a6e37ab and with the new build,
in three pairs of runs, with the same counts (`runs/main/ab_width.sh`,
`ab_width.txt`).

**2. Semantic rows** (`src/ip_sem.rs`).  The orbit theorem of
`ip_orbit.rs` needs, for each group element, a witness row for every
row of the file.  With 3.78 million rows and 56,448 group elements that
is too much.  So the rows are of two kinds.
- The *selected* rows have witnesses, as before.  Here they are the 514
  rows of the labels and of the ranks.
- The other rows are *semantic* (`sem_ok`): a set that keeps the
  selected rows, and whose instance has a completion, keeps every row.
`theorem_ip_sel` is the descent of `theorem_ip` with that premise.  The
image of a solution under a group element keeps the selected rows by
the witnesses.  It has a completion by the symmetry of the target.  So
it keeps the other rows by `sem_ok`, and the descent goes on.
`GroupCheckSel` checks a group element with witnesses for the selected
rows only.  The searches now come without the group argument too
(`ip_canon_run`, `ip_canon_threads`, `ip_canon_queue`: every feasible
canonical sequence is refuted); the theorem functions of step 3 call
them and then `theorem_ip`.

**3. The theorem of a box, and the main theorem**
(`src/main_search.rs`).
- `box_ok(ts, rows, caps, r1, r2, r3)`: with the capacities of the kept
  table (`kept_ok` of stage R4), no decomposition into 22 terms with
  nonzero factors and distinct first factors has its numbers of ranks
  in the box.
- `lemma_box` proves it from the search.  The rows of the kept table are
  semantic (`lemma_sem0`): a completion of 22 distinct matrices is a
  decomposition with distinct first factors, and `kept_ok` gives its
  capacities.  A decomposition in the box gives a solution of the IP
  with the same matrices (`lemma_fwd0`).
- `ip0_make` builds the IP in verified code from the kept table, and
  `box_prove` runs all of it: the build, the leaf, a check that the
  target is <3,3,3> and that the value of each element is the matrix of
  its label, the group, the search.  It returns true only when `box_ok`
  holds.
- `theorem_main`: <3,3,3> has no decomposition with 22 terms or fewer,
  from the bound 21 of the points, `kept_ok`, the theorems of boxes
  that hold every open type (`boxes_cover`), and, when the boxes leave
  out the types of Tomar's Corollary 4.6, the premise `types_ok`.
  `cover_check` tests the boxes at run time.

**The cases of the route are boxes.**  Case I is the box (12, 22, 22).
Cases I and I' together are (13, 22, 22).  In case II the type
condition leaves 28 types: 9, 8, 7, 3 and 1 types with 14, 15, 16, 17
and 18 matrices of rank one, and none with more.  A box whose three
numbers add up to 22 holds one type only, so the 28 types are 28 boxes
that share no set.  With (13, 22, 22) they hold every open type.

**The driver** `examples/main_v.rs` (not verified; build it with
`--features wide`).  It makes the symmetries and the order of the
labels (rank three, two, one, as admis), reads the kept table, and
finds for each group element of the model its symmetry.

**Runs** (2026-12-16; `runs/main/run.sh`, records `box_*.log` and
`times.txt`).  The box (12, 22, 22) of case I is PROVED.
- All 56,447 group elements of the model passed the check.
- The search has 6,975,195 nodes and 20,880 leaves.  These are the nodes
  and the sets of admis in case I.  The check value is that of ipenum,
  built for 512 elements, on the same IP.
- The verified kernel refuted all 20,880 leaves, with 248,948 nodes.
- With the jobs at depth 4 (626 jobs): 58.8 s on 8 threads, 294
  CPU-seconds (admis: 102 to 147), 8.4 GB.  The search above the jobs
  runs on one thread.  With the jobs at depths 5 and 6 (1,730 and 2,491
  jobs) the counts are the same, and the runs take 77 s and 106 s.

The box (13, 22, 22), cases I and I' together, is PROVED too.
- The search has 224,361,702 nodes and 960,065 leaves, in 2,219 jobs at
  depth 5.  admis lists 20,880 sets in case I and 939,185 in case I':
  960,065 in all.
- The verified kernel refuted all 960,065 leaves, with 4,186,567 nodes.
- 516 s on 12 threads, 3,041 CPU-seconds (admis: about 1,200 for the
  two cases), 11.3 GB.

`runs/main/summary.py` prints the records as a table, with the gates
against the counts of admis (`summary.txt`).

The first type of case II, the box (18, 0, 4), is PROVED: 18 matrices
of rank one and 4 of rank three.
- The search has 1,265,731,329 nodes and 27,879,311 leaves, in 4,831
  jobs at depth 7.  admis, with the route's options and 18 matrices of
  rank one, lists 27,879,311 sets.
- The verified kernel refuted all the leaves, with 271,990,597 nodes.
- 995 s on 12 threads, 8,783 CPU-seconds, 9.4 GB.  admis takes 4,897
  CPU-seconds there, and walks 728,578,236 nodes: it has a bound from
  two rows (`--dual2`) that the verified search does not have.

So the verified search costs 1.8 times admis on this type.  If the other
27 types of case II behave like it, they cost about 520 CPU-hours
(admis: 289 for all 28).

`main_v cover`: the box (13,22,22) and the 28 boxes of the types of
case II HOLD every open type.  So do the three boxes (16,22,22),
(17,2,5), (18,0,4).  The check fails when one of the 28 is left out,
with (17,2,4) in place of (17,2,5), and without the type condition.

**The run of the other 27 types** (`runs/main/start.sh`; started
2026-12-16 at 16:47 on the M4 Pro).  `start.sh` starts two copies of
`queue_case2.sh`, each with 7 threads, at the low priority nice 10.
Each copy takes the next type that has no record and that the other
copy has not taken.  The copies use a private copy of the driver, so a
new build does not change the binary in use.  The file `DRIVER` names
the driver of the boxes that start from now on.  These scripts control
the run.
- `status.sh` prints the boxes that are proved, the boxes that run with
  their times, and the boxes that wait.
- `pause.sh` stops the drivers where they are, with the signal STOP.
  They keep their memory, and the cores are free in a second.
  `continue.sh` ends the pause.  A pause loses no work.  It does not
  outlive a restart of the machine.
- `stop.sh` ends the run, and `start.sh` starts it again.  A box with a
  record that says PROVED keeps it.  A box that ran job by job starts
  again from its checkpoint (below).  A box that ran as one call starts
  from its beginning.
- A copy takes over the lock of a copy that no longer runs.  So
  `start.sh` is also the restart after a failure of the machine.
- `watch.sh` waits until a box ends without PROVED or no copy runs.

`ctl_test.sh` tests the scripts on short boxes (`ctl_test.txt`): 20
checks passed.  A pause stops the CPU time of the two drivers, and
after `continue.sh` the counts of case I are those of the committed
record.  After `stop.sh` each stopped box has its checkpoint, and a new
start proves the boxes from them, case I with the same counts.  The
first version of the test (14 checks, in the afternoon) found an error
in the lock: `ps` pads the start time of a process, the comparison
failed, and a copy took the lock of a copy that ran.  The lock now
compares the time without the padding, and it also looks for a driver
of the box.

The list has the types with the most matrices of rank one first.  The
sizes of the types differ much: (17, 0, 5) has no set, (17, 1, 4) has
38,615,206 sets and took 2.6 CPU-hours, and (17, 2, 3) and (16, 6, 0)
took more than 20 CPU-hours each.  These first boxes ran as one call
each: a stop would have lost their work.

**A box job by job, with a checkpoint** (`src/box_run.rs`; 2026-12-16,
in the evening, on Greg's word).  `box_prove` proves a box in one call.
The same proof now also comes in pieces that a driver calls, so that
the run of a box can stop and start again.
- `box_setup` (main_search.rs) is the first part of `box_prove`: the
  IP, the model, the leaf, and the checks of the target, of the values
  and of the group.  Its result: when a search refutes every feasible
  canonical sequence of the model (`all_refuted`), `box_ok` holds.
  `box_prove` is now `box_setup` and the search.
- `BoxShared::new` is `box_setup` and the list of the jobs
  (`make_jobs`: every feasible canonical sequence extends a job).
  Each job has a flag.  A flag is an atomic of vstd with an invariant:
  a flag that is set says that its job is refuted.
- `BoxWorker::run` runs one job on the worker's own search and leaf,
  as a thread of `ip_canon_queue` does.  It sets the flag of the job
  when no feasible canonical sequence that extends the job has an
  instance with a completion.  Workers on many threads share the box.
- `BoxShared::finish` reads the flags.  When every job has its flag,
  `box_ok` holds, as after `box_prove`.

The driver (`main_v box ... --ck FILE`) has one worker on each thread,
and a thread takes the next job from a counter.  About every 60 s a
thread writes the jobs that it refuted to FILE, the checkpoint.  A
later process of the same box reads FILE and calls `mark` for these
jobs; its workers leave them out.  `finish` returns the number of
marked jobs.  What it proves is `claim() ==> statement()`: the box
holds if the marked jobs are refuted.  So a record has one of two
results.
- `PROVED`: no job was marked.  The theorem is that of `box_prove`,
  and nothing rests on a file.  The driver removes the checkpoint.
- `PROVED WITH A CHECKPOINT: k of n jobs ...`: k jobs come from the
  file.  An earlier process of the box proved each of them: `run`
  returned true before the driver wrote the job.  That claim stands
  for the later process when both built the same model and the same
  jobs.  They do when the program and its inputs are the same.  The
  driver compares the box, the options, and a check value of the model
  and the jobs (`model_check`); with another value the file is put
  aside.  Verus does not state this, so it is a premise of such a
  record, as the join of the boxes by their records is.  The
  checkpoint stays as a part of the record, in a short form.

The fields of `BoxShared` and `BoxWorker` are private.  The driver is
not verified, but it cannot make or change such a structure, so it
cannot break their invariants.  It can call `mark` with no record
behind it: a line that lists every job gives `PROVED WITH A CHECKPOINT`
for all jobs, and never `PROVED` (`ck_test.txt`, part F).

Verus: 1,154 verified, 0 errors in each build (1,128 before).
`runs/main/ck_test.sh` tests the driver on case I (`ck_test.txt`): 10
checks passed.
- With no stop the counts are those of the record of case I, and the
  checkpoint is removed.
- A process stopped by a signal leaves its checkpoint.  The next
  process ends with `PROVED WITH A CHECKPOINT` and the same counts.
  The checkpoint that stays has 367 bytes.
- The same holds for a box stopped two times, with a torn line at the
  end of its file.
- The checkpoint of another box, and a file with a job in two lines,
  are put aside; the box then starts from its beginning.

An end-to-end check on a type of case II (`ck_box_test.sh`,
`ck_18_0_4.txt`): the type (18, 0, 4) ran job by job on 8 threads.  It
was stopped by the signal TERM when 1,637 of its 4,831 jobs were in the
checkpoint, and then started again.  The record says `PROVED WITH A
CHECKPOINT`, with the nodes, the leaves, the check value and the kernel
nodes of the record of the box in one call.

These three tests ran with the driver build `main_v_run_182ebc6d1520`.
The committed driver adds only a print of the longest job of a process
(build `main_v_run_f0793a17bf4b`); it proved the box (11, 22, 22) with
the counts of the build before it.

**Negative controls** (`runs/main/controls.py`, `controls.log`): 32
planted changes, each rejected by Verus.
- In `ip_sem.rs`: `theorem_ip_sel` without the semantic premise; the
  check of a group element without the selected rows, and without the
  symmetry of the target; `check_rows_sel` without the comparison of
  the capacities; `lpre` without the selected rows.
- In the proofs of `main_search.rs`: `lemma_sem0` without `kept_ok`;
  `box_ok` without `kept_ok` as its premise; `theorem_main` without the
  cover, without the premise on the types, and without the bound of the
  points.
- In its code: `box_prove` without the test of the values, without the
  comparison of the target, and without the test that every group
  element passed; `ip0_make` with two rank rows exchanged, with the
  capacity 2 for the row of a label, and with the label v for the
  matrix v; `cover_check` that goes on when a type is in no box;
  `rank3_exec` that calls rank two rank one.
- In `box_run.rs`, and in the setup that it shares with `box_prove`
  (14 controls): the invariant of a flag with no meaning; the lemma
  for a job with no hard leaf without that premise, and `run` without
  the lemma; `run` that goes on when the hard leaves are not refuted,
  that runs on a dead worker, and that sets the flag of another job;
  `finish` that goes on when a job has no flag, that gives the box
  without the premise on the marked jobs, and that does not count
  them; the invariant of the box without the cover by the jobs; `new`
  with the statement of job 0 behind every flag, and with every job
  marked; `box_setup` that gives the box without the search;
  `box_prove` that returns true when the search failed.

**What the boxes give.**  `theorem_main` needs the bound of the points,
the capacities of the kept table, the cover, and a proved box for each
box of the list.  The points and the kept table come from the ladder
(stage R4, under the premise RR).  So when the 28 boxes of case II are
proved too, the rank bound rests on two statements from outside: the
table of Rudich and Rousseau, and Tomar's Corollary 4.6 on the types.
The premise `admis_complete` is then not needed, and premise 2 holds
for parts 0 and 1: the verified kernel refutes every leaf inside the
verified search.

**The run of case II is done** (`runs/main`).  All 28 boxes of case II
are PROVED, each in one process, so no box rests on a checkpoint
(`summary.txt`).
- The leaves of the 28 boxes add up to 2,896,155,411, the number of
  sets of admis in case II.  The verified kernel refuted every leaf,
  with 13,603,617,661 nodes.  Seven boxes have no leaf.
- The box (18, 0, 4) ran first, alone.  The run of the other 27 boxes
  took 45.7 hours on the M4 Pro, from 2026-12-16 16:47 to 2026-12-18
  14:28.  It ran two boxes at a time, with 7 threads each.
- The 28 boxes took 573.8 CPU-hours.  admis took 289 for case II.
- The code changed during the run (`times.txt`).  The first eight
  boxes, with 91% of the leaves, ran with the code of stage R5 and
  took 520 of the 574 CPU-hours.  Four boxes ran with the code of step
  2, and the last 16 with the code of step 3 (below).  The code of
  step 3 is about twice as fast as the code of stage R5.

So what the paragraph above says now holds: the premise
`admis_complete` is not needed, and premise 2 holds for parts 0 and 1.

**Not done yet:** one verified call that joins the boxes with the
ladder (stage R6).  Each box is a run of its own, so the boxes are
joined by their records, as the 88 IPs are.  Stage R6 (the last section)
builds that call; its long run started on 2026-12-18.


## The speed of the verified search (2026-12-17 and 2026-12-18)

Greg asked whether the verified search can run almost as fast as
admis.  On the type (18, 0, 4), the verified search of stage R5 took
about 1.8 times the CPU time of admis.

**Why it was slower.**  The proofs are not the cause.  Verus erases
the ghost code, and per node both programs ran at about the same speed
(134,000 to 154,000 nodes per CPU-second for the verified search,
about 150,000 for admis).  The verified search visited 1.74 times as
many nodes: 1,265,731,329 for the type (18, 0, 4), against 728,578,236
for admis.  Two things that admis has were missing:
- the two-row bound of admis (`--dual2`).  On the type (18, 0, 4) it
  rejected 304 million children in admis's run.  The verified search
  came from ipenum's search, which was built for the class IPs and
  has no such bound;
- rows of one word.  After the first matrix of rank one, admis keeps
  each row as one 64-bit word in a short list.  The verified search
  read each row as 8 words from the table of the model (3.8 million
  rows, 242 MB).

A profile of the long run of stage R5 showed 90 to 93% of the time in
`child_rows`, the look-ahead over the rows that can still bind, 6% in
`fill_forb`, and 1 to 3% in the kernel at the leaves.

**Step 1: a measurement without proofs.**  A copy of the crate got
the two changes as plain Rust (`runs/speed/prototype.patch`).  On
every 500th job of the type (16, 6, 0) (248 jobs), all versions found
the same 739,824 sets with the same check value:

| Version | Nodes | CPU seconds of the jobs |
|---|---|---|
| the verified code of stage R5 | 118,494,050 | 912 |
| with the two-row bound and fewer words | 68,858,931 | 739 |
| also with short copies of the rows | 68,858,931 | 613 |

**Step 2: the verified code.**
- *The window* (`ip_search.rs`, `wlo_of`, `wlo_exec`): the last two
  words of the sets of elements.  When the element u that the child
  takes lies in the window, every element of cu does too, because cu
  holds only elements after u.  Then the number of elements of cu in
  a row is the popcount of the two words
  (`lemma_window_and` in `ip_bits.rs`).
- *The short rows* (`IpSearch::actw`, `actw_on`, `actw_ok`): for each
  row of the list of depth d, a copy of its two words of the window.
  A depth has them when its list has at most `WS` = 65,536 rows.
  `actw_ok` is part of `node_ok`, and of `lvl_ok` in `ip_job.rs`.
  `child_rows` reads them when u lies in the window, and writes those
  of depth d + 1.  The table takes 24 MB a search.
- *The two-row bound* (`lemma_dead2`): a solution below the child
  takes r - d - 1 more elements, all from cu.  It takes at most res1
  elements of cu in row 1, where res1 is the room of row 1, so it
  leaves out at least g1 = |cu in row 1| - res1 of them.  In the same
  way it leaves out at least g2 elements of cu outside row 1, where g2
  is the largest |cu in row j, outside row 1| - res_j over the rows j
  of the child.  These elements are not the same, so the child is
  dead when r - d - 1 > |cu| - g1 - g2.  Row 1 is the row with the
  largest g1.  As in admis, `child_rows` looks for g2 only when
  2 g1 > |cu| - (r - d - 1), and only when u lies in the window and
  depth d has its short rows.
- New lemmas: `lemma_ccount_and_word`, `lemma_ccount_gap` and
  `lemma_window_and` in `ip_bits.rs`, and `lemma_scount_split` and
  `lemma_scount_mono` in `ip_seq.rs`.

Verus: 1,179 verified, 0 errors in each build (1,164 at commit
74c427b; 15 new items).

**Tests.**
- Case I (12, 22, 22), on 2 threads: PROVED, with the 20,880 leaves,
  the check value `a9f3f102d933ed9d` and the 248,948 kernel nodes of
  its record.  The search has 4,551,745 nodes, against 6,975,195.
- The same sample of (16, 6, 0), with the three versions at the same
  time.  The sample is the jobs whose prefix has a key in 1 of 500,
  because the two-row bound also cuts while the jobs are made: the
  type has 120,450 jobs, against 123,937, and the cut jobs hold no
  set.  All three found 542,971 sets with the check value
  `643393d966c305d6`:

| Version | Nodes | CPU seconds of the jobs |
|---|---|---|
| the verified code of stage R5 | 103,189,779 | 743 |
| the new verified code | 59,516,314 | 518 (30% less) |
| the version without proofs | 59,516,324 | 486 |

- ipenum_v, the driver of the class IPs, uses the same search.  On
  the 66 small classes, class 460 and the point, one IP at a time on
  6 threads (`runs/ipenum_threads/theorem_queue.sh 6`), all 68 IPs are
  PROVED, with the leaves, the check values and the counts of the
  completion search of ipenum.  The search has 755,482,018 nodes,
  against 1,505,840,739 for ipenum.  The point has 692,306,319 nodes,
  against 1,430,515,064, and took 20% less CPU time.  The classes took
  about the same time as before, because the completion search, which
  did not change, takes most of it.  `theorem_queue.sh` now accepts
  fewer nodes than ipenum when the sets, the check value and the
  counts of the completion search are equal
  (`runs/speed/ipenum_queue.txt`).
- The whole type (18, 0, 4), with admis at the same time, 2 threads
  each: PROVED, with the 27,879,311 sets, the check value
  `7440a120a8903454` and the 271,990,597 kernel nodes of its record.
  The search has 4,251 jobs (4,831 before) and 744,414,051 nodes
  (1,265,731,329 before; admis 728,578,236).  It took 7,236 CPU
  seconds, against 6,153 for admis: 1.18 times (1.17 times in cycles).
  The version without proofs took 1.13 times admis in its own pair.

**Negative controls** (`runs/speed/controls_speed.py`,
`controls_speed.log`): 12 planted changes, each rejected by Verus.
They are: the two-row bound with >= in place of >; row 2 counted
without its room; cu2 that keeps the elements of row 1; the bit of u
from the wrong word; the short row of the child with its two words
exchanged; a child that always has its short rows; the window one
word too early; the short rows used without the test that the depth
has them; `wlo_exec` one word too high; `lemma_window_and` without its
premise; `lemma_dead2` with any g2; and g1 with the room of the row
before u.  The 32 controls of stage R5 (`runs/main/controls.py`) are
rejected with the new code too.

**A new driver in the long run.**  A box keeps the driver that
started it.  The new code makes other jobs for some boxes, so a
checkpoint of the old driver does not fit the new one: the driver
then leaves the file out (`box_R1_R2_R3.ck.other`) and the box starts
from zero.  `run.sh` now writes the name of the driver of a box to
`box_R1_R2_R3.driver` while its checkpoint is there, and a box that
starts again from its checkpoint uses that driver.  A new `DRIVER`
applies only to the boxes that start from then on.  Part E of
`ctl_test.sh` tests this: a box started with the driver of the long run
and stopped goes on with that driver after `DRIVER` names the new one,
and a new box runs with the new one (27 of 27 checks passed).

**Scripts of earlier stages.**  Some scripts of earlier stages
compare the nodes of the search with ipenum's records: for example
`runs/ipenum_stage8/theorem_large.sh` and `nodes_check.sh`,
`runs/ipenum_threads/theorem_threads.sh`, the `compare.sh` scripts of
stages 1 to 6, `runs/ipenum_entry/run_all.sh` and
`runs/any_copy/test.sh`.  They hold for the code of their commits.
With the new code, the sets, the check values and the counts of the
completion search must still be equal, but the search has fewer
nodes, so these scripts report a difference in the nodes.

**Not done.**  `fill_forb` still reads whole rows.  admis also merges
equal rows after the first matrix of rank one, and it does less work
for each child.  The records of the tests are in
`runs/speed/results.txt`.

## The speed of the verified search, step 3: a row loop without branches on the data (2026-12-18)

Greg asked whether more speed can be found.  The answer is yes, and
the cause was in the processor, not in the search.  On the type
(18, 0, 4), the verified search now takes 0.90 times the CPU time
of admis (1.18 times after step 2).

**Where the time went.**  A profile of the driver of step 2 (one
thread, the sample of (16, 6, 0)) showed 84% of the time in
`child_rows`, 7% in `fill_forb` and about 8% in the kernel at the
leaves.  Each call of `child_rows` loops over about 925 rows, and
each node of the search makes one call.  The counters of the
processor gave about 32 cycles a row, for a short loop body.  The
loop decided for each row whether the child keeps it, and this
decision changes from row to row, so the processor mispredicted the
branch often.

**What did not help** (prototypes without proofs,
`runs/speed/prototype3.patch`; the same sample, several versions at
the same time):
- merging rows with the same elements in the pool (admis merges
  them at the rank-one phase): the rows are almost all different.
  A merge where the window starts removed 17% of the rows and saved
  9%; merging again later made the search 13% to 31% slower;
- the greedy bound of several rows (admis without `--dual2`): 1.3%
  fewer nodes, 10% more time;
- `fill_forb` and the pool of a child on the two words of the
  window: 1% to 2%.

**The change** (`child_rows` in `ip_search.rs`).  Every row now gets
its count and is written to the list of the child.  The end of that
list moves by one when the row is kept, and by zero when it is not.
So the loop has no branch on the data; it leaves only for a dead
child, which is rare.  Three details make the compiled loop free of
branches: the tests are joined with `&` and not `&&`; the test of a
dead child compares `need2 + inc` with `cnt + res2` in 64-bit
integers, so that it has no subtraction for any row; and the row
that saves most is kept with selects.  The proof keeps the case
split that the code no longer makes: a row that the child does not
keep is safe, because it is full, or its room covers what is still
needed, or the elements of the pool in it fit its room.  The pass of
the two-row bound has no branch on the data either.  The disassembly
of the driver shows the loop without such branches.

Verus: 1,179 verified, 0 errors in each build (no new items).

**Tests.**
- The sample of (16, 6, 0) (239 jobs, one thread each, at the same
  time): 521 CPU seconds of the jobs for the code of step 2, 316 for
  the new code (39% less); the longest job 78 s and 44 s.  Both have
  the 59,516,314 nodes, the 542,971 sets, the check value
  `643393d966c305d6` and the 1,618,573 kernel nodes of the record.
  The version without proofs took 286 s in its own set (47% less):
  the verified loop keeps more values on the stack.
- Case I (12, 22, 22), 2 threads: PROVED, with the 4,551,745 nodes,
  the 20,880 leaves, the check value and the kernel nodes of its
  record.
- The checkpoints with the new driver (`runs/main/ck_test.sh`, case I
  on 6 threads, with the counts of its record): 10 of 10 checks
  passed (`runs/speed/ck_test_v3.txt`).
- The whole type (18, 0, 4), with admis at the same time, 2 threads
  each: PROVED, with the 4,251 jobs, the 744,414,051 nodes, the
  27,879,311 sets, the check value `7440a120a8903454` and the
  271,990,597 kernel nodes of step 2.  It took 5,595 CPU seconds,
  against 6,182 for admis: 0.90 times (0.90 times in cycles).  In
  the pair of step 2, the code of step 2 took 1.18 times admis.
- ipenum_v from the new code on the 68 class IPs
  (`runs/ipenum_threads/theorem_queue.sh 6`, 6 threads, beside the
  long run): all 68 IPs are PROVED.  Each IP has the leaves, the check
  value and the counts of the completion search of ipenum, and the
  nodes of step 2.  The user time was 23,989 s, against 29,344 s for
  the code of step 2.  The point took 9,820 s, against 15,134 s (35%
  less).  The other 67 IPs took about the same time, because the
  completion search takes most of their time, and it did not change.
  The machine had other load, so these times are rough
  (`runs/speed/ipenum_queue_step3.txt`).

**Negative controls** (`runs/speed/controls_speed.py`): Verus rejects
all 16 planted changes.  Three of the 12 of step 2 now aim at the new
lines, and four are new: the end of the list moves on every row; the
entry of the child keeps the room before u; the test of a dead child
with >= in place of >; and the row that saves most recorded at its
place in the list of the parent.

## Stage R6: the rank bound in one verified call (2026-12-18)

On Greg's word (2026-12-18, 19:42, 20:22 and 20:58): the plan of stage
R6 (`PLAN_reduction.md`, "Stage R6: the plan"), the verified call, its
tests, and the start of its long run.

**The function** (`src/main_theorem.rs`, `rank_prove`).  It has no
precondition, as `ip_prove` has none.  Its inputs are what the driver
reads or finds:
- the class table: the representatives and the bounds of Rudich and
  Rousseau;
- the steps of the ladder, each a raise with its IP and its options, or
  a step of monotonicity with its symmetry;
- the symmetries of the group;
- the witnesses of the closure classes, the points and the kept rows;
- the kept table;
- the boxes with their options.

The call has six phases:
1. The ladder starts from the bounds `start` (`Ladder::new`).
2. The steps of the ladder, in decreasing order of dimension
   (`runs/r6/steps_full.txt`, 111 steps): `Ladder::raise` for the 88
   classes with an IP, and `Ladder::mono` for 23 classes.  The 88 are
   the 66 small classes, the 21 large classes, and class 492 with the IP
   of the point.
3. The group (`SymTab::new`), the five closure classes, the 511 points
   and the 3,781,613 rows of the kept table.
4. The 29 boxes, (13, 22, 22) and the 28 types of case II, on the kept
   table of phase 3 (`box_prove`).
5. The cover of the open types by the 29 boxes (`cover_check`).
6. The proof: `theorem_main`.

**The contract.**  When `rank_prove` returns true, and
- every class has the bound of Rudich and Rousseau (`rr_premise`, on
  the class table that the driver read),
- the claims of a restart hold (below),
- no decomposition into 22 terms has a type that Tomar's Corollary 4.6
  excludes (`types_hold`),

then <3,3,3> has no decomposition with 22 terms or fewer
(`rank_ge_23`).  The second result is true only for a run without
claims: it started from RR's bounds, and it ran every box.

**A restart.**  The driver (`examples/rank_v.rs`) writes a record after
each step of the ladder, with the bounds of that time, and after each
box.
- A process that finds the record starts the ladder from the bounds of
  its last step, with the steps after it.  It does not run the boxes of
  the record.
- Its theorem then rests also on the record: the claim that RR gives
  those bounds, and the theorems of the claimed boxes.  The contract
  names both.
- The first line of the record holds a check value of the inputs.  A
  record of other inputs is refused.
- A line that a stop cut off ends the record, and the driver leaves it
  out.

**Verus:** 1,182 verified, 0 errors, in each build (1,179 before).
**Negative controls** (`runs/r6/controls_r6.py`, `controls_r6.log`):
Verus rejects all 12 planted changes.  The changes: the result of the
cover check, of the kept table or of the points not used; a box that is
neither run nor claimed; the boxes on other capacities than the checked
ones; the contract without the claim on the start, without the claims
of the boxes, or without the premise on the types; no claim reported
without the comparison of the start; a claimed box that does not count
as a claim; the cover of other boxes; the main theorem without the type
condition.

**One build.**  One call needs one build, so the class IPs now also run
with the sets of 512 elements.  On class 464 that costs 0.3% more CPU
time than the sets of 256 elements (`runs/r6/measure_c464.txt`).

**Tests** (`runs/r6/tests.txt`, `restart_test.txt`):
- A short run with 5 steps and 4 small boxes, from the bounds of
  Tomar's table: each step and box gives the counts of its record, and
  the cover check fails, as it must.
- The same run again, from its record: the steps and the boxes come
  from the record.
- The 29 boxes claimed from the records of stage R5: the call returns
  PROVED WITH A CHECKPOINT.
- A stop by SIGKILL during a box, with a torn line in the record
  (`runs/r6/restart_test.sh`): the restart leaves the torn line out,
  and proves the box again with the counts of its record.
- A record of other inputs: refused.

**The long run** (`runs/r6/start.sh`, `pause.sh`, `continue.sh`,
`stop.sh`, `status.sh`).  One process on 14 threads at nice 10, from
2026-12-18 20:53 to 2026-12-20 11:06.  It ran the 111 steps of the
ladder, then the 29 boxes.  The estimate was about 420 to 460
CPU-hours, and the run took 444 (the section "The result of the long
run" below).  The witness files come from `../classes/run_rowcls.sh`
(commit 4f3e7c7), in `../inputs/rowcls_r6/wit` (not in the
repository).  They are the same bytes as the files of stage R3.

### The long jobs (2026-12-19)

The driver gives the verified search a hint: the jobs that took over
300 s in the route's runs.  The search splits these jobs again at depth
split + 4, so that no long job runs alone on one thread.  The hint only
shares the work among the threads.  `refine` is verified for any marks,
and the counts do not depend on them.

The driver of the long run of 2026-12-18 took these jobs by their index
in the route's job logs.  Since step 2 of the speed work, the verified
search cuts branches before the split depth that ipenum keeps.  So its
job list is shorter (class 485: 19,960 jobs against 21,382), and an
index names another job there.  In the long run, the long jobs of eight
classes ran unsplit, each on one thread.  Each of these classes took
about the time of its longest job: class 485 took 14,243 s, against
4,952 s on 2026-12-15.  On 2026-12-19 the estimate of the cost was
about 7 hours.  The records of the run give about 4.3 hours (the next
section).

The driver now takes these jobs by their elements:

- `runs/r6/make_heavy.sh` builds ipenum with one added option, which
  writes its job list.  For each class whose job log has a job over
  300 s, it runs ipenum with the options of the route's run.  It checks
  that the list has as many jobs as the job log.  It writes the
  elements of each long job to `runs/r6/heavy_jobs.txt`: 229 jobs of
  eight classes (303, 321, 455, 465, 472, 485, 487 and 490), in 15 s.
  The elements of job 639 of class 487 equal those of the earlier dump
  in `../classes/runs/full/j639`.
- The driver makes the job list of the verified search with the
  functions of the verified call (`IpLeaf::splitter`, `run_split`).  It
  marks the jobs with these elements, and it prints how many it found
  and how many jobs there are after their split.  Option `--heavy FILE`
  names another file, and `--heavy none` marks no job.

The tests (`runs/r6/heavy_test.txt`):

- The prepare step of all 111 steps and 29 boxes finds all 229 jobs.
  For example, class 485 has 106,522 jobs after their split; the long
  run had 34,684.
- A raise of classes 303 and 472 with the new driver, beside the long
  run, from the bounds of Tomar's table: the counts equal those of the
  long run.  The test had about half of the machine.  Class 303 took
  812 s on about 6.4 cores, and class 472 took 784 s on about 6.0
  cores.  The long run, alone on the machine, took 1,148 s and 855 s.
  On the whole machine that is about 6 minutes each (an estimate); on
  2026-12-15 each took 424 s.

The long run keeps its driver.  `start.sh` copies the driver that cargo
builds, so a restart of the long run would use the new driver.

### The result of the long run (2026-12-20)

On Greg's word (2026-12-20, 12:13): the records of the long run
(`runs/r6/run_1218_205354.out`, `record.txt`, `run_1218_205354.time`,
`control.log`) and their comparison with the earlier records
(`runs/r6/compare_records.py`, `compare_records.txt`).

**The result.**  The call returned PROVED, with no claims: the record
was empty at the start, and the ladder started from the bounds of
Rudich and Rousseau.  The last line of the driver:

    rank_v: PROVED: with the premise RR (every class has the bound of
    Rudich and Rousseau) and the premise on the types (no decomposition
    into 22 terms has a type that Tomar's Corollary 4.6 excludes),
    <3,3,3> has no decomposition with 22 terms or fewer

**The time** (`run_1218_205354.time`), from 2026-12-18 20:53:54 to
2026-12-20 11:06:02:
- 137,528 s on the machine (38.2 hours), on about 11.6 cores;
- 1,599,299 s of CPU time (444.2 CPU-hours: 1,597,156 s user, 2,143 s
  system);
- a peak memory of 17.5 GB.

| Part of the run | Time |
|---|---|
| The driver reads and prepares the inputs | 128 s |
| The ladder: 88 raises and 23 steps of monotonicity | 59,200 s (16.4 hours) |
| The checks of phase 3 | 4.5 s |
| The 29 boxes | 78,196 s (21.7 hours) |

**The counts** (`compare_records.txt`):
- Each of the 88 raises has the leaves, the check value and the counts
  of the verified kernel of its record.  For 68 IPs the record is
  `runs/speed/ipenum_queue_step3.txt` (the 66 small classes, class 460
  and the point, with the code of step 3), and their nodes are equal
  too.  For the other 20 large classes the record is
  `runs/ipenum_entry/theorem_large.log`.  The ladder has 6,204,899,021
  leaves.
- Each of the 29 boxes has the counts of `runs/main/summary.txt` (stage
  R5): 2,897,115,476 leaves, each refuted by the verified kernel.
- The checks of phase 3 and the cover passed.

**The long jobs.**  The eight classes of the section before took
49,457 s, against 33,942 s through the entry point (2026-12-14 and
2026-12-15).  So the marks by index cost the run about 4.3 hours, not
7.  Most of it is class 485 (9,291 s).  Classes 487 and 490 lost 3,103 s
together.
