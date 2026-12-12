# ckern with Verus: a pilot (2026-12-11)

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
