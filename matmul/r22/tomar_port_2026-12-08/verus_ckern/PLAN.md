# Verifying all of ckern: the plan (started 2026-12-11)

Greg, 2026-12-11: "Yes, commit and push, and verify all of ckern".  The
object is `../admis/ckern_lib.rs` (994 lines), the completion search that
admis, the point and the classes use.

## The theorem

For a target T (the slices tt over x < nx, nx <= 9) and first factors
a_0 .. a_{r-1} (r <= 32), after `load`:

1. `load` returns false: no completion exists (the hyperplane count).
2. `root_alive` returns false: no completion exists (his root test).
3. `dfs(0)` returns with `found == false` and `aborted == false`: no
   completion exists.
4. `found == true`: `sol` is a decomposition of T.  Done 2026-12-12 in stage 10: the scheme is `sol_b` and
   `sol_c` with the first factors `a`; it gives T(X) for every functional X, and it is a decomposition of T
   when every slice whose unit vector is not below xl is zero (always for xl = 512).

A completion is b_l, c_l, nonzero 9-bit vectors, with
sum_l a_l (x) b_l (x) c_l = T.

## Stages

| Stage | Content | State |
|---|---|---|
| 1 | linear algebra: Info::compute (column and row echelon families, kernels), pre_y, masks_of; the inclusions col(M) in col_c, row(M) in row_c | done 2026-12-11 23:47 (info.rs) |
| 2 | terms up to 32: sums over terms as recursive xors (no term masks), decompositions and the contraction for r <= 32, residuals over a set of assigned terms (u32), the compression of the terms that reach X into a short list, rank subadditivity through it | done 2026-12-11 23:49 (kterm.rs) |
| 3 | the rules: tight rows (done for u16), tight columns, independence of the b_t and c_t when tight, c.x = 1 and b.y = 1, slack-1 on both sides | done 2026-12-11 23:57 (rank2.rs, rules.rs, filters.rs) |
| 4 | the search over a set of assigned terms: residuals, classify, count and list (both orders), dfs with the choice of term and fast_dead | done 2026-12-12 00:21 (kern.rs, cands.rs, ksearch.rs): without the symmetry and the order of equal first factors, dfs is proved complete |
| 5 | the caches per level: rank_of, ensure_info, apply, unapply | done 2026-12-12 01:12 (kern.rs cache_ok, enter, leave; cands.rs rank_of, ensure_info, classify by slots; ksearch.rs branch) |
| 6 | symmetry: the action of GL3 on (b, c), the check `sym`, orbit_min at depth 0; the order of terms with equal first factors | done 2026-12-12 (order.rs, sym.rs, symtab.rs, ksearch.rs): equal to ckern in verdicts and nodes on both gate families with the symmetry on (runs/stage6_vs_ckern) |
| 7 | the tables and the target: hyp0, gl3, orbit_min, tx and txt, info0, col0 and row0, xs_of and xs_mask; load; root_alive | done 2026-12-12 (target.rs, kload.rs) without gl3 and orbit_min (stage 6): `solve` proves the theorem without the symmetry and the group order; equal to ckern (symmetry off) in verdicts on 23,000 instances and in nodes on the 16,086 with distinct first factors (runs/stage7_vs_ckern) |
| 8 | the verified kernel against ckern: node counts on samples, and time | done 2026-12-12 01:15: equal nodes and verdicts on both gate families; 4 to 12% slower than ckern (runs/stage8_vs_ckern) |
| 9 | closing the gap (Greg: "Yes, commit and push, then close the gap"): no vector made per call or per instance; the loops over a term's functionals read the list through a reference of their own | done 2026-12-12 (changes 7, 12, 15 to 17): 603 items; equal nodes and verdicts on the three gate families; 1.1% slower on the full tensor, 0.8% on class 460 (20k), 0.7% on all of class 460 (runs/gap_vs_ckern) |
| 10 | the found side (Greg: "Yes, prove the found side and write the top theorem"): the leaf copies its pairs into `sol_b` and `sol_c` (ckern's `sol`); `solve` proves the verdict 3 | done 2026-12-12 20:42: 612 items, 0 errors at the first run; 7 negative controls rejected; the 20 tests of ckern's scheme print and the 1,253 leaves of class 436 through vs_ckern: equal verdicts and nodes, 102 schemes that pass the check of the 729 entries and equal ckern's (runs/found_side) |
| 11 | the theorem of the route (`top.rs`): <3,3,3>, decompositions and rank_ge_23 in Verus, proved from two named premises (the reduction; each part's instances refuted); `lemma_drop_zero_terms`, `check_mm3` with `lemma_target_mm3`, `refute_all`, `refute_all_mm3` | done 2026-12-12 20:50: 628 items, 0 errors at the first runs; 10 negative controls rejected; run-time controls in runs/found_side/top_check.out |

## Decisions

- Vectors of 9 bits stay u16 (comb, rank9, pre_x as in the pilots).
- No u32 term masks (decided 2026-12-12): sums over terms are recursive
  xors.  The rank arguments use only the unassigned terms that reach X,
  and only when they are few (rank <= 9: the count test can fail only for
  u <= 8, tight needs u <= 9, slack-1 u <= 10), so those terms are
  compressed into a list of at most 15 and the u16 lemmas apply.
- Code changes from ckern are allowed when Verus needs them (a flag for a
  break, a copied row); each is listed in the README, and stage 8 times
  the result against ckern.
- Soundness needs only the inclusions col(M) in col_c and row(M) in
  row_c (no duality): a filter may keep too much, never too little.
- The slack-1 rule takes its functional phi from the computed left kernel
  (b not in col_c gives a kernel vector k with k.b = 1).
- Independence of the b_t when tight follows from rank subadditivity
  (a dependency gives u - 1 terms), so row rank = column rank is not
  needed for soundness.

## Code changes from ckern so far

Each change keeps ckern's results; stage 8 checks the node counts.

1. `pre_x` and `pre_y` accept any vector; the result is specified only for
   a vector in the span (ckern calls them for every b of the mask).
2. `count` clamps its cap at 2^40.  The count is below 2^18, so the result
   is the same.
3. `count` tests "tight functionals and one c" as "no c but 0" (the set
   c0 without 0 is empty).  0 is in every row mask, so the test is the
   same.
4. `apply` sets the assigned bit of the branching term and `unapply`
   clears it; ckern sets it before the candidate loop and clears it after.
5. `list` returns a new vector; ckern reuses one vector per depth.
6. The node counter adds with `wrapping_add` (ckern's `+=` in a release
   build).
7. `classify` fills two lists given by reference; ckern fills two lists
   of the solver.  (Before stage 5, `classify` also computed each rank and
   Info again; stage 5 added ckern's caches per level.  Until the gap was
   closed, it returned two new vectors per call.)
8. Loops with `continue` are written with nested `if`s.
9. hyp0 and xs_of take the dot product bit by bit (ckern counts the ones
   of v & k).
10. Target::new forms the rows of the slices first and T(X) as their
    sums, and computes the rank of each T(X) once more by rows (rank9).
11. The kernel owns its target (ckern keeps a reference).
12. load is split into functions (they fill the kernel's vectors in
    place, as ckern); root_alive takes its two lists from solve, lists the
    functionals of a term by index, and stops with flags.  (Until the gap
    was closed, it copied each functional's Info and masks into new
    vectors, and load made new vectors.)
13. The symmetry check compares the image of each slice row by row; new
    checks turn the symmetry off unless every S keeps nonzero vectors
    nonzero (both sides) and every nonzero b has an S that takes it into
    orbit_min.  They never fail for GL3; the node counts are ckern's.
14. dfs is split: dead_scan (fast_dead) and choose_term are functions of
    their own; the order test is out_of_order.
15. `count` and `list` are wrappers: they lend the kernel's lists `tl` and
    `sl` (made once in `Kern::new`) to `count_with` and `list_with`, the
    former bodies, with `mem::swap`.  The hot loops then read the lists
    from locals.
16. `solve` lends the same two lists to the root test with `mem::swap`.
17. The loops of apply, unapply, enter and leave over the functionals of a
    term are functions of their own (`sub_term`, `add_back`,
    `enter_levels`, `leave_levels`).  Each takes the list and the fields it
    changes as references of their own, as `flip` does, so the compiler
    keeps the list's address in registers (ckern reads its target through
    a shared reference).
