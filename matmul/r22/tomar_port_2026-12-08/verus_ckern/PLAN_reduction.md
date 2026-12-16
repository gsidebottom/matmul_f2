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
7. **Distinctness** (his Corollary 3.3): when every point (one nonzero
   matrix a, the subspace {0, a}) has the bound 21, the first factors
   of a decomposition with 22 terms are distinct: two equal first
   factors a drop out, leaving 20 terms modulo {0, a}.  The bound comes
   from the raise of the point class (rank one) and from RR's table
   (ranks two and three).
8. **Admissible sets** (his Definition 6.1 without the type and line
   conditions, which the route does not use): a set F of 22 distinct
   nonzero matrices with |F n S| <= cap(S) for every row (S, cap) of
   the kept table.  By lemma cap and the bounds of the rows, the first
   factors of a decomposition with 22 terms form an admissible set.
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
| admis | every admissible set has a group element whose image is in admis's list | open; a verified copy of admis's search (stage R5) replaces it |
| refuted | no listed set has a completion (premise 2 for parts 0 and 1) | the kernel on the 470,178,295 sets (on the agenda) |

The raises and the rows are the two halves of Tomar's capacity table
(`HC.CapLeaf2.hCap`, `RT.K3eD`).  His row table does the same: each
row carries a class and a group element, and his Lean checks that the
element maps the row into the class's subspace (lean/RT/Defs.lean).

## Stages

| Stage | Content | State |
|---|---|---|
| R1 | The mathematics in Verus (quot.rs): `kills_all`, `decomp_mod`, `lb_ok`; lemma cap (3); padding (4); the nonzero target; transport (5) in three steps as `lemma_sym_completion` (P by `qtarget`, the swap, Q and R by `inv2_ok`), each for decompositions modulo S; `decomp_mod` with S empty against `is_decomp32`; the quotient target against `decomp_mod` (6, the easy half). No new programs. | done 2026-12-15 21:28 (src/quot.rs, 49 items; 972 verified, 0 errors) |
| R2 | The raise theorem (6): the structure of an IP file checked at run time (every nonzero coset of E has a label; every row is a list of first-factor vectors closed under E, holding the vectors of its labels), `theorem_raise`: `ip_proved` and the bounds of the rows give `lb_ok(ts, E, R + 1)`. Test: class 406, the mm223 runs (R(<2,2,3>) = 11), the 66 small classes. | done 2026-12-15 21:50 (src/raise.rs, 42 items; 1,014 verified, 0 errors; `raise_prove` = the entry point plus the checks; runs/raise: classes 150 and 406 RAISED to Tomar's 17 and 19 under the bounds of their rows, <2,2,3> at R 10 RAISED to 11 with no premise, R 11 not; 6 negative controls rejected) |
| R3 | The ladder: RR's table as data (496 representatives and bounds, from their Lean table) with the premise RR; a program (not verified) that finds, for every row of the 88 IPs and of the kept table, its class and a group element onto the representative; the verified check of each witness; the order of the raises by dimension; the hyperplane rows from the kernel's rank; the five closure classes. Gate: the class of every row against Tomar's row table. | |
| R4 | The main theorem (7, 8, 9): `admissible` from the kept rows; distinctness; the group table; `theorem_rank_ge_23` restated from the premises RR, admis and refuted, with everything else proved. | |
| R5 | A verified admis: the search for the canonical admissible sets with the kernel at the leaves, as the verified ipenum (stages 1 to 8 of PLAN_ipenum.md). Replaces the premise admis, and the run gives premise 2 for parts 0 and 1. | |
| R6 | The theorem in one run: the ladder on the 88 IPs, the kept table, the verified admis; about 450 CPU-hours. | |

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
- Verus so far: 923 items, 20,777 lines.  Stage R1 adds about 600 to
  900 lines of specification and proof.

## What stays a premise when all stages are done

- RR's table, from their Lean proof, stated on their data.
- The drivers read the files; the proofs start from the data as read.
- Verus, Z3, the Rust compiler and the machine.
