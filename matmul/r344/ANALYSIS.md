# <3,4,4> over F2 at length 32: can a count with the labels of the terms exclude it?

An analysis of 2027-01-01. Nothing in this document is a proof of a new bound. The document proves lemmas on
paper, reports computations with their scripts and outputs, and ends with a route and a verdict.

A second pass on the same day added four things.
- Section 8.4 has an exact certificate for the linear program of section 8 (S32), with its checker and its gates.
- `ROWS.md` has a proof for each kind of row of that program (S33 to S45), with a gate. It continues the
  numbering of this document: the statements S33 to S45 and the displays from (20) on are there.
- The session that prepares the paper on <3,3,4> checked the document. Its results are marked "the check of the
  paper session". Its scripts and their output are in `check/`.
- The session that builds the verified search of <3,3,4> ran the three raises of S27 in the verified program
  (section 7.2).

Each numbered statement S1 to S32 has one of four kinds:

- **proved**: the proof is in this document.
- **computed**: a script of this folder gives it, and the output is in `out/`.
- **cited**: it comes from a source of the reference list.
- **conjecture**: it is not established.

The parts that the brief of this analysis asked for:

| Part | Content | Where |
|---|---|---|
| (a) | the setting: codes, weights, the substitution lemma, Sylvester's inequality | section 2 |
| (b) | the restriction bounds with their sources | sections 3 and 4 |
| (c) | each step of Sun's proof: the analog, its input, its margin | sections 5 and 6 |
| (d) | the first step that fails, and the repair | sections 5.7, 7 and 8 |
| (e) | the comparison with Wu and Peng's proof of 32 | sections 8.3 and 9 |
| (f) | the verdict, and <4,4,4> | section 10 |

## 1. The answer

**The question.** Sun [1] proves rank(<3,3,4>) >= 28 over F2 by a count that uses the labels of the terms. Can a
count of that kind exclude a decomposition of <3,4,4> over F2 with 32 terms? The input is the class bounds of
<3,3,4> that we have. A bound 33 is new: Wu and Peng [2] claim 32, and the corollary of Sun is 32.

**The answer.**

1. Sun's proof does not carry over step by step. Its two counts around the lightest word give no contradiction
   here: the first count has a margin of 0 or less (S25, S26).
2. A different use of the labels looks feasible. It has three parts.
   - Lemmas from the labels: S11 to S21. They are proved here.
   - The caps of the class table on the labels, as an integer program. It excludes the lightest word. It also
     raises three class bounds of <3,3,4>: the rank-one point from 24 to 25, and the classes 689 and 690 from 22
     to 23 (S27). A SAT proof that `drat-trim` checks certifies each result. The verified program of our <3,3,4>
     search gives the three raises again (section 7.2).
   - The relaxation of Wu and Peng with rows from the labels; two of the rows are needed. With the caps of the
     first two parts it has no feasible point at length 32 (S28). An exact certificate proves this for the
     program as the scripts build it (S32). The certificate has a multiplier, as a fraction, for 511 rows of the
     program. A separate checker combines the rows to the contradiction 0 <= beta < 0. The solver proposed the
     multipliers and is not part of the check.
3. So rank(<3,4,4>) >= 33 over F2 is a conjecture with a concrete route to a proof (S31). No long search is part
   of the route.

**What is missing for a proof.** The certificate proves that the program has no feasible point (S32). `ROWS.md`
proves that each row of the program holds for every decomposition with 32 terms (S45), given the lemmas S11 to
S21. So every step of the route has a written argument now, and every computed step has a gate. One thing is
missing: a reading of the chain by a person, or a formal version. No person has read the lemmas, the rules of
`words.py` or the proofs of the rows. The paper session read them and found no error (section 10). Until a person
has read them, the bound 33 stays the conjecture S31.

The three raises are done in the verified program, with no premise on paper (section 7.2). Section 10 has the
steps.

**The margin is thin.** The least violation of the linear program is 0.012 in the units of its scaled rows. This
is with the bounds of the verified route and the three raises. With two unverified results of our <3,3,4> route
it is 0.16 to 0.49. For comparison: the control at length 31, which Wu and Peng prove infeasible, has 0.25. The
exact certificate removes the solver from what the result trusts. The thin margin still matters: the program has
little room for an error in a cap or in a row.

**Earlier claims of 33.** The paper session searched on 2027-01-01 and found none (section 10).

**If rank(<3,3,4>) is 29**, substitution alone gives 33, and nothing of this document is needed. The document
assumes that decompositions of <3,3,4> with 28 terms can exist.

## 2. The setting

### 2.1 The object

F is the field with two elements. M(a,b) is the space of the a x b matrices over F. The pairing of two matrices
of one shape is <A, X> = the sum of A_ij X_ij.

The tensor of <3,4,4> is the trilinear form

    (1)   tr(X Y Z),   X in M(3,4),  Y in M(4,4),  Z in M(4,3).

The three spaces are the **slots**. Slot X and slot Z are the rectangular slots, slot Y is the square slot. A
**decomposition of length n** is a set Omega of n terms. Term i has three matrices A_i in M(3,4), B_i in M(4,4),
C_i in M(4,3), its **labels**, with

    (2)   tr(X Y Z) = sum over i in Omega of <A_i, X> <B_i, Y> <C_i, Z>   for all X, Y, Z.

The map (A_i, B_i, C_i) -> (C_i^T, B_i^T, A_i^T) maps decompositions to decompositions. It exchanges the two
rectangular slots. We call it the transposition. Each statement below about slot X holds for slot Z too.

A **test** is a matrix of one slot. Its **support** is the set of the terms whose label in that slot pairs to 1
with it. Its **weight** is the size of the support. For a set S of terms, X[S] is the space of the tests of
slot X with support inside S. Y[S] and Z[S] are the same for the two other slots. A test with empty support is
zero, because the right side of (2) vanishes for it. A term is **silent** on a space of tests if its label pairs
to 0 with every test of the space.

Sun works with <3,3,4>. His square slot has the 3 x 3 matrices, and his two rectangular slots give two binary
codes of length 27. Here each slot gives a binary code of length n. The codes of the slots X, Y and Z have the
dimensions 12, 16 and 12. X[S] is the code of slot X shortened to S.

### 2.2 Contractions, weights, and Sylvester's inequality

Fix a test and read (2) as a bilinear form in the two other slots. This form is the **contraction** at the test.

**S1 (proved).** A test of rank r has a contraction of the following rank and kernels.

| Test | Rank of the contraction | Kernel in one slot | Kernel in the other slot |
|---|---|---|---|
| X in slot X | 4r | the Y with X Y = 0, dimension 4 (4 - r) | the Z with Z X = 0, dimension 4 (3 - r) |
| Y in slot Y | 3r | the X with X Y = 0, dimension 3 (4 - r) | the Z with Y Z = 0, dimension 3 (4 - r) |
| Z in slot Z | 4r | the X with Z X = 0, dimension 4 (3 - r) | the Y with Y Z = 0, dimension 4 (4 - r) |

*Proof.* Take X with ones at the places (1,1) to (r,r) and zeros elsewhere. Then tr(X Y Z) is the sum of
Y_jk Z_kj over j <= r and k <= 4. These are 4r products of different coordinates. The other rows are the same
computation. End of proof.

**S2 (proved).** Let a test have the support I, the weight w and a contraction of rank rho. Let D1 and D2 be the
dimensions of the two other slots, and let K1 and K2 be the spaces of their tests with support outside I. Then

    (3)   w >= rho,
    (4)   rho >= (D1 - dim K1) + (D2 - dim K2) - w,

and K1 and K2 lie in the two kernels of S1.

*Proof.* By (2) the contraction is the sum over the w terms of I of the products of two linear forms. So its
rank is at most w. Write it as a product of two matrices with w rows. Their ranks are D1 - dim K1 and
D2 - dim K2. Sylvester's inequality gives (4). A test of K1 is zero on every form of one factor, so it is in the
kernel. End of proof.

For a rank-one test Y0 = p q^T of the square slot, (4) is

    (5)   21 <= w + dim U + dim V,   U = X[outside I] inside {X : X p = 0},   V = Z[outside I] inside {Z : q^T Z = 0}.

For a rank-one test X0 = u v^T of slot X it is

    (6)   24 <= w + dim U' + dim V',   U' inside {Y : v^T Y = 0},   V' inside {Z : Z u = 0}.

Sun's inequality (pure) is 18 <= s + dim U + dim V. The least weights by rank are 4r in a rectangular slot and 3r
in the square slot. Sun has 3r in his two rectangular slots.

### 2.3 The substitution lemma

**S3 (proved; Sun's Lemma 2 in a general form).** Let U be a subspace of one slot. Let S be a set of terms that
are silent on U. Let T be a subspace of a second slot. Suppose that (1) is zero whenever its argument of the slot
of U is in U and its argument of the second slot is in T. Let e be the dimension of the tests of T with support
inside S. Then the form (1) with
its first argument restricted to U has a decomposition of length at most

    (7)   n - |S| - dim T + e.

The terms of this decomposition are terms of Omega outside S. Each keeps its label of the slot of U, restricted
to U, and its label of the third slot. Its labels of the second slot vanish on T.

*Proof.* Say U is in slot X and T is in slot Y. On U the terms of S vanish. For Y in T the sum over the terms i
outside S of <B_i, Y> (A_i restricted to U) (C_i) is zero. The vectors (<B_i, Y>) over i outside S, for Y in T,
form a space R of dimension dim T - e. Choose a set P of dim T - e terms on which R projects bijectively. For
each j in P there is r in R with r_j = 1 and r = 0 on the rest of P. It writes the product of term j as a sum of
the products of the terms outside S and P. Put these into (2). Term i gets the second label B_i + sum of
r_i B_j over j in P, which vanishes on T. End of proof.

We call P the **pivots**. The number e is the **pivot allowance**: e of the dim T relations are lost.

### 2.4 The restrictions of one slot, and where the class bounds apply

**S4 (proved).** The table lists restrictions. "Removed" is dim T. The slack is n - dim T - the bound of the
restricted format.

| Name | U | T | Removed | Restricted form | Bound | Slack at n | At 32 |
|---|---|---|---|---|---|---|---|
| R1 | the X with X p = 0 | the Y = p w^T | 4 | <3,3,4>, U is its 3x3 slot | 28 | n - 32 | 0 |
| R2 | the Z with q^T Z = 0 | the Y = w q^T | 4 | <3,3,4>, U is its 3x3 slot | 28 | n - 32 | 0 |
| R3 | the Y with v^T Y = 0 | the X = u v^T | 3 | <3,3,4>, U is its 3x4 slot | 28 | n - 31 | 1 |
| R4 | the Y with Y v = 0 | the Z = v u^T | 3 | <3,3,4>, U is its 4x3 slot | 28 | n - 31 | 1 |
| R5 | the X with u^T X = 0 | the Z = w u^T | 4 | <2,4,4> | 25 | n - 29 | 3 |
| R6 | the Z with Z u = 0 | the X = u w^T | 4 | <2,4,4> | 25 | n - 29 | 3 |
| R7 | the X with X p = X p' = 0 | the Y with columns in span(p, p') | 8 | <3,2,4> | 20 | n - 28 | 4 |
| R8 | the X with X p = 0 and u^T X = 0 | the Y = p w^T, then the Z = w u^T | 4 + 4 | <2,3,4> | 20 | n - 28 | 4 |

*Proof.* R1: for X p = 0 the product X (p w^T) is zero. With p the last unit vector, X has a zero last column, so
X Y uses the first three rows of Y only. The form is tr(X' Y' Z) with X' in M(3,3), Y' in M(3,4): the tensor of
<3,3,4>. The other rows are the same computation. R8 uses S3 twice. End of proof.

Sun's restrictions have the slacks 1 (his Q_v, to <3,3,3>), 3 (his R_u, to <2,3,4>) and 6 (a width plane, to
<3,3,2>) at his length 27. Here R1 and R2 have the slack 0 at length 32. This is the main difference. Each
restriction R1 or R2 of a decomposition of length 32 has 28 terms, the least length that our bound for <3,3,4>
allows.

**Projections.** For p in F^4, p not 0, the projection of A in M(3,4) along p is the class of A modulo the matrices
u p^T. It is a 3x3 matrix: the restriction of A to the vectors x with p^T x = 0. Two labels have the same
projection along p exactly if their sum is some u p^T. The projection of C in M(4,3) along q is the class of C
modulo the matrices q u^T. The rank of a projection:

    (8)   A of rank 2: rank 1 for the 3 vectors p of the row space of A, rank 2 for the 12 others.
          A of rank 3: rank 2 for the 7 vectors p with p^T k = 0, where k spans the kernel of A; rank 3 for the 8 others.

**The class table.** T334 is the tensor of <3,3,4>. For a subspace W of M(3,3), T334 mod W is T334 with its
3x3 slot restricted to the annihilator of W. lb(W) is a lower bound of its rank. It depends on the class of W
under the group G0 of the maps X -> P X Q^T only [3]. Transposed classes have equal bounds in every set of
bounds of section 4 (`out/gate_lib.out`).

The statement of Tomar's Lean proof has another form (the check of the paper session): every decomposition of
T334 has lb(W) terms or more whose first factor is outside W. That form gives the bound for the rank of T334 mod
W. *Proof.* Take a decomposition of T334 mod W with r terms, and lift its first factors to M(3,3). The difference
of T334 and the sum of the r terms has its first slot in W. Write it as a sum of terms with a first factor in W.
This gives a decomposition of T334 in which r terms at most have a first factor outside W. So r >= lb(W). End of
proof. This step is on paper. It is an input of every use of the class table in this document.

**S5 (proved; the cap inequality).** Let W be a subspace of M(3,3) and p a nonzero vector of F^4. Let J be a set
of terms whose first labels have their projections along p in W. Let e be the dimension of the tests p w^T with
support inside J. Then

    (9)   |J| <= n - 4 - lb(W) + e,   and 3 e <= |J|.

The same holds for the third labels and a vector q, with the tests w q^T.

*Proof.* Let U be the space of the X with X p = 0 that every matrix of W annihilates. The terms of J are silent
on U. S3 with R1 gives a decomposition of T334 mod W of length n - |J| - 4 + e. For 3e <= |J|: the tests p w^T
with support in J form a space E of dimension e. The form (1) restricted to Y in E is the product of a 3-vector
and an e x 3 matrix. It has a flattening of rank 3e, and only the terms of J contribute. End of proof.

The class bounds apply to restrictions of slot X and of slot Z with a common kernel vector. They do not apply to
restrictions of slot Y. R3 and R4 make the restricted slot Y a rectangular slot of <3,3,4>, and we have no table
for that slot.

## 3. The restriction bounds

| Format | Rank over F2 | Lower bound | Upper bound | Exact |
|---|---|---|---|---|
| <3,3,4> | 28 or 29 | 28: S6 | 29: Smirnov [9] | no |
| <2,4,4> | 25 or 26 | 25: Yang [6], every field | 26: Hopcroft and Kerr [4] | no |
| <2,3,4>, <3,2,4>, <3,4,2> | 20 | 20: D'Ambrosio [5] over F2; Yang [6] and Tsyganov and others [13], every field | 20: Hopcroft and Kerr [4] | yes |
| <3,3,3> | 23 | 23: Tomar [8] | 23: Laderman [11] | yes |
| <2,3,3> | 15 | 15: Hopcroft and Kerr [4] | 15: [4] | yes |
| <2,2,4> | 14 | 14: Hopcroft and Kerr [4] | 14: [4] | yes |

**S6 (cited).** rank(<3,3,4>) >= 28 over F2. Two sources: the Verus-verified search of this repository, given
Tomar's table of class bounds [10], and Sun's manuscript with a Lean proof [1]. Sun's claim is of 2026-12-03 and is
the earlier one.

**S7 (cited).** rank(<2,3,4>) = 20 over F2. Hopcroft and Kerr [4] give the algorithm with
ceil((3 p n + max(n, p)) / 2) products for a p x 2 by 2 x n product. Its abstract states that it is minimal for
p = 1, 2 and for p = n = 3 only. So their paper does not prove 20. Wang [7] proves 19. D'Ambrosio [5] proves 20
over F2. Yang [6] proves ceil((24 m + 2) / 5) for <3,2,m> over every field, which is 20 for m = 4. Tsyganov,
Parkina, Samsonov and Rakhuba [13] prove that the rank of <3,2,m> is more than 24 m / 5 over every field, which
is 20 for m = 4. Their abstract says that the proof is formally verified in Lean 4. The three formats of the
table row are one tensor up to the order of the slots.

**S8 (cited).** 25 <= rank(<2,4,4>) <= 26. The lower bound is (n + 2) m + n - 3 for <n,2,m> with m >= n >= 4 [6].
The upper bound is the formula of [4]. The exact rank over F2 is not known to us. The brief of this analysis named
26; the sources do not support that.

[5], [6], [7] and [13] are preprints. We took their statements from the abstract pages and, for [6], from the text
of its introduction. We did not check their proofs, and we did not build the Lean files of [13]. The paper
session found [13] and reports that Sun's repository [1] also proves the value 20 in Lean for its own use.

## 4. The class bounds that the analysis uses

**S9 (cited).** Tomar's archive [3] has 710 classes of subspaces of M(3,3) with bounds. We use four sets of bounds.

| Name | Content |
|---|---|
| `wp` | The bounds as Wu and Peng read the two files of the archive [2]. The classes 689 and 690 have 22. |
| `ours` | `wp`, and: the 58 bounds of our verified route [10]; 23 for the classes 689 and 690 as printed; 20 for the classes 594 and 602 by S7. |
| `ours, 689 and 690 at 22` | `ours` without the printed 23. |
| `survey` | `ours`, and the 40 bounds of our survey of the low planes [10]. Programs that are not formally verified gave them. |

The 58 bounds of our route are these:
- the whole tensor (class 709) at 28;
- the point of rank two (class 707) at 27;
- 18 planes at 25;
- 35 classes of dimension 4 and 3 classes of dimension 5.

The class 689 is the span of E11 and E12, the class 690 is
the span of E11 and E21. Wang's table has 23 for 689 and Tomar's search has 23 for 690; Tomar's Lean proof covers
neither, so Wu and Peng use 22. S27 shows that 23 follows from the `wp` bounds. The classes 594 and 602 are the
matrices in one row and in one column: T334 modulo them is <2,3,4>.

**S10 (cited; from the route of this repository that is not formally verified [10]).** T334 modulo the matrix of
rank three (class 708) has rank exactly 26. No decomposition of <3,3,4> with 28 terms has one first factor of rank
three twice; this is the lift test of class 708. The planes 618, 663, 666 and 670 have rank 24. Ten low planes have
known ranks. The class 619 has rank 25: the verified run proves the lower bound, a walk in the flip graph found 25
terms. `out/caps.tsv` lists the known upper bound of each class.

## 5. Lemmas from the labels

Sections 5 to 8 take a decomposition of <3,4,4> of length n = 32. Each lemma names the bounds that it needs.

### 5.1 Silent terms (Sun: at most one silent factor on each Q_v)

**S11 (proved; needs lb(709) = 28).** No label of a rectangular slot has rank 0 or 1. In other words: no first
label is silent on a space {X : X p = 0}.

*Proof.* Let J be the terms with a first label u p^T. By (9) with W = 0, |J| <= e and 3e <= |J|. So J is empty.
End of proof.

At a length n the number of such terms is at most n - 32 + e. With Tomar's bound 27 it is n - 31 + e.

**S12 (proved; needs rank(<3,3,4>) >= 28).** Let v be a nonzero vector of F^4. At most one second label has the
form v w^T. At most one has the form w v^T. No second label is zero. So at most 15 second labels have rank one.

*Proof.* Let S be the terms with a second label v w^T. They are silent on the Y with v^T Y = 0. Let e be the
dimension of the tests u v^T of slot X with support in S. S3 with R3 gives 28 <= 32 - |S| - 3 + e. Such a test has
a weight of 4 or more by (3). A binary code of dimension e >= 1 and least weight 4 has a length of e + 3 or
more. So |S| <= 1 + e gives e = 0 and |S| <= 1. No label is zero: without its term the decomposition has 31
terms, and rank(<3,4,4>) >= 28 + 4 by R1. A label p q^T of rank one takes the vector p, and there are 15 vectors.
End of proof.

This is the analog of Sun's line condition. At a length n the limit is n - 31.

### 5.2 Weights and labels, first part

**S13 (proved; needs S11).** A rank-one test of the square slot has a weight of 5 or more.

*Proof.* In (5), U is not the whole space {X : X p = 0}: the terms of I would be silent on it, against S11. So
dim U <= 8, dim V <= 8 and w >= 5. End of proof.

**S14 (proved; needs lb(707) = 27, lb(708) = 26, lb(706) = 24 and S13).** Fix p and take the 32 projections of
the first labels along p.
- None is zero.
- A matrix of rank 2 occurs at most once.
- A matrix of rank 3 occurs at most twice.
- A matrix of rank 1 occurs at most 5 times. It occurs at most 3 times if lb(706) = 25 and no rank-one test of the
  square slot has the weight 5.

The 32 first labels are different matrices.

*Proof.* (9) with W spanned by one matrix D gives |J| <= 28 - lb(D) + e. The e tests p w^T with support in J
have weights of 5 or more. So e = 0 for |J| <= 4 and e <= 1 for |J| <= 7. This gives 1, 2 and 5. Two equal first
labels of rank 2 or 3 have a vector p for which their projection has rank 2, by (8). End of proof.

We write m1, m2, m3 for these limits: 5, 1, 2, or 3, 1, 2 in the second case.

**S15 (proved; needs S14 with its limit m2 = 1).** Let n2 and n3 be the numbers of the first labels of rank 2 and 3. The number of the
pairs of first labels whose sum has rank one is at most

    (10)   (3 (m1 - 1) / 2) n2 + 4 n3,   and the second part is 0 if m3 = 1.

*Proof.* If A_i + A_j = u p^T, the two labels have one projection D along p. So the pairs are the pairs inside
the clusters: the sets of the labels with one projection along one p. A cluster of a D of rank 2 has one label.
By (8) each label of rank 2 is in 3 clusters of rank-one matrices. Each label of rank 3 is in 8 clusters of
matrices of rank 3. Clusters of the sizes m1 and 2 give the most pairs. End of proof.

**S16 (proved; needs S11, S12 and rank(<3,3,4>) >= 28).** A rank-one test of a rectangular slot has a weight of 7
or more.

*Proof.* Take X0 = u v^T and (6). V' is not the whole space {Z : Z u = 0}: its active third labels would be
w u^T, of rank one. U' is not the whole space {Y : v^T Y = 0}: its 4 or more active second labels would be
v w^T, and S12 allows one. So dim V' <= 7, dim U' <= 11 and w >= 6. Now let w = 6. Then U' is a hyperplane of
the 3x4 slot of the <3,3,4> of R3. A restriction of T334 to a hyperplane of that slot has a rank of 25 or more.
The reason: a rank-one test outside the hyperplane has a contraction of rank 3, so it costs at most 3 terms. S3 gives
25 <= 32 - 6 - 3 + e, so e >= 2. Then two independent tests u' v^T have their supports inside the 6 terms. Each
has a weight of 6 or more by the first part, so each support is the whole set, and their sum has an empty
support. Contradiction.
End of proof.

**S17 (proved; needs S13 and rank(<3,2,4>) = 20).** A test of rank two of the square slot has a weight of 8 or
more.

*Proof.* Let Y have the rank 2, the column space K and the support I of size w. The kernel of its contraction in
slot X is the 6-dimensional space U of the X that vanish on K. Suppose that every term of I is silent on U. Let
e be the dimension of the tests with columns in K and support in I. S3 with R7 gives 20 <= 32 - w - 8 + e.
These tests have ranks 1 and 2, so their weights are 5 or more. They form a binary code of length w, least weight
5 and dimension e >= w - 4 >= 2. No such code exists: the Griesmer bound asks for a length of e + 6. So the tests of slot X with
support outside I have a dimension of 5 or less. The same holds in slot Z. (4) gives w >= 18 - 5 - 5.
End of proof.

### 5.3 The weights of a rank-one test of the square slot (Sun: the weights of rank-one tests)

Let Y0 = p q^T have the support I of size w. W is the span of the projections along p of the first labels of I,
and k = dim W. W' and k' are the same for the third labels and q. So U of (5) has the dimension 9 - k.

**S18 (proved).** The following hold.

    (11)  span:       k <= w - 3 and k' <= w - 3
    (12)  Sylvester:  k + k' <= w - 3
    (13)  class:      lb(W) <= 28 - w + e and lb(W') <= 28 - w + e',  e, e' >= 1
    (14)  points:     w <= the sum over the nonzero matrices D of W of the limit m1, m2 or m3 of the rank of D

*Proof.* The first labels of I span a space of dimension 3 + k, because their span contains the matrices u p^T.
(12) is (5). (13) is (9) with J = I. (14) holds because each projection is a nonzero matrix of W. End of proof.

**S19 (proved).** The tests p x^T with support in I form a binary code of length w and dimension e that contains
the all-ones word. Each nonzero word is the support of a rank-one test. If e >= 2, then I is the disjoint union of
the supports of two tests p x^T.

*Proof.* Y0 itself gives the all-ones word. For a second test Y1, the supports of Y1 and Y1 + Y0 split I.
End of proof.

**S20 (proved; needs lb >= 22 for every line, lb(706) = 24, lb(709) = 28).** The
weights 6 and 8 do not occur. For each p at most one test p x^T has the weight 5, and for each q at most one test
x q^T. So at most 15 rank-one tests of the square slot have the weight 5.

*Proof.* Weight 6: by (13) with e = 1, lb(W) <= 23, so k >= 2 and k' >= 2, against (12). The value e = 2 needs
two tests of weight 3. Weight 8: e = 1 because 8 is not a sum of two possible weights. Then lb(W) <= 21 gives
k >= 3 and k' >= 3, against (12). Two tests of weight 5 with one p: their sum has the weight 10, 8, 6, .. and so
the weight 10. The supports are disjoint. Let J be their union. The code of S19 on J has dimension 2. For
dimension 3 the six words that are not constant come in pairs of the weights 5 and 5. Four column
multiplicities cannot give that. The 10 projections lie in one point of rank one or in a line with two such points.
(9) gives 10 <= 28 - 24 + 2 or 10 <= 28 - 22 + 2. Contradiction. End of proof.

**S21 (proved; needs rank(<2,3,4>) = 20 as an exact value, S16, S20, and lb >= 21 for the other planes).** No
rank-one test of the square slot has the weight 9 or the weight 10.

*Proof.* Weight 9: 9 is not a sum of two possible weights, so e = 1 and lb(W) <= 20. Lines have lb >= 22. So
k = k' = 3 by (12), and W is a plane with lb <= 20: the class 594 or the class 602.

Class 602: W is the matrices x y^T with one y. Then U is the space of the X with X p = X p' = 0 for a second
vector p'. All 9 terms of I are silent on U. S3 with R7 gives 20 <= 32 - 9 - 8 + e2, so e2 >= 5. So five
dimensions of tests with columns in span(p, p') have their supports in I. Their weights are 5 or more. A binary code of
dimension 5 and least weight 5 has a length of 12 or more by the Griesmer bound. Contradiction.

Class 594: W is the matrices x y^T with one x. Then U is the space of the X with X p = 0 and x^T X = 0. S3 with
R1 leaves 32 - 9 - 3 = 20 terms, and the restricted form is <2,3,4> of rank 20. This decomposition is minimal.
The restricted form is zero for every third argument Z = z x^T. If a third label of the 20 terms were not zero on
such a Z, the 20 products would be dependent, and 19 terms would be enough. So each test z x^T has its support
inside I and the 3 pivots. A term outside I is a pivot in every choice only if some test p w^T has exactly that
one term of its support outside I. The two tests of such a coset have the weights a and 11 - a: 5 and 6. S20
excludes 6. So each term outside I is outside some set of pivots, and the 15 tests z x^T have their supports
inside I. Their weights are 7 or more by S16, and their sum is 8 times the number of the terms of I with
C_i x not 0. So 105 <= 72. Contradiction.

Weight 10: the split 5 + 5 is excluded by S20, so e = 1 and lb(W) <= 19. By (12) one of k, k' is 3 or less. No
class of dimension 3 or less has lb <= 19. End of proof.

The test of weight 9 is the analog of Sun's four-word: both are tight against the exact rank of <2,3,4>. Sun needs
his sections 5 to 7 to exclude the four-word. Here the slack 0 of R1 excludes the analog in a few lines.

The rule of the proof for class 594 holds for every class whose annihilator has a common kernel. `words.py` uses
it as its rule (kernels). In the case D below the rule changes the result only through the weight 9
(`out/words.out`, line CHECK).

**S22 (computed: `words.py` -> `out/words.out`).** The possible weights of a rank-one test of the square slot at
length 32, and the most full-rank tests of one rectangular slot with a support disjoint from it ("cap"):

| Bounds | Possible weights | Caps |
|---|---|---|
| Rules of Wu and Peng, `wp` with our 58 bounds | 5, 7, 9, 10, 11, ... | 5: 72, 7: 24, 9: 0, 10: 16, 11: 12, 12: 12, 13: 6, 14: 6, 15: 4, 16: 4, 17 to 20: 1 |
| A: `ours`, 689 and 690 at 22 | 5, 7, 11, 12, 13, ... | 5: 72, 7: 24, 11: 6, 12: 6, 13: 4, 14: 4, 15 to 19: 1 |
| B: `ours` | 5, 11, 13, 14, ... | 5: 72, 11: 6, 13: 4, 14 to 18: 1 |
| D: `ours` with class 706 at 25 (S27) | 11, 13, 14, ... | 11: 6, 13: 4, 14 to 17: 1 |

The first row is the gate: it equals the caps of the main session's test [10]. A second gate gives Table 1 of Wu
and Peng at length 31. The rows A, B, D use (11) to (14), S19 to S21 and the limits of S14. The classes behind the
light weights:

| Weight | Class of W | Bound | Known upper bound | Budget 28 - w + 1 |
|---|---|---|---|---|
| 5 | 706, the point of rank one | 24 | 29 | 24 |
| 7 | 689 or 690, lines of rank-one matrices | 22 or 23 | 28 | 22 |
| 9 | 594 or 602, T334 modulo them is <2,3,4> | 20, exact | 20 | 20 |
| 11 | 379, dimension 4 | 18 | 20 | 18 |
| 13 | 16 to 19 classes of dimension 5 | 16, exact for those with most partners | 16 | 16 |

The upper bound 29 of the class 706 is the length of Smirnov's decomposition of the whole tensor [9]: T334 modulo
a subspace is a restriction of T334.

Sun gets a gap: a pure test has weight 4 or at least 8. Here the weights from 13 on cannot be excluded by class
bounds, because the bounds of their classes are exact.

### 5.4 The word of least weight and its support (Sun: the four-word)

**S23 (proved; needs S18 and the point bounds).** A rank-one test Y0 = p q^T of weight 5 has this form. The five
first labels have one projection D along p, of rank one. The five third labels have one projection D' along q, of
rank one. Every inequality is tight: (5) reads 21 = 5 + 8 + 8, and (13) reads 24 <= 24. The restriction R1 with
the three pivots outside I leaves 24 terms. So T334 modulo a matrix of rank one has a decomposition with 24
terms.

*Proof.* (12) gives k + k' <= 2. k = 0 needs lb(709) <= 24. So k = k' = 1, and (13) allows the point of rank one
only. End of proof.

### 5.5 The labels outside the support (Sun: the 23 exterior labels are distinct)

Fix a test Y0 = p q^T of weight 5 and its matrix D' = E11. V is the space of the Z with q^T Z = 0 that D'
annihilates: the tests of slot Z with a support outside I. The 27 terms outside I are the **outer terms**. The
**label** of an outer term is the projection of its third label along q, modulo D'. There are 255 nonzero labels.

**S24 (proved for the `ours` bounds, with a computed table: `five.py` -> `out/five.out`).** Let S be a subspace of
M(3,3) that contains D'. If fewer than 10 outer terms have a label in S, then at most 24 - lb(S) have. So the label of an outer term
spans with D' a line with lb <= 23, and only 42 of the 255 labels are possible:

| Class of the line | Rank counts | Labels | lb | Outer terms with one label | N3 | N2 |
|---|---|---|---|---|---|---|
| 689 | 3 of rank one | 3 | 22 or 23 | 2 or 1 | 24 | 78 |
| 690 | 3 of rank one | 3 | 22 or 23 | 2 or 1 | 24 | 78 |
| 692 | 2 of rank one, 1 of rank two | 36 | 23 | 1 | 32 | 74 |
| 691, 693, 694, 695, 696 | others | 213 | 24 | 0 | 32 to 40 | 70 to 82 |

N3 and N2 are the numbers of the tests of rank 3 and of rank 2 of V on which the label is zero. V has 72 tests of
rank 3 and 150 of rank 2.

*Proof.* (9) for S and q, with J = I and the outer terms with a label in S: 5 + j <= 28 - lb(S) + e. A second
test w q^T has both its tests of weight 11 or more by S20 to S22, so 10 or more outer terms. With j < 10, e = 1.
End of proof.

So the labels are distinct, as in Sun's Lemma 9, and the class table says more: each label is a matrix of rank
one modulo D'.

### 5.6 The count over the tests (Sun: the count over the pencils)

Sun sums Sylvester's inequality over his 42 tests of rank two and gets D >= 4k - 6. The analog here uses the
tests Z of rank 3 of V. Such a test has a contraction of rank 12. Its kernel in slot Y is the space of the tests
w q^T, of dimension 4. Y0 is one of them. Let j_Z
be the dimension of the tests w q^T with a support disjoint from Z. (4) gives j_Z >= 16 - weight(Z).

**S25 (computed: `five.py` -> `out/five.out`; the gate of the script gives Sun's numbers 14, 2, 4, the sum
102 + 2k and the bound 4k - 6).** Let D3 be the sum of j_Z - 1 over the 72 tests of rank 3 of V. Then

    (15)   D3 >= 5 * 72 + (the sum of N3 over the 27 outer terms) - 72 * 17.

The sum is between 816 and 864 for the labels that S24 allows. So the right side of (15) is between -48 and 0.
At a length n it is at most 1280 - 40 n.

So the first count says nothing: D3 >= 0 holds anyway. The margin is 0 at best, and each further term costs 40.
For comparison, Sun's count at a length n is D >= 4k + 642 - 24 n. He wins by 1 at 27 and loses 24 for each
further term.

The same count with the 150 tests of rank 2 of V gives a positive number. The sum of j_Z + a_Z - 1 is 798 or
more, which is 5.3 for each test. Here a_Z is the dimension of the rank-one tests of slot X in the second kernel. We have no upper
bound for this sum. It needs the weights of the tests of slot X and of the tests of rank two of slot Y inside
the zero set of Z. Our inputs do not give them.

### 5.7 The count over the points of the quotient plane (Sun: the Fano plane)

The tests w q^T modulo Y0 form a space with 7 nonzero points, as in Sun's proof. A point y has its outer support
T_y. D3 is at most the sum over the points of the number of the tests of rank 3 of V that are zero on every label
of T_y.

**S26 (computed: `five.py` -> `out/five.out`).** T_y has 10 or more outer terms with different labels, so its
labels span 4 or more dimensions. At most 4 tests of rank 3 of V are zero on four independent possible labels.
So D3 <= 28.

The two counts give 0 <= D3 <= 28. There is no contradiction. This is the first step of Sun's proof that fails
here. Section 7 excludes the test of weight 5 in another way.

### 5.8 The step that forces a light word (Sun's Proposition 7)

Sun shows that both codes cannot have all pure weights at 8 or more. His last inequality is 6 * 18 + 4 > 4 n,
which holds for n <= 27. The analog here is: not every rank-one test of the square slot has a weight of 11 or
more. Section 8 gives it as a linear program. Section 8.4 has an exact certificate that the program has no
feasible point.

## 6. The scorecard of Sun's steps

| Step of Sun's proof | Analog at length 32 | Input | Holds | Margin |
|---|---|---|---|---|
| At most one silent factor on each Q_v | S11: no silent first or third label. S12: at most one silent second label | rank(<3,3,4>) >= 28 | yes | limits n - 32 and n - 31 |
| Pure weights are 4 or at least 8 | S13 to S22: the weights 5, 11, 13, 14, .. | the class table; <2,3,4> exact | partly: no gap above 13 | the budget 28 - w + e against lb; 0 at the weights 5, 9, 11, 13 |
| A word of least weight exists (Proposition 7) | a rank-one test of weight 5 exists | section 8 | yes for the program (exact certificate, S32); `ROWS.md` proves its rows | least violation 0.012 |
| Its support: four labels u t^T | S23: five labels with one projection of rank one | lb(706) = 24 | yes | tight |
| The labels outside are distinct | S24: 42 possible labels, each at most once | the line bounds | yes | 24 - lb of the line |
| The count over the pencils | S25 | labels by class | no | 0 or less; 1280 - 40 n |
| The count over the Fano plane | S26 | S24 | holds, useless | D3 <= 28 |

## 7. The repair: the caps of the class table on the labels

### 7.1 A class raise by its caps alone

Let E be the subspace of a class and L a level. Suppose that a decomposition of T334 has exactly L terms outside
E. Each of the L terms has a label: the coset of its first factor modulo E. For every subspace S above E at most
L - lb(S) of the L terms have their first factor in S (Tomar's Lemma 4.2 [3]). If no multiset of L labels meets
these caps, then rank(T334 mod E) >= L + 1. Tomar's searches and ours use the same caps and then search for
completions. Here no search is needed.

**S27 (computed and certified: `raise_ip.py` -> `out/raise_ip.out`).** With the caps of the subspaces of
dimension dim E + 3 and less:

| Class, level | Bounds | Most labels that meet the caps | Needed | Result |
|---|---|---|---|---|
| 706 (rank-one point), 24 | `ours` | 21 | 24 | the class 706 has the bound 25 |
| 706, 24 | `ours`, 689 and 690 at 22 | 22 | 24 | the same |
| 706, 24 | `survey` | 21 | 24 | the same |
| 706, 24 | `wp` (Tomar's table alone) | 36 | 24 | not excluded |
| 689, 22 and 690, 22 | `wp` (Tomar's table alone) | 15 | 22 | the classes 689 and 690 have the bound 23 |
| 689, 22 and 690, 22 | `ours` | 14 | 22 | the same |
| 618, 24 (rank exactly 24) | each | 37 or more | 24 | not excluded, as it must be |
| 595, 22 (rank exactly 22) | each | 36 | 22 | not excluded, as it must be |
| 594, 19 and 602, 19 (rank exactly 20) | each | 21 | 19 | not excluded: the caps alone do not give 20 |
| 379, 18 | each | 22 | 18 | not excluded |

The script finds the number with an integer program (HiGHS). It then certifies the number without HiGHS. It
writes "at least m labels meet the caps" as a formula in conjunctive normal form. For m = the number, CaDiCaL
finds a model, and the script checks the model. For m + 1, CaDiCaL proves that there is none, and `drat-trim`
checks each proof ("s VERIFIED"). The linear relaxation gives 28 for
class 706, so the result needs the integers.

Gates of the script:
- The classes 618 and 595 have decompositions of those lengths, and the script does not exclude them.
- The result 23 for the classes 689 and 690 agrees with Wang's table (689) and with Tomar's search (690).
- `gate_caps.py` (`out/gate_caps.out`) takes 19 real decompositions from our records. Four are of T334 modulo
  the matrix of rank three, with 26 terms. 14 are of quotients by planes, one is of a quotient by a class of
  dimension 7. Every one meets every cap, and the last 15 meet some caps with equality. So a bound that is one too high would
  show.
- The class lookup is gated in `out/gate_lib.out` (the orbit sizes of Wu and Peng) and inside each script.

**Consequences.**
- The test of weight 5 does not exist: by S23 it needs a decomposition of T334 modulo a rank-one matrix with 24
  terms. Its 27 outer terms alone would need 27 labels, and 21 fit.
- The rank-one point has the cap 3 again, as at length 31 with Tomar's table.
- The bound 25 for the class 706 comes from our raised bounds: with Tomar's table alone the caps allow 36 labels.
  One raised bound is enough: the class 412 at 22. It is the bound in 384 of the 585 binding caps. Take Tomar's
  table with the classes 689 and 690 at 22, no bound for the classes 594 and 602, and the class 412 at 22. Then
  at most 23 labels fit, and 24 are needed. This is the check of the paper session (`check/caps_check.py` ->
  `check/out/check.out`), with its own class lookup, its own SAT formula and a `drat-trim` check.
- The raise of 689 and 690 needs the `wp` bounds only. So the `ours` bounds with the class 706 at 25 follow from
  three inputs: Tomar's table as Wu and Peng read it, our 58 verified bounds, and the exact rank of <2,3,4>.
- Tomar's table has no certified bound for the class 706, and Wu and Peng use 24. The bound 24 follows from the
  table: for W inside W', T334 mod W' is a restriction of T334 mod W, so the rank of T334 mod W is at least
  lb(W'). The class 691 is a line through a matrix of rank one, and its bound is 24. We did not find the bound 25
  in our records or in the sources of this document. We did not search further.

This is a count with labels, but not Sun's. Sun counts one sum of dimensions in two ways. Here the class table
restricts the labels of the outer terms to 42 matrices. The caps of 585 subspaces of dimension 4 then leave room
for 21 of them.

### 7.2 The raises in the verified program

The session that builds the verified search of <3,3,4> ran the raises on 2027-01-01 with its verified driver
`rank334`. The source is the one of commit 49e9f84 [10], without a change; Verus reports 1,471 verified items and
0 errors for it. The record is `matmul/r334/verus334/runs/caps/README.md` with the folder `rec/` beside it [10].
The record is in commit 5ef540b. We read the record. We did not run the program.

**The raises of S27 again (cited: the record above).**

| Class | Raise | Search | Result |
|---|---|---|---|
| 689 | from 22 to 23 | no job, no leaf | raised |
| 690 | from 22 to 23 | no job, no leaf | raised |
| 412 | from 21 to 22 | 61,130 leaves, all refuted | raised |
| 706 | from 24 to 25 | one job, 4 nodes, no leaf | raised |

The verified call proves a conditional statement: IF every class has the bound of the table of the run, THEN the
four classes have the new bounds. The table is the column `cert_lb` of Tomar's `table_v2.tsv` [3], with three
values set by hand:
- the class 689 at 22, because the line lies in a plane of the class 596, which has 22;
- the class 690 at 22, because the line lies in a plane of the class 601, which has 22;
- the class 706 at 24, because the point lies in a line of the class 691, which has 24.

A subspace of S' has the bound of S' at least, so the three values follow from the table. In this run they are
premises on paper: the driver has no step for a containment.

A later run removed the premises (cited: `matmul/r334/verus334/runs/mono/README.md`, commit bfbd07c [10]). The
driver got a step for a containment, and the verified call checks the map of each such step. The three values
are steps of the verified call now. Its statement: IF 605 classes of dimension 2 to 8 have the bound of the column
`cert_lb`, THEN the classes 689 and 690 have the bound 23, the class 412 has 22 and the class 706 has 25. No
raise of the classes 689, 690 and 706 had a leaf.

The same session ran each raise again in a call of its own. In that call every class that the rows of the raise
do not name has the bound 0. Each result is the same. The bound 25 of the class 706 uses 608 of the 710 classes. It
uses no bound of the classes 707, 708 and 709. Of the bounds that our route raised it uses one, the class 412
at 22, as the check of the paper session found (section 7.1).

So the three raises of S27 have two sources now: the integer program with its SAT certificates, and the verified
program. The two agree.

## 8. The global step: the relaxation of Wu and Peng with rows from the labels

### 8.1 The program

Wu and Peng [2] describe a linear relaxation. Its unknowns are histograms. One kind is the share of the tests of
a slot and a rank that have a given weight. The other kind is the share of the pairs of tests of two slots with
disjoint supports. Its rows are necessary conditions. The main session wrote the rows of one slot and of two
slots as a linear program [10]. It gated the program on the verifier and the witnesses of [2]. At length 32 with the caps of the first row of S22
it is feasible. So the count of Wu and Peng alone does not give 33.

`lp344.py` takes that program and changes two things.

1. The caps and the possible weights of the rank-one tests of the square slot come from S22.
2. It adds rows that come from the labels:

| Row | Statement | Source |
|---|---|---|
| x1 | at most 15 coefficients of rank one in the square slot | S12 |
| x2 | at most 15 rank-one tests of weight 5 in the square slot | S20 |
| x3 | no two equal coefficients in a rectangular slot | S14 |
| x5 | the pairs of coefficients of a rectangular slot with a sum of rank one: at most (10) | S15 |
| x6 | a rank-one test of a rectangular slot has a weight of 7 or more | S16 |
| x7 | a test of rank two of the square slot has a weight of 8 or more | S17 |

The numbers of coefficients by rank and of pairs by the rank of the sum are linear in the histogram of one slot
(the character sums of [2]). `gate_real.py` checks these formulas against a direct count.

`rows344.py` builds the same program with every coefficient as a fraction, for the exact certificate of
section 8.4.

### 8.2 The results

**S28 (computed, in floating point: `lp344.py` -> `out/lp_*.out`; for the cases D and K with all rows, S32
proves the result "NOT feasible" in exact arithmetic).** "Violation" is the least number t by which
every inequality row must be relaxed, in the units of the rows divided by their largest coefficient. t = 0 means
feasible.

| Case | Bounds and caps | Rows | Result | Violation |
|---|---|---|---|---|
| main (gate) | rules of Wu and Peng, first row of S22 | none | feasible | 0 |
| B | `ours`: the weight 5 is possible | all | feasible | 0 |
| D | `ours` with class 706 at 25 (S27) | all | NOT feasible | 0.0118 |
| D | the same | x5 and x6 only | NOT feasible | 0.0059 |
| D | the same | all but x7 | NOT feasible | 0.0060 |
| D | the same | all but x6 | feasible | 0 |
| D | the same | all but x5 | feasible | 0 |
| D | the same | all but x6 and x7 | feasible | 0 |
| K | as D without S21: the weight 9 stays possible | all | NOT feasible | 0.0120 |
| L | as K with the classes 594 and 602 at 19 | all | feasible | 0 |
| G | `ours`, weight 5 excluded, class 706 left at 24 | all | NOT feasible | 0.0115 |
| H | as G with 689 and 690 at 22: the weight 7 is possible | all | feasible | 0 |
| J | as G with the `survey` bounds | all | NOT feasible | 0.0115 |
| I | as G, and a first factor of rank three at most once (S10) | all | NOT feasible | 0.159 |
| F | as D, and HYPOTHESIS: the class 379 at 19, so no weight 11 | all | NOT feasible | 0.140 |
| E | `survey`, class 706 at 25, a first factor of rank three at most once | all | NOT feasible | 0.487 |

Case D by two other algorithms of HiGHS, the dual simplex and the interior point method: the violation is 0.011823
in each (`out/lp_D_ds.out`, `out/lp_D_ipm.out`). Case K the same way: 0.011978 and 0.011977.

The violations of two cases with different rows are not on one scale, because each row has its own unit.

What the table shows:
- The test of weight 5 is the one obstacle. With it (case B) the program is feasible, without it (D, G) it is not.
- The rows x5 and x6 are needed, and they are enough. The rows x1, x2, x3 and x7 are not needed in case D.
- The classes 689 and 690 must be at 23 (case H). S27 gives that.
- The exact rank 20 of <2,3,4> is needed as the bound of the classes 594 and 602 (case L). The lemma S21 is not
  needed (case K), and neither is S17, which is the row x7.
- The margin of case D is thin. The lift test of class 708 widens it 13 times (case I). A raise of the class 379
  would widen it 12 times (case F); the caps alone do not give that raise (S27).

**Gates of the program.**
- The main session's gates [10]: the program has no feasible point at length 31 with the constraints of Wu and
  Peng (violation 0.25), and it is feasible at length 32, where their witness satisfies every row.
- `gate_real.py` (`out/gate_real.out`) takes two real decompositions of <3,4,4>: the schoolbook decomposition
  with 48 terms, and the same with Strassen's seven products for one 2x2x2 block, 47 terms. The script multiplies
  each out first. Their histograms satisfy all 51,870 and all 49,613 rows of the program built for the lengths 48
  and 47. The largest violation is 2e-16, and many rows hold with equality: 19,180 of the 44,206 rows on pairs for
  the second decomposition. The rows themselves come from the text of [2]; this gate is a test of them on real
  data, not a proof.
- The case main gives the main session's result again.
- Section 8.4 has the gates of the exact certificate. Among them are the same two decompositions in exact
  arithmetic.

### 8.3 Why the count of Wu and Peng stops at 32, and what the labels add

Wu and Peng count the pairs of a full-rank test Z of a rectangular slot and a rank-one test of the square slot
with disjoint supports. A test Z of weight w has 16 - w or more partners. A coefficient of rank 3 is active on
1264 of the 2520 full-rank tests, one of rank 2 on 1248.

**S29 (proved).** Over the 2520 full-rank tests Z of a rectangular slot of a decomposition of length n:

    (16)   the sum of (16 - weight(Z)) = 16 * 2520 - 1264 n + 16 n2 = 1136 + 16 n2 at n = 31, and -128 + 16 n2 at n = 32,
    (17)   at n = 32: the sum of (weight(Z) - 16)^2 = 18176 - 80 m1 + 16 m2,

where n2 is the number of coefficients of rank 2, and m1, m2 are the numbers of pairs of coefficients whose sum
has rank 1, 2. Here every coefficient has rank 2 or 3 (S11), and no two coefficients are equal (S14).

*Proof.* (16) counts the pairs of a test and an active coefficient. For (17): the sum of the squares of the
weights counts the pairs of active coefficients. Let a, b, c be the numbers of tests on which two coefficients
and their sum are active. Then both coefficients are active on (a + b - c) / 2 tests. So the sum of the squares is n times the sum of
the weights minus the sum over the pairs of the number for their sum. The numbers are 1344, 1248, 1264 for the
ranks 1, 2, 3, and the number of pairs is 496. `gate_real.py` checks the identity on a real decomposition.
End of proof.

So each further term costs the lower count 1264, and the threshold 16 is the dimension of the square slot. At
length 31 the mean weight is about 15.5 and partners are forced. At length 32 the mean is about 16, and partners
are forced by the spread of the weights only. The spread is (17). The labels enter through m1: S15 bounds it, and this is the
row x5. The unlabelled relaxation lets m1 be large.

### 8.4 The exact certificate

**The program in fractions.** `rows344.py` builds the program of a case with every coefficient as a fraction. It
calls the row builder of the main session's program [10] in its exact mode and adds the rows from the labels.
The program of case D has:
- 2,028 unknowns, each 0 or more;
- 14 unknowns that are fixed to 0: the excluded weights;
- 21,742 rows "<=" and 16 rows "=", with 601,073 coefficients.

Write the rows as

    (18)   sum over j of A_rj x_j <= b_r   for each row r of the first kind,
           sum over j of E_ej x_j  = g_e   for each row e of the second kind.

**The certificate.** A certificate gives a fraction y_r for some rows of the first kind and a fraction z_e for
some rows of the second kind. These are the **multipliers**. They must pass three tests:

    (19)   (a)  y_r >= 0 for each r;
           (b)  R_j >= 0 for each unknown j that is not fixed, where R_j = sum of y_r A_rj + sum of z_e E_ej;
           (c)  beta < 0, where beta = sum of y_r b_r + sum of z_e g_e.

**S32 (proved; the certificates are computed, and `cert_check.py` checks them in exact arithmetic:
`out/cert_check_*.out`).** A program with a certificate has no feasible point. The programs of the cases D and K
have certificates:

| Case | File | Rows with a multiplier | beta | Longest multiplier |
|---|---|---|---|---|
| D | `out/cert_D.txt` | 511 | about -1.07e-05 | 62 digits |
| K | `out/cert_K.txt` | 505 | about -1.07e-05 | 58 digits |
| K, with fewer parts of the program | `out/cert_K_lean.txt` | 531 | about -4.54e-06 | 63 digits |

*Proof.* Let x be a feasible point. Multiply row r by y_r and row e by z_e, and add. By (a) the result is: the
sum of R_j x_j is at most beta. Each x_j is 0 or more, and x_j = 0 for a fixed j. So by (b) the sum is 0 or more.
Then 0 <= beta, against (c). End of proof.

The size of beta has no meaning: a certificate times a positive number is a certificate. "Digits" counts the
numerator and the denominator together.

**What S32 says, and what it does not say.** It says that the program, as `rows344.py` builds it, has no
feasible point. So the result "NOT feasible" of S28 does not rest on HiGHS or on floating point any more. It does
not say that each row of the program holds for every decomposition with 32 terms. That is step 2 of section 10,
and `ROWS.md` has it.

**The checker.** `cert_check.py` reads a case and a certificate file. It builds the rows with `rows344.py` and
tests (19) with the fractions of Python. Its test function has 23 lines. It uses the standard library only, runs
with `python3 -I` and calls no solver. The check trusts these things:
- `rows344.py`, and the row builder of [10] in its exact mode;
- the verifier of [2]: two of its functions give the character sums in the coefficients, and its reader gives
  the class table;
- `words.py` and `lib344.py`, which give the caps and the excluded weights of the case;
- the integers and fractions of Python.

The row builder of [10] imports numpy and scipy for its solver part. The rows do not use them. Where the two
packages are missing, `rows344.py` puts empty modules in their place.

A second construction of the rows exists since the check of the paper session: `check/cert_recheck.py` shares no
code with the first three items of this list, gives the same programs for the cases D and K, and accepts the
three certificates (section 10).

**How the multipliers are found.** `cert_find.py` proposes them. It is not part of the check, and it shares only
`rows344.py` with the checker.
1. It divides each row by its largest coefficient and gives the program to HiGHS in floating point. One more
   unknown t lets each row of the first kind be violated by t. HiGHS minimizes t.
2. t = 0 means feasible: the script writes nothing. Case D has t = 1.35e-05 in these units.
3. It rounds the multipliers of HiGHS to fractions with the denominator 2^64.
4. Exact repair. After the rounding, 218 values R_j of case D are negative, the least about -2e-11. For each of
   them the script raises the multiplier of one row that has the coefficient 1 on x_j. For a pair entry this is
   a row `mass`. For an entry of one slot it is a row `norm`.
5. Pruning. It removes a row when (19) still holds without it, until no row can go. So no row of the file is
   redundant by itself.

**Gates.** A checker that accepts is not a gate by itself. Each gate below has a known answer.
`run_cert.sh` runs all of them and compares each result with the answer (`out/run_cert.out`).

| Gate | Known answer | Result |
|---|---|---|
| The control at length 31: the program with the constraints of Wu and Peng. [2] proves that no decomposition exists there. | The checker accepts a certificate. | `cert_find.py` wrote a certificate of 30 rows, and the checker accepts it (`out/cert_check_gate31.out`). |
| The certificate of case D with one row changed (`cert_gates.py` -> `out/cert_gates_D.out`). | The checker rejects a change that breaks (19). | Row removed: rejected for 511 of 511 rows. Multiplier doubled: 395 rejected. Halved: 510 rejected. Sign changed: 511 rejected. A second computation of every verdict agrees. The certificate of length 31 the same way: 30 of 30, 14, 30 and 30 (`out/cert_gates_gate31.out`). |
| The same certificate with the multiplier of a row `norm` raised by 1. | (a) and (b) hold, (c) fails: rejected. | Rejected by (c). |
| A row with the tag of another row, a row twice, a row number that does not exist. | Rejected. | Rejected, each one. |
| The lengths 48 and 47, where real decompositions exist: the two decompositions of `gate_real.py` (`gate_exact.py` -> `out/gate_exact.out`). | The program has a feasible point, so no certificate exists. | Their histograms, as fractions, satisfy every row exactly: 51,870 rows "<=" and 13 rows "=" at length 48, 49,613 and 13 at length 47. `cert_find.py` finds t = 0 and writes no certificate. The checker rejects 40 random sets of multipliers for each program. |
| The arithmetic of the checker at these two points. | beta minus the sum of R_j x_j equals the sum of y_r times the slack of row r. | Equal, as fractions, for each of the 80 random sets. |
| The function `moment` of `rows344.py`, which makes the rows x1, x3 and x5. | The direct count on the two decompositions. | Equal, as fractions, for sets of one and of two labels and each rank. |
| The cases B and main at length 32, which are feasible in floating point (S28). `cert_find.py --attempt` writes its best multipliers with (a) and (b). | The checker rejects them by (c). | Rejected by (c): beta is about +9.39e-06 for case B and about +1.05e-05 for the case main (`out/cert_check_B.out`, `out/cert_check_main.out`). |
| The rows of `rows344.py` against the rows that `lp344.py` gives to HiGHS (`gate_rows.py` -> `out/gate_rows.out`). | The same unknowns, fixed unknowns, rows, coefficients and right sides. | The same for the cases D, K, B, main and D with the rows x5 and x6 only; the largest difference of a coefficient is 0. |

The first gate needs a remark. The theorem of [2] says that no decomposition with 31 terms exists. It does not
say that this relaxation has no feasible point. So the gate shows that the checker accepts a certificate whose
conclusion agrees with a known theorem. The gates at the lengths 48 and 47 are the other side: a certificate
there would be false, and none comes out.

**What the certificates use.** The kinds of rows, with the number of rows of each kind in the program of case D
and in the three certificates:

| Kind | What one row says | In the program | In `cert_D` | In `cert_K` | In `cert_K_lean` |
|---|---|---|---|---|---|
| `norm` | the shares of the tests of one slot and one rank sum to 1 | 10 | 5 | 5 | 6 |
| `pos1` | for a slot, a rank r and a number d: the number of the sets of d labels whose sum has the rank r is 0 or more | 429 | 36 | 36 | 39 |
| `n0` | no label is zero | 3 | 2 | 2 | 0 |
| `flat` | the ranks of the labels of one slot sum to 48 or more | 3 | 0 | 0 | 0 |
| `n1` | no label of a rectangular slot has rank one (S11) | 2 | 1 | 1 | 1 |
| `mass` | for the tests of one slot, rank and weight, and a rank j: the partners of rank j with a disjoint support are at most all partners of rank j | 646 | 140 | 137 | 132 |
| `pos2` | the count of `pos1` for the partners of one test that have a disjoint support: these partners form a subspace, and a character sum over a subspace is 0 or more | 18,376 | 296 | 292 | 323 |
| `cap` | a rank-one test of the square slot of weight w has at most cap(w) partners of full rank with a disjoint support in one rectangular slot (S22) | 18 | 9 | 10 | 10 |
| `dims` | Sylvester's inequality (4) for the two spaces of partners with disjoint supports of one test, as nine linear rows | 2,268 | 19 | 19 | 19 |
| x1 | S12 | 1 | 1 | 1 | 0 |
| x3 | S14 | 1 | 1 | 1 | 0 |
| x5 | S15 | 1 | 1 | 1 | 1 |
| all | | 21,758 | 511 | 505 | 531 |

A **partner** of a test is a test of another slot whose product with it is zero. The numbers of sets of labels
by the rank of their sum are linear in the histogram of a slot; this is the function `moment`. The program of
case K has 20 rows `cap`.

The excluded weights. An unknown that is fixed to 0 is an excluded weight. A certificate **needs** an exclusion
when its value R_j is negative on that unknown.

| Excluded weights | Source | `cert_D` | `cert_K` | `cert_K_lean` |
|---|---|---|---|---|
| rank-one tests of a rectangular slot: 4, 5, 6 | S16 (the row x6) | needs all | needs all | needs all |
| tests of rank two of the square slot: 6, 7 | S17 (the row x7) | needs both | needs both | needs none |
| rank-one tests of the square slot: 3, 4 | S13 | needs both | needs both | needs both |
| the same: 5 | S23 with S27 | needs it | needs it | needs it |
| the same: 6, 8 | S20 | needs both | needs both | needs both |
| the same: 7, 10, 12 | S18 and S19 with the bounds (the computation of S22) | needs all | needs all | needs all |
| the same: 9 | S21 | needs it | not excluded in case K | not excluded in case K |

`cert_lean.py` made the third certificate. It asks HiGHS, in floating point, which parts of the program of case K
can go. A part is the rows of one kind, or one exclusion; an exclusion that goes makes its weight possible, with
no cap. Its answers (`out/cert_lean_K.out`) are a guide, not a proof:
- Without any one of these parts the program becomes feasible:
  - the rows x5, `n1`, `cap`, `dims`, `pos1` or `pos2`;
  - an exclusion 3, 4, 5, 6, 7, 8, 10 or 12 of the rank-one tests of the square slot;
  - the exclusion 4 or 6 of the rank-one tests of a rectangular slot.
- These parts can go together: the rows x1, x3, `flat` and `n0`, and the two exclusions of S17.

The certificate `cert_K_lean` is exact evidence for the second line. It is a certificate of case K, the checker
accepts it, and it uses none of those parts.

**What this sizes.** The step after the certificate is a written proof of each kind of row that a certificate
uses. With `cert_K_lean` that is:
- five kinds of the relaxation of [2], for every decomposition of every length: `norm`, `mass`, `pos1`, `pos2`,
  `dims`;
- the rows `n1` and x5, which are S11 and S15;
- the rows `cap` and the excluded weights, which come from S13, S14, S16, S18 to S20, S22, S23 and S27;
- the use of one histogram for the two rectangular slots. It stands for the mean of a decomposition and of its
  image under the transposition of section 2.1.

It does not need S17, S21, the row x1 or the row x3. S12 stays in the list of the lemmas: the proof of S16
uses it.

`ROWS.md` has these proofs, for every kind of row of the program and not only for the kinds of this list (S33 to
S45). Its gate `gate_proofs.py` adds a third real decomposition, with 48 terms, whose slots X and Z have different
data. The point of that decomposition satisfies every row of the program of length 48 exactly. The two
decompositions of the table above have the same data in both rectangular slots. So they do not test the use of
one histogram for the two slots, and the third one does.

## 9. Comparison with Wu and Peng's proof of 32: the caps

Their proof at length 31 restricts to a decomposition of <3,3,4> with 27 terms and reads Tomar's table. The cap of
a class is 27 - lb. At length 32 the restriction has 28 terms, and the cap with our bounds is 28 - lb.
`out/caps.tsv` has both for each of the 710 classes, with the bounds of each set and the known upper bounds.

**S30 (computed: `caps.py` -> `out/caps.tsv`, `out/caps.out`).**

| Dimension | Classes | Cap lower by 1 | Cap equal | Cap higher by 1 | Bound exact, no raise possible |
|---|---|---|---|---|---|
| 0 | 1 | 0 | 1 | 0 | 0 |
| 1 | 3 | 0 | 1 | 2 | 1 |
| 2 | 17 | 0 | 2 | 15 | 0 |
| 3 | 95 | 0 | 20 | 75 | 8 |
| 4 | 239 | 4 | 31 | 204 | 18 |
| 5 | 239 | 0 | 3 | 236 | 79 |
| 6 | 95 | 0 | 0 | 95 | 55 |
| 7 | 17 | 0 | 0 | 17 | 16 |
| 8 | 3 | 0 | 0 | 3 | 3 |
| 9 | 1 | 0 | 0 | 1 | 1 |
| all | 710 | 4 | 58 | 648 | 181 |

The classes of low dimension:

| Class | Cap at 31, `wp` | Cap at 32, `ours` | After S27 | What a count with labels recovers |
|---|---|---|---|---|
| 709, the whole tensor | 0 | 0 | 0 | nothing is lost |
| 707, the point of rank two | 1 | 1 | 1 | nothing is lost |
| 708, the point of rank three | 1 | 2 | 2 | 1 by the lift test (S10). No raise: the rank is exactly 26 |
| 706, the point of rank one | 3 | 4 | 3 | recovered by S27 |
| 689, 690 | 5 | 5 | 5 | the loss of the reading at 22 is recovered by S27 |
| the 15 other lines | 3 or 4 | 4 or 5 | 4 or 5 | not recovered |
| the 18 planes of our route | 3 | 3 | 3 | nothing is lost |
| the planes 594 and 602 | 8 | 8 | 8 | nothing is lost, by S7 |
| the 75 other planes | 3 to 6 | 4 to 7 | 4 to 7 | with the survey bounds 40 of them have the cap of length 31 or less |

Three kinds of loss:
1. **The caps of the classes that are not raised: one more term each.** A label count recovers a cap where the
   class can rise. S27 did it for three classes. It cannot where the bound is exact: 181 classes, among them the
   point of rank three and the classes of the weights 13 and more.
2. **The pivot allowance e.** With the least weight 5 the rules of [2] allow e up to 3 from the weight 10 on.
   The labels recover this: at most one test of weight 5 for each p (S20), then none (S27), so e = 1 up to the
   weight 21.
3. **The lower count: 1264 for each term.** Labels do not recover it. They replace it: the spread (17) forces
   partners, and the row x5 bounds the spread from below.

## 10. The verdict

**A route that looks feasible.** It is not Sun's proof with other numbers. It keeps his kind of lemma and drops
his two counts.

**S31 (conjecture).** rank(<3,4,4>) >= 33 over F2.

The route to a proof, with S11 to S21 as its lemmas:

| Step | Work | State on 2027-01-01 |
|---|---|---|
| 1 | An exact certificate for the linear program: the multipliers of the rows as fractions, and a check in exact arithmetic. | Done for the cases D and K: S32, section 8.4. |
| 2 | A written proof of each kind of row of the program: the kinds of the relaxation of [2], the rows `n1`, `cap`, x1, x3 and x5, and the excluded weights. | Written: `ROWS.md`, S33 to S45. The proofs do not use [2] as an authority. The gate `gate_proofs.py` compares the formulas of the proofs with the rows of the programs, checks the facts of the proofs on three real decompositions, and fails on each of thirteen planted faults. The paper session read `ROWS.md` at commit 9c5876c: no error found, and its seven remarks are taken in. No person has read it. |
| 3 | The three raises of S27 with the verified program of `matmul/r334/verus334`. | Done: section 7.2. A second run of the verified program has the three values that the first run set by hand as steps of the verified call. No premise on paper is left. |
| 4 | A wider margin. The lift test of class 708 for a remainder of rank 2 in the verified program gives case I (0.159). The verified run covers the ranks 1 and 0 only [10]. | Open, and not needed for the route. The cost is one pass over the leaves of class 708 at level 26 in lift mode. |
| 5 | A second reading of S11 to S21 and of the rules of `words.py` by a person, then a formal version if wanted. | Open; days. The paper session derived S1 to S21 again and found no error. |

No step is a long search. The risks are in step 2 and step 5: an error in the proof of a row or in a lemma of
this document.

**The check of the paper session (2027-01-01).** Its notes and `check/` have the details.
- It derived S1 to S21 again by hand. It found no error.
- Its own scripts, with their own class lookup, give S27 and the rows B and D of S22 again. Its own SAT formula,
  with CaDiCaL and `drat-trim`, confirms each optimum of S27.
- It read the row builder of [10] and `lp344.py`, and it ran case D again: the violation is 0.011823.
- It found the facts on the class 412 (section 7.1), on the three raised bounds (below) and on [13] (S7).
- It read `ROWS.md` at commit 9c5876c. It derived S33 to S45 again and found no error. Its tests are
  `check/rows_recheck.py`, and its seven remarks are in `ROWS.md`, section 8, part F.
- It wrote a note with its own written argument, `doc/rank344_33.tex` (commit 42bc45c). This document does not
  use that note.
- It built every row of the programs of the cases D and K again with its own code (`check/cert_recheck.py`): its
  own rank function, its own character sums by brute force, its own Krawtchouk sums, and the caps and limits of
  its own `check/weights_check.py`. Its programs equal those of `rows344.py` row by row, as fractions. The three
  certificates of S32 hold on its rows, and it rejects six changed inputs (`check/out/cert_recheck.out`).

Both readers are sessions of one assistant. No person and no proof assistant has checked the proofs.

**What the result rests on.**
- Three raised bounds of our <3,3,4> route: the class 709 at 28, the class 707 at 27 and the class 412 at 22.
  The verified run gives them, given Tomar's table [10], [3]. Take Tomar's table, these three bounds and the
  raises of section 7. Then the limits of S14, the possible weights and the caps of case D are the same as with
  all 58 bounds (the check of the paper session). Sun's proof [1] gives 28 for the whole tensor. It does not give
  the class 707 at 27. With 26 there the limit m2 of S14 is 2, and S15 needs 1.
- The raises of section 7: the class 706 at 25 and the classes 689 and 690 at 23.
- rank(<2,3,4>) = 20 as an exact value [5], [6], [13], as the bound of the classes 594 and 602. With 19 the
  program is feasible (case L).
- The rows of the relaxation of Wu and Peng [2], as the main session wrote them [10]. `ROWS.md` proves each kind.
- The lemmas of this document. They are proved on paper. One second reading by the paper session found no error.
- The certificate of S32 and its checker.

**Earlier claims of 33.** The paper session searched on 2027-01-01: five web searches by the statement, and the
repositories of Wu and Peng, of Sun and of Tomar. It found no claim of rank(<3,4,4>) >= 33 over F2. The searches
did not find the 32 of Wu and Peng either, so their reach is limited.

**What it does not give.**
- For <4,4,4>: substitution from 33 gives 37, below the 39 that Wu and Peng claim. Their count for <4,4,4> at
  length 39 stays far from a contradiction with our bounds: 14,688 against 291,600 [10]. With 33 for <3,4,4>
  the least weight 6 holds at length 39, which that number assumes. A treatment of <4,4,4> by this method
  would need the class table of <3,4,4> at the base 33, and no such table exists.
- For <3,4,4> at length 33: the slack of R1 is 1 there, every cap is one larger, and S11 fails. Nothing here
  speaks for 34.

**A wider margin.** Case I and case E have violations of 0.16 and 0.49. Their added inputs are results of our
<3,3,4> route that are not formally verified: the lift test of class 708 and the survey of the low planes.

## 11. The files of this folder

| File | Content |
|---|---|
| `lib344.py` | matrices, the group G0, the class table with the four sets of bounds, the class lookup |
| `gate_lib.py` | gates of the library: the orbit sizes of [2], their counts 1136 > 900, the transposes |
| `caps.py` | S30 |
| `words.py` | S22; gates: Table 1 of [2] and the caps of the main session's test |
| `five.py` | S24 to S26; gate: Sun's numbers |
| `raise_ip.py` | S27 |
| `gate_caps.py` | the caps on 19 real decompositions |
| `lp344.py` | S28 |
| `gate_real.py` | the rows of the program, the moment formulas and the identity of S29 on two real decompositions |
| `rows344.py` | the program of a case with every coefficient as a fraction; the format of a certificate file |
| `cert_check.py` | S32: the checker of a certificate |
| `cert_find.py` | proposes a certificate from the multipliers of HiGHS; not part of the check |
| `cert_lean.py` | a certificate that uses fewer parts of the program |
| `cert_gates.py` | the checker on changed certificates |
| `gate_exact.py` | two programs with a feasible point in exact arithmetic; the function `moment`; the arithmetic of the checker |
| `gate_rows.py` | the rows of `rows344.py` against the rows of `lp344.py` |
| `run.sh`, `run_all.sh` | one script, and all of them but the certificates; `out/` has their outputs |
| `run_cert.sh` | the certificates and their gates, and the gate of `ROWS.md`; `out/run_cert.out` compares each result with its known answer |
| `ROWS.md` | S33 to S45: what each kind of row of the program says, and its proof |
| `gate_proofs.py` | the gate of `ROWS.md`: its formulas against the rows of the programs, its facts on three real decompositions, thirteen planted faults |
| `out/cert_D.txt`, `out/cert_K.txt`, `out/cert_K_lean.txt`, `out/cert_gate31.txt` | the certificates; a line is a row with its multiplier |
| `check/` | the scripts and the output of the check of the paper session |
| `compare_out.sh` | compares the outputs of a new run with those of a commit, without dates and durations |
| `clean_copy_2027-01-01.txt` | the record of a run of both drivers from a clean copy of commit cc1479a |

The scripts read three things outside this folder. The repository of Wu and Peng [2] at commit 82f799d and the two
tables of Tomar's archive [3] are arguments. The records of `matmul/r334` [10] are read in place:
`exp/wupeng/wp_lp.py`, `runs/gate/wupeng_counting/test_ours.out`, `gate/low_planes.txt`, `runs/ub/`,
`runs/gate/point708_completions_2026-12-25.txt`.

    ./run_all.sh WP IN

    ./run_cert.sh WP IN

WP is the folder of [2], IN the folder with `seeded334.tsv` and `table_v2.tsv`. The first run takes about 35
minutes on one thread, the second about 14 minutes. The plain Python scripts run with `python3 -I`; the checker
`cert_check.py` is one of them. `lp344.py`, `gate_real.py`, `raise_ip.py`, `cert_find.py`, `cert_lean.py`,
`gate_exact.py`, `gate_rows.py` and `gate_proofs.py` need numpy or scipy and run with `python3 -E`. `raise_ip.py` also needs PySAT
and calls `cadical` and `drat-trim`. Each run has no network access.

**A run from a clean copy.** Both drivers ran on 2027-01-01 from a clean copy of commit cc1479a: the folder and
the five inputs that it reads in `matmul/r334`. The folder `out/` of the copy was set aside first, so every output
had to be made again (`clean_copy_2027-01-01.txt`). Both drivers ended with the status 0, and `run_cert.sh` had
every line as expected. `compare_out.sh` compared the 54 outputs with those of the commit, without dates and
durations.
- 53 outputs were the same. Seven of them were equal byte for byte, the four certificates among them.
- One differed, `out/raise_ip.out`, in four header lines: the known upper bound of the class 706 was 32 in the
  commit and is 29 in the run. The committed file was older than the rule of `lib344.py` that no class has an
  upper bound above 29 (section 5.3). No number of labels, no model and no proof of S27 differs. The file of the
  clean run is in `out/` now.

Not done:
- a reading of the proofs of this document and of `ROWS.md` by a person;
- a check of the proofs of [2], [5], [6] and [13];
- any formal verification of this document. The raises of section 7.2 are the one part that a verified program
  ran.

## References

1. W. Sun. "A lower bound of 28 for binary 3 x 3 by 3 x 4 matrix multiplication." Manuscript and Lean 4 proof,
   3 December 2026. [github.com/Lotus-in-Igne/rank334-f2](https://github.com/Lotus-in-Igne/rank334-f2), file
   `paper/rank334.tex`.
2. P. Wu and Q. Peng. "Lower bounds of 32 and 39 for binary matrix multiplication." Version 1.1.0, 5 December
   2026. [hexagonmath.org/2612.00461v1](https://hexagonmath.org/2612.00461v1), doi:10.5281/zenodo.24816417;
   programs: [github.com/zxcipo753/binary-matmul-lower-bounds](https://github.com/zxcipo753/binary-matmul-lower-bounds).
3. T. S. Tomar. "The rank of 4x4 matrix multiplication over F2 is at least 35." 2026.
   [hexagonmath.org/2611.00372v2](https://hexagonmath.org/2611.00372v2), doi:10.5281/zenodo.24645831; programs,
   tables and Lean proof: [github.com/tejasvi/rank444-f2](https://github.com/tejasvi/rank444-f2),
   doi:10.5281/zenodo.23761132.
4. J. E. Hopcroft and L. R. Kerr. "On minimizing the number of multiplications necessary for matrix
   multiplication." SIAM Journal on Applied Mathematics 20 (1971), 30-36. Technical report:
   [ecommons.cornell.edu](https://ecommons.cornell.edu/entities/publication/32e40873-9d35-4fdc-83d5-837e820f8b6f).
5. I. D'Ambrosio. "The exact F2-rank of 2x3 by 3x4 matrix multiplication." Zenodo, 11 August 2026.
   doi:10.5281/zenodo.21895176.
6. J. Yang. "New lower bounds on tensor rank of (n,2,m) matrix multiplication with GPT-6." Version 3, 12 October
   2026. [arXiv:2609.14393](https://arxiv.org/abs/2609.14393).
7. C. Wang. "Automated lower bounds for small matrix multiplication complexity over finite fields." 2026.
   [arXiv:2603.07280](https://arxiv.org/abs/2603.07280).
8. T. S. Tomar. "The rank of 3x3 matrix multiplication over F2 is 23." 2026.
   [arXiv:2610.11823](https://arxiv.org/abs/2610.11823).
9. A. V. Smirnov. "The bilinear complexity and practical algorithms for matrix multiplication." Computational
   Mathematics and Mathematical Physics 53 (2013), 1781-1795. doi:10.1134/S0965542513120129.
10. This repository, [github.com/gsidebottom/matmul_f2](https://github.com/gsidebottom/matmul_f2), at commit
    52b19a3: `matmul/r334/README.md` (the <3,3,4> route, its verified run, the survey of the low planes, the exact
    quotient ranks, the lift test of class 708) and `matmul/r334/runs/gate/wupeng_counting_2027-01-01.txt` (the
    test of the count of [2] and its linear program). The verified program is `matmul/r334/verus334`; its source
    is the one of commit 49e9f84. The records of section 7.2 are `matmul/r334/verus334/runs/caps/`
    (commit 5ef540b) and `matmul/r334/verus334/runs/mono/` (commit bfbd07c).
11. J. D. Laderman. "A noncommutative algorithm for multiplying 3 x 3 matrices using 23 multiplications."
    Bulletin of the American Mathematical Society 82 (1976), 126-128.
12. Tools: HiGHS ([highs.dev](https://highs.dev)) through SciPy; CaDiCaL
    ([github.com/arminbiere/cadical](https://github.com/arminbiere/cadical)); drat-trim
    ([github.com/marijnheule/drat-trim](https://github.com/marijnheule/drat-trim)); PySAT
    ([pysathq.github.io](https://pysathq.github.io)).
13. A. Tsyganov, U. Parkina, S. Samsonov and M. Rakhuba. "A lower bound for <3,2,m> matrix multiplication."
    18 September 2026. [arXiv:2609.22054](https://arxiv.org/abs/2609.22054).
