# The rows of the linear program for <3,4,4> at length 32: what each kind of row says, and why it holds

Written on 2027-01-01 for step 2 of the route of `ANALYSIS.md`, section 10. `ANALYSIS.md` is "the analysis" below.
This document continues its numbering. The statements S1 to S32 and the displays (1) to (19) are in the analysis.
This document has the statements S33 to S45 and the displays (20) to (36). Each statement has one of the four
kinds of the analysis: proved, computed, cited, conjecture. A number in brackets, as [2], is a reference of the
analysis.

## 1. What this document proves, and its state

The analysis has a linear program for each of its cases (section 8) and an exact certificate that the programs of
the cases K and D have no feasible point (S32). A certificate says nothing about decompositions until each row of
the program is proved for them. This document has those proofs.

**The main statement is S45** (section 7). Take a decomposition of <3,4,4> over F2 with 32 terms. Take its
histograms and the histograms of its transposed image, and take their mean. This mean is a feasible point of the
program of case K, and of the program of case D.

The state of these proofs:
- One session wrote them. A second session, the one that prepares the paper on <3,3,4>, read them on the same
  day. It derived each statement again and found no error. Its seven remarks are in this version (section 8,
  part F). Both are sessions of one assistant. No person has read the proofs.
- `gate_proofs.py` checks three things in exact arithmetic (section 8). The formulas of this document give the
  rows of the program, coefficient by coefficient. The facts that the proofs use hold for every test of three
  real decompositions. The transposition rule holds for them. Thirteen planted faults make the gate fail.
- S45 rests on lemmas of the analysis and on class bounds. Section 7 lists them.
- S45 and S32 together would give rank(<3,4,4>) >= 33 over F2. In this folder that statement stays the conjecture
  S31 until a person has read the chain, or a proof assistant has checked it.

Where a reader should look first. Every certificate of case K needs the rows x5, `n1`, `cap`, `dims`, `pos1` and
`pos2` and the excluded weights (section 8.4 of the analysis). Their proofs are S34, S35 (d), S36, and S41 with
S42 here, and the lemmas S11, S13, S15 and S16 of the analysis.

The parts:

| Section | Content |
|---|---|
| 2 | the data of a decomposition, and the unknowns of the program |
| 3 | four tools: character sums, the partners of a test, the count over the partners, the transposition |
| 4 | the rows of one slot: `norm`, `pos1`, `n0`, `flat`, `n1`, x1, x3, x5, and the weights that x6 and x7 exclude |
| 5 | the rows of two slots: `mass`, `pos2`, `dims` |
| 6 | the rows `cap` and the possible weights of a rank-one test of the square slot |
| 7 | S45, and what it rests on |
| 8 | the gates |

## 2. The data of a decomposition

### 2.1 Slots and formats

F is the field with two elements, and chi(v) = (-1)^v for v in F. The form is tr(X Y Z) of (1), and Omega is a
decomposition of length n, as in (2). The three slots have a cyclic order: X, Y, Z, X.

A slot P has a **format** (a, b, c): P = M(a,b), the **next slot** is P+ = M(b,c), and the **previous slot** is
P- = M(c,a).

| Slot P | Format (a, b, c) | Next slot P+ | Previous slot P- | Labels |
|---|---|---|---|---|
| X = M(3,4) | (3, 4, 4) | Y | Z | A_i |
| Y = M(4,4) | (4, 4, 3) | Z | X | B_i |
| Z = M(4,3) | (4, 3, 4) | X | Y | C_i |

The trace is cyclic. So for each slot P the form is tr(T T' T'') with T in P, T' in P+ and T'' in P-.

A test, its support and its weight are as in section 2.1 of the analysis. A nonzero test T has the **state**
(i, w): i is its rank and w its weight. N_i(p,q) is the number of the matrices of rank i in M(p,q). For a set S of
terms, lambda_S is the sum of the labels of one slot over the terms of S.

### 2.2 Counts and shares

For a slot P with the format (a, b, c):

- t_P(i,w) is the number of the tests of P in the state (i,w).
- A **pair of P** is a pair (T, T') of a nonzero test T of P and a nonzero test T' of P+ with disjoint supports.
  u_P(i,w; j,v) is the number of the pairs of P with T in the state (i,w) and T' in the state (j,v).
- The **shares** are

      (20)   h_P(i,w) = t_P(i,w) / N_i(a,b),
             g_P(i,w; j,v) = u_P(i,w; j,v) / ( N_i(a,b) N_j(b-i,c) ).

S35 shows that the denominator of g_P is the number of the pairs (T, T') of the ranks i and j with T T' = 0.

### 2.3 The unknowns of the program, and the point of a decomposition

The program has one unknown for each **key**.

- A key of one slot is (shape, i, w). The shape is (3,4) for both rectangular slots and (4,4) for the square slot.
  The keys are: (3,4,i,w) for 1 <= i <= 3 and 4i <= w <= n, and (4,4,i,w) for 1 <= i <= 4 and 3i <= w <= n.
- A key of two slots is an unordered pair of keys of one slot. The keys are: the pairs of (3,4,i,w) and (4,4,j,v)
  with i + j <= 4 and w + v <= n, and the pairs of (3,4,i,w) and (3,4,j,v) with i + j <= 3 and w + v <= n.

So the program does not tell slot X from slot Z. The **point** Pi(Omega) of a decomposition has these values:

    (21)   at (3,4,i,w):                   ( h_X(i,w) + h_Z(i,w) ) / 2
           at (4,4,i,w):                   h_Y(i,w)
           at (3,4,i,w) with (4,4,j,v):    ( g_X(i,w; j,v) + g_Y(j,v; i,w) ) / 2
           at (3,4,s) with (3,4,s'):       ( g_Z(s; s') + g_Z(s'; s) ) / 2

In the third line g_X counts pairs of a test of X and a test of Y, and g_Y counts pairs of a test of Y and a test
of Z. In the fourth line g_Z counts pairs of a test of Z and a test of X. S37 shows that Pi(Omega) is the mean of
the data of Omega and of its transposed image.

A **row of a slot P** is a linear equation or inequality in h_P, in the shares g_P of the pairs with the next
slot, and in the shares of the pairs of P- with P. The program **writes** it in its unknowns: each share goes to the
unknown of its key.

## 3. Four tools

### 3.1 Character sums

**S33 (proved).**
(a) Let T be a matrix of rank j in M(p,q). The sum of chi(<M, T>) over the matrices M of rank r in M(p,q) depends
on r and j only. We call it K_r(j), or K_r(j; p,q). K_r(0) = N_r(p,q).
(b) Let J be a set of m positions and I' a subset of v of them. The sum of (-1)^|S meets I'| over the subsets S of
J of size d is

    (22)   P_d(v; m) = the sum over t of (-1)^t C(v, t) C(m - v, d - t).

It is the coefficient of z^d in (1 - z)^v (1 + z)^(m - v).
(c) Let D be a subspace of a vector space over F and f a linear map from D to F. The sum of chi(f(v)) over v in D
is |D| if f = 0, and 0 if not.

*Proof.* (a) For invertible g and h the map M -> g M h^T keeps the rank, and <g M h^T, T> = <M, g^T T h>. Two
matrices of rank j are g^T T h for one another. (b) S has t positions in I' and d - t outside. (c) If f is not 0,
it is 1 on half of D. End of proof.

The verifier of [2] has the tables K_r(j) (`rank_characters`) and P_d(v; m) (`binary_character`).

**S34 (proved; the count of the sets of labels).** Let P be a slot with the format (a, b, c) and the labels
lambda_1, .., lambda_n. Let m_P(r,d) be the number of the sets S of d terms whose sum lambda_S has the rank r. Then

    (23)   2^(ab) m_P(r,d) = N_r C(n,d) + the sum over the states (i,w) of t_P(i,w) K_r(i) P_d(w; n).

*Proof.* For a test T and a set S, chi(<lambda_S, T>) = (-1)^|S meets supp T|. Take the sum over all tests T of P,
all matrices M of rank r and all sets S of size d of chi(<M + lambda_S, T>). Sum over T first: by S33 (c) the
result is 2^(ab) for each pair (M, S) with M = lambda_S, and 0 for the others. That is the left side. Sum over M
and S first: by S33 (a) and (b) the test T gives K_r(rank T) P_d(weight T; n). The zero test gives N_r C(n,d). End
of proof.

With the shares, (23) says that m_P(r,d) = mu_P(r,d), where mu_P(r,d) is this function of h_P:

    (24)   mu_P(r,d) = ( N_r C(n,d) + the sum over (i,w) of N_i K_r(i) P_d(w; n) h_P(i,w) ) / 2^(ab).

mu_P(r,1) is the number of the labels of rank r. mu_P(r,2) is the number of the pairs of labels whose sum has the
rank r. The scripts call this function `moment`.

### 3.2 The partners of a test

**S35 (proved; S1 and S2 for every slot).** Let T be a test of P of rank i >= 1, with the support I of size w.
(a) w >= c i.
(b) A test T' of P+ with a support disjoint from I has T T' = 0. A test T'' of P- with a support disjoint from I
has T'' T = 0.
(c) The tests of P+ with a support disjoint from I form a subspace D+(T). It lies in K+(T), the space of the T'
with T T' = 0. There is a linear bijection from K+(T) to M(b-i, c) that keeps the rank. The same holds for P-:
D-(T) lies in K-(T), the space of the T'' with T'' T = 0, and K-(T) goes to M(c, a-i).
(d) dim D+(T) >= bc - w, dim D-(T) >= ca - w, and dim D+(T) + dim D-(T) >= c (a + b - i) - w.
(e) The number of the pairs (T, T') of a test of P of rank i and a test of P+ of rank j with T T' = 0 is
N_i(a,b) N_j(b-i,c). It is also N_j(b,c) N_i(a,b-j).

*Proof.* By (2) the form beta(T', T'') = tr(T T' T'') is the sum over the terms of I of the products
<label, T'> <label, T''>. Its rank is c i: for T with ones at (1,1) to (i,i) it is the sum of T'_rk T''_kr over
r <= i and k <= c, and a change of bases brings every T of rank i to that form. A sum of w products has a rank of
w at most. This is (a). If the support of T' is disjoint from I, then beta(T', T'') = 0 for all T'', so T T' = 0.
If the support of T'' is disjoint from I, then tr(T'' T T') = 0 for all T', so T'' T = 0. This is (b). For (c):
"disjoint from I" is a set of w linear equations. T T' = 0 says that the columns of T' lie in the kernel of T, of
dimension b - i; coordinates in that kernel give the bijection. T'' T = 0 says that T'' is zero on the image of T,
so T'' is a map from a space of dimension a - i. For (d): the first two bounds count the equations. The third is
Sylvester's inequality for beta as a product of two matrices with w rows, as in S2. (e) counts the pairs in two
orders: T first, or T' first; T T' = 0 says that T is zero on the image of T'. End of proof.

A **partner** of T is a nonzero test of D+(T) or of D-(T). By (b) a pair of P is a test with one of its partners.
By (e) the denominator of g_P in (20) is the number of the pairs of those ranks with the product zero. By (e) the
two ways to write that number are equal. So a pair of P- with P has one denominator, from whichever slot it is
counted.

**S36 (proved; the count over the partners of one test).** Let T be as in S35. Let Q be P+ or P-, let D be D+(T)
or D-(T), and let (p, q) be (b-i, c) or (c, a-i). For a rank s <= min(p,q) and a number d with 0 <= d <= n - w,

    (25)   the sum over T' in D of K_s(rank T'; p,q) P_d(weight T'; n - w) = |D| times a count,

so the sum is 0 or more. The count is the number of the pairs (M, S) with three properties: M is a matrix of rank s
in M(p,q); S is a set of d terms outside I; and <M, phi(T')> = <lambda_S, T'> for every T' in D. Here phi is the
bijection of S35 (c), and lambda_S is the sum of the labels of slot Q over S.

*Proof.* Take the sum over T' in D, over the matrices M of rank s and over the sets S of d terms outside I, of
chi(<M, phi(T')> + <lambda_S, T'>). Sum over M and S first. By S33 (a) the sum over M is K_s(rank T'), because phi
keeps the rank. The support of T' lies in the n - w terms outside I, so by S33 (b) the sum over S is
P_d(weight T'; n - w). Sum over T' first: by S33 (c) each pair (M, S) gives |D| or 0. End of proof.

### 3.3 The transposition

The transposed image of Omega has the terms (C_i^T, B_i^T, A_i^T). It is a decomposition of the same length
(section 2.1 of the analysis). We write Omega^T for it.

**S37 (proved).**
(a) The data of Omega^T are the data of Omega with slot X and slot Z exchanged:

    (26)   t_X(Omega^T) = t_Z(Omega),   t_Z(Omega^T) = t_X(Omega),   t_Y(Omega^T) = t_Y(Omega),
           u_X(Omega^T)(s; s') = u_Y(Omega)(s'; s),   u_Y(Omega^T)(s'; s) = u_X(Omega)(s; s'),
           u_Z(Omega^T)(s; s') = u_Z(Omega)(s'; s).

(b) Pi(Omega) is the mean of the data of Omega and of Omega^T, and Pi(Omega^T) = Pi(Omega).
(c) Let a row of a slot hold for the data of every decomposition of length n. Then the row, as the program writes
it, holds at Pi(Omega) for every decomposition Omega of length n. Its value at Pi(Omega) is the mean of its values
for Omega and for Omega^T.

*Proof.* (a) A test T of slot X of Omega^T pairs with the label C_i^T to <C_i, T^T>. So T has in Omega^T the
support that the test T^T of slot Z has in Omega, and the two have one rank. The same holds for slot Z and slot X,
and for slot Y with itself. A pair (T, T') of slot X of Omega^T goes to the pair (T'^T, T^T) of slot Y of Omega:
a test of Y, then a test of Z, with the same supports. The two other lines are the same argument.
(b) Put (26) into (21). The two shares of one line of (21) have one denominator. The reason: the transposition of
matrices maps the pairs (T, T') with T T' = 0 of slot X to those of slot Y, with the ranks exchanged. It maps
those of slot Z to themselves.
(c) Take a row of slot X. It has shares h_X(s), shares g_X(s; y) and shares g_Z(z; s). The program writes them
as the unknowns at (3,4,s), at (3,4,s) with (4,4,y), and at (3,4,z) with (3,4,s). By (21) and (26) the values of
Pi(Omega) there are the means of h_X(s), of g_X(s; y) and of g_Z(z; s) over Omega and Omega^T. The row is linear.
The rows of slot Z are the mirror image. For a row of slot Y the shares are h_Y(s), g_Y(s; z) and g_X(x; s), and
(21) and (26) give the same result. End of proof.

So it is enough to prove each row for the data of one slot of an arbitrary decomposition.

## 4. The rows of one slot

P is a slot with the format (a, b, c), and k = min(a, b). The tags are the names of the rows in the program.

**S38 (proved; four kinds of rows, for every decomposition of every length n).**

    (27)   norm(P, i):      the sum over w of h_P(i,w) = 1                          for 1 <= i <= k
           pos1(P, r, d):   mu_P(r,d) >= 0                                          for 0 <= r <= k, 0 <= d <= n
           flat(P):         the sum over r of r mu_P(r,1) >= a b c
           n0(P):           mu_P(0,1) = 0, if no label of slot P is zero

The program has pos1 divided by the positive number N_r C(n,d) / 2^(ab): the sum over (i,w) of
( N_i K_r(i) P_d(w; n) / (N_r C(n,d)) ) h_P(i,w) is -1 or more.

*Proof.* norm: every test of rank i has a weight from c i to n, by S35 (a). pos1: mu_P(r,d) is the count m_P(r,d)
by S34. n0: mu_P(0,1) is the number of the zero labels. flat: the left side is the sum of the ranks of the labels
of slot P. Write each label as a sum of as many matrices u v^T as its rank. This gives a decomposition of the form
(u, v, T', T'') -> tr(u v^T T' T'') = v^T T' T'' u in four arguments, with as many terms as the left side. That
form is the sum of u_r v_s T'_sk T''_kr over r <= a, s <= b and k <= c. Take (u, T') as one argument and (v, T'')
as the other. Each of the a b c products u_r T'_sk pairs with exactly one product v_s T''_kr. So this flattening
has the rank a b c, and the decomposition has a b c terms or more. End of proof.

**S39 (proved, given the lemmas that it names; the rows from the labels at n = 32).** For a decomposition of
<3,4,4> with 32 terms:

    (28)   n0(P):   mu_P(0,1) = 0                          for each slot P
           n1(P):   mu_P(1,1) = 0                          for P = X and P = Z                       (S11)
           x1:      mu_Y(1,1) <= 15                                                                 (S12)
           x3:      mu_P(0,2) = 0                          for P = X and P = Z                       (S14)
           x5:      mu_P(1,2) <= (3 (m1 - 1) / 2) mu_P(2,1) + 4 mu_P(3,1)   for P = X and P = Z      (S15)
           x6:      h_P(1,w) = 0 for w = 4, 5, 6           for P = X and P = Z                       (S16)
           x7:      h_Y(2,w) = 0 for w = 6, 7                                                       (S17)

In x5, m1 and m3 are limits of S14. The term 4 mu_P(3,1) is for m3 = 2; it is 0 for m3 = 1. The row also needs
the limit m2 = 1: a projection of rank two occurs once, so its cluster has no pair. With m2 = 2 the row is false.
The programs of the cases K and D have the limits 3, 1, 2 (S44), and the scripts refuse to build x5 for another
m2.

*Proof.* n0: a term with a zero label can be left out, and rank(<3,4,4>) >= 32 by S6 and R1 of S4. n1: S11 says
that no label of a rectangular slot has rank one. x1: S12 allows 15 labels of rank one in the square slot. x3: by
S14 the 32 labels of a rectangular slot are different, so no pair has the sum 0. x5: by S11 the labels of a
rectangular slot have the ranks 2 and 3, so mu_P(2,1) and mu_P(3,1) are the numbers n2 and n3 of S15, and
mu_P(1,2) is the number of the pairs that S15 bounds. x6 and x7: S16 and S17 exclude these states. Each lemma holds
for slot Z as for slot X (section 2.1 of the analysis). End of proof.

In the program x1, x3 and x5 are rows. x6 and x7 are unknowns that are fixed to 0. The rows x3 and x5 and the
unknowns of x6 are on the keys of the shape (3,4); S37 (c) covers that. The analysis has one more row, x2, for the
cases in which the weight 5 is possible. The programs of the cases K and D do not have it.

## 5. The rows of two slots

P is a slot with the format (a, b, c), and (i, w) is a state of P. Q is P+ or P-, with its **kernel format**
(p, q) = (b-i, c) for P+ and (c, a-i) for P-. For a state (j, v) of Q, gamma_Q(j,v) is the share of the pairs of
the states (i,w) and (j,v). For Q = P+ it is g_P(i,w; j,v). For Q = P- it is the share of the pairs of P- with P.
Its denominator is N_i(a,b) N_j(p,q) in both cases, by S35 (e). For one test T in the state (i,w),
d_T(j,v) is the number of its partners in Q in the state (j,v). The sum of d_T(j,v) over the tests T in the state
(i,w) is N_i(a,b) N_j(p,q) gamma_Q(j,v), and the number of those tests is N_i(a,b) h_P(i,w).

The states (j,v) of the partners have 1 <= j <= min(p,q), because a partner lies in the kernel space of S35 (c).
They have v >= (the third entry of the format of Q) times j by S35 (a), and v <= n - w.

**S40 (proved; three kinds of rows, for every decomposition of every length n).**

    (29)   mass(P, (i,w), Q, j):     the sum over v of gamma_Q(j,v) <= h_P(i,w)
    (30)   pos2(P, (i,w), Q, s, d):  h_P(i,w) + the sum over (j,v) of
                                     ( N_j K_s(j) P_d(v; n-w) / (N_s C(n-w, d)) ) gamma_Q(j,v) >= 0
    (31)   dims(P, (i,w), al, be):   al ( h_P(i,w) + the sum over (j,v) of N_j(b-i,c) gamma_P+(j,v) )
                                   + be ( h_P(i,w) + the sum over (j,v) of N_j(c,a-i) gamma_P-(j,v) )
                                   >= rho h_P(i,w)

In (30), N and K are those of the kernel format (p,q), 0 <= s <= min(p,q) and 0 <= d <= n - w. In (31), (al, be)
is one of (1,0), (0,1), (1,1), (1,2), (2,1), (1,4), (4,1), (1,8), (8,1), and rho is the least value of
al 2^e + be 2^f over the pairs (e, f) with

    (32)   max(0, bc - w) <= e <= c (b - i),   max(0, ca - w) <= f <= c (a - i),   e + f >= c (a + b - i) - w.

*Proof.* Each row is a sum over the tests T in the state (i,w) of one fact about T, divided by N_i(a,b).
mass: the partners of T of rank j lie in K(T), which has N_j(p,q) elements of rank j (S35 (c)). So the sum of
d_T(j,v) over v is N_j(p,q) at most.
pos2: (25) with the zero test apart says that N_s C(n-w, d) plus the sum over (j,v) of d_T(j,v) K_s(j) P_d(v; n-w)
is 0 or more. Divide by N_s C(n-w, d).
dims: D+(T) has 2^e elements and D-(T) has 2^f elements, where e and f are their dimensions. So 2^e is 1 plus the
sum of d_T(j,v) over the partners in P+, and 2^f is the same for P-. By S35 (c) and (d) the pair (e, f) meets
(32). So al 2^e + be 2^f >= rho. End of proof.

## 6. The rows `cap` and the possible weights

### 6.1 The rows

The square slot has two more things in the program. W_all is a set of weights, and cap is a function on it.

    (33)   cap(Y, (1,w), Q):   N_3(3,3) times the sum over v of gamma_Q(3,v) <= cap(w) h_Y(1,w)
                               for w in W_all and Q = Z, X
           fixed:              h_Y(1,w) = 0 for each w that is not in W_all

The row says: the tests of the state (1,w) of slot Y have cap(w) partners of rank 3 in slot Q on average, or
fewer. The kernel format is (3,3) for both Q.

**S43 (proved, given S42).** Let every rank-one test of the square slot have its weight in W_all. Let each such
test of weight w have at most cap(w) partners of rank 3 in slot X and at most cap(w) in slot Z. Then (33) holds.

*Proof.* The sum of d_T(3,v) over v is cap(w) at most for each test T in the state (1,w). Sum over these tests
and divide by N_1(4,4). End of proof.

### 6.2 The rules that give W_all and cap

Y0 = p q^T is a rank-one test of the square slot with the support I of size w. As in section 5.3 of the analysis,
W is the span of the projections along p of the first labels of I, and k = dim W. W' and k' are the same for the
third labels and q. E is the space of the tests p x^T with support in I, and e = dim E.

The class table gives for each class c:
- its dimension dim c;
- the numbers wh_r(c) of the matrices of rank r in the subspace;
- the number zh_3(c) of the matrices of rank 3 in its annihilator;
- the bound lb(c).

The rules of this section do not use the class of the transposed subspace. `words.py` uses it, and its result is
the same (S44).

The rules use a set WS of weights and three functions of it.

- G(m, dmin, kmax) is the largest k <= kmax for which dmin + ceil(dmin/2) + .. + ceil(dmin/2^(k-1)) <= m. By the
  Griesmer bound a binary linear code of length m and least weight dmin or more has a dimension of G(m, dmin, kmax)
  at most, if its dimension is kmax at most.
- The **limits** m_r(WS) for r = 1, 2, 3: m_r is the largest j such that

      (34)   j' <= n - 4 - lb(the point class of rank r) + G(j', min WS, 4)   for every j' from 1 to j.

  The point classes are 706, 707, 708 for the ranks 1, 2, 3.
- The **code test** C(w, e, WS). C(w, 1, WS) holds. C(w, 2, WS) holds if there is a number a with a in WS and
  w - a in WS. C(w, 3, WS) holds if there are four numbers m0 to m3 that are 0 or more, with the sum w, such that
  all six sums of two of them are in WS. C(w, 4, WS) is C(w, 3, WS). E(w, WS) is the largest e from 1 to 4 such
  that 3 e' <= w and C(w, e', WS) hold for every e' from 2 to e.

  `words.py` has one more condition in its code test: at most one word of weight 5. The rules of this text do
  not have it. Without the condition E(w, WS) can only be larger, so side(w) and adm(w) can only be larger. So
  the rules of this text need no proof of that condition. They give the caps and the weights of the two programs
  all the same (S44).

One step of the rules, for a weight w of WS:

    (35)   side(w) = the classes c with  1 <= dim c <= w - 3,
                                         w <= m_1 wh_1(c) + m_2 wh_2(c) + m_3 wh_3(c),
                                         lb(c) <= n - w - 4 + E(w, WS);
           kmin(w) = the least dimension of a class of side(w);
           adm(w)  = the classes c of side(w) with dim c + kmin(w) <= w - 3;
           Phi(WS) = the weights w of WS for which adm(w) is not empty.

The rules start with a set WS_0 and repeat WS -> Phi(WS) until Phi(WS) = WS. The result is W_all. The limits
m_r = m_r(W_all), the sets adm(w) of the last step, and

    (36)   cap(w) = the largest zh_3(c) over the classes c of adm(w)

are the other results. Case K starts with WS_0 = {5, .., 32}. Case D starts with {5, .., 32} without 9.

**S41 (proved; needs S11, S13, S18, and the bounds 25, 27 and 26 of the three point classes).** No rank-one test
of the square slot has the weight 5.

*Proof.* Let w = 5. E is a binary code of length 5 that contains the all-ones word (S19). A second word and its
complement would have weights a and 5 - a, and both are 5 or more by S13. So e = 1. By (12), k + k' <= 2. k is
not 0: the first labels of I would be matrices u p^T, against S11. The same holds for k'. So k = 1, W is spanned by
one matrix D, and (9) gives 5 <= 32 - 4 - lb(D) + 1. So lb(D) <= 24. The three point classes have the bounds 25,
27 and 26. End of proof.

S42 does not need S41. The first step of the rules finds it: every class of side(5) has the dimension 2, and
2 + 2 > 5 - 3. S41 shows that step by hand.

**S42 (proved; the rules are sound. It needs S5, S11, S13, S18, S19 and the class table; case D also needs
S21).** Let n = 32, and let the rules start with the set of case K or of case D. For every decomposition of
<3,4,4> with 32 terms:
(a) every rank-one test of the square slot has its weight in W_all;
(b) for a vector p, a matrix of rank r is the projection along p of m_r first labels at most; the same holds
for the third labels and a vector q;
(c) for a rank-one test Y0 of weight w, the class of W is in adm(w), and so is the class of the transposed
matrices of W';
(d) Y0 has at most cap(w) partners of rank 3 in slot X, and at most cap(w) in slot Z.

*Proof.* Call a set WS of weights **good** if every rank-one test of the square slot of every decomposition with
32 terms has its weight in WS. The start set of case K is good by S13: such a test has a weight of 5 or more. The
program fixes every weight that is not in W_all, and the weights 3 and 4 are among them. The start set of case D is
good by S13 and S21. We show: if WS is good, then (b) and (c) hold with the limits and the sets adm of the step on WS, and so
Phi(WS) is good. Then every set of the rules is good, and W_all is good. This is (a), and (b) and (c) follow for
W_all.

Let WS be good.

*The limits.* Fix p and a matrix D of rank r, and let J be a set of j' terms whose first labels have the
projection D along p. (9) with the span of D gives j' <= n - 4 - lb + e_J. Here e_J is the dimension of the tests
p x^T with support in J. Their supports form a binary code of length j' and of the dimension e_J <= 4. Each
nonzero word is the support of a rank-one test of the square slot, so its weight is in WS. So
e_J <= G(j', min WS, 4), and j' meets (34). Every subset of a set of such terms is a set of such terms. So (34)
holds for every j' up to the number of the terms with the projection D, and this number is m_r at most.

*The dimension e.* E gives a binary code of length w and dimension e that contains the all-ones word, and each
nonzero word has its weight in WS (S19). By (9), 3e <= w. A code of dimension 2 with the all-ones word has a word
of a weight a and its complement of the weight w - a. A code of dimension 3 with the all-ones word has a generator
matrix whose columns are of four kinds. Let m0 to m3 be the numbers of the columns of each kind. Then the six
words other than 0 and all-ones have the weights m_i + m_j. A code of dimension 4 contains one of dimension 3 with the
all-ones word. A code of dimension e contains such codes of each smaller dimension. So C(w, e', WS) holds for
every e' up to e, and e <= E(w, WS).

*The class of W.* Let c be the class of W. No first label of I has the projection 0, by S11. So k >= 1, and by (14)
w is at most the sum of the limits over the nonzero matrices of W. By (11), k <= w - 3. By (13) and the bound on
e, lb(c) <= n - w - 4 + E(w, WS). So c is in side(w).

*The class of W'.* The third labels of Omega are the transposed first labels of Omega^T. Y0^T = q p^T is a
rank-one test of the square slot of Omega^T with the same support. Its space W is the space of the transposed
matrices of W'. So the class c' of those matrices is in side(w) too, by the last paragraph for Omega^T.

*Sylvester.* k' = dim c' >= kmin(w) and k = dim c >= kmin(w). By (12), k + k' <= w - 3. So c and c' are in
adm(w), and w is in Phi(WS).

(d) The partners of Y0 in slot X are the nonzero tests X with X p = 0 that every matrix of W annihilates (section
2.4 of the analysis). With the 3x3 matrices in the place of the X with X p = 0, they are the nonzero matrices of
the annihilator of W, and zh_3(c) of them have the rank 3. By (c) and (36) this is cap(w) at most. For slot Z use
Omega^T and c'. End of proof.

**S44 (computed: the function `refined_rules` of `words.py`, whose results for the two cases are in
`out/lp_K.out` and `out/lp_D.out`; again by `gate_proofs.py` -> `out/gate_proofs.out` with its own code; and for
case D by the check of the paper session).** With the bounds `ours` of S9 and the class 706 at 25 (S27):

| Case | Start set | W_all | Limits m_1, m_2, m_3 | cap |
|---|---|---|---|---|
| K | 5 to 32 | 9, 11, 13 to 32 | 3, 1, 2 | 9: 0, 11: 6, 13: 4, 14 to 18: 1, 19 to 32: 0 |
| D | 5 to 32 without 9 | 11, 13 to 32 | 3, 1, 2 | 11: 6, 13: 4, 14 to 17: 1, 18 to 32: 0 |

These are the caps and the fixed weights of the programs of the two cases. For case D `words.py` takes the start
set 5 to 32 and one more rule, which it calls (kernels). This document does not prove that rule. `words.py` checks
that the rule gives the table row of case D (its line CHECK).

## 7. The point of a decomposition is feasible

**S45 (proved, given the statements that it names).** Let Omega be a decomposition of <3,4,4> over F2 with 32
terms. Then Pi(Omega) is a feasible point of the program of case K. It is also a feasible point of the program of
case D.

*Proof.* The unknowns are shares and means of shares, so they are 0 or more. S38, S39, S40 and S43 with S42 and
S44 prove each row for the data of one slot of every decomposition with 32 terms. By S37 (c) each row then holds
at Pi(Omega). The fixed unknowns are 0 at Pi(Omega) by (28) and (33). These are all the rows of the two programs:
`gate_proofs.py` builds the rows from the displays (27) to (33) and compares them with the programs (section 8).
End of proof.

**What S45 rests on.**

| Part of the program | Proof | Inputs |
|---|---|---|
| `norm`, `pos1`, `flat`, `mass`, `pos2`, `dims` | S38, S40 | none: they hold for every decomposition of every length |
| `n0` | S39 | rank(<3,4,4>) >= 32, from rank(<3,3,4>) >= 28 |
| `n1` | S39, S11 | the class 709 at 28 |
| x1 | S39, S12 | rank(<3,3,4>) >= 28 |
| x3, x5 | S39, S14, S15 | S11 and S13, so the class 709 at 28; the limits of S44 with m2 = 1, so the classes 706, 707, 708 at 25, 27, 26 |
| x6 | S39, S16 | S11, S12, rank(<3,3,4>) >= 28 |
| x7 | S39, S17 | S13, so S11 and the class 709 at 28; rank(<3,2,4>) = 20 |
| `cap`, the fixed weights of the square slot | S42, S43, S44 | S5, S11, S13, S18, S19; the class table with the bounds `ours` and the class 706 at 25; the computation of the rules |
| the same, case D | the line above | and S21, with the exact rank 20 of <2,3,4> |
| one histogram for the two rectangular slots | S37 | none |
| the meaning of a class bound | section 2.4 of the analysis | lb(W) bounds the rank of T334 mod W; a step on paper gives this from the form of Tomar's statement |

The bounds `ours` contain the value 20 of the classes 594 and 602, which is the exact rank of <2,3,4> (S7). So
case K needs that value too, as a bound.

The certificate `out/cert_K_lean.txt` of S32 does not use the rows `n0`, `flat`, x1 and x3 and does not need x7.
For it the table needs no S17, no S21 and no row x1. S12 stays: S16 uses it.

**S45 and S32.** S32 says that the programs of the cases K and D have no feasible point. S45 says that a
decomposition with 32 terms gives one. Together they would give rank(<3,4,4>) >= 33 over F2. We do not state this
as a result. Each link has a written argument now, and each computed link has a gate. No person has read the
chain, and no proof assistant has checked it. The chain:

1. Tomar's class table [3] and the verified run for the classes 709, 707 and 412 [10]. A step on paper turns the
   form of Tomar's statement into a bound for the rank of T334 mod W (section 2.4 of the analysis).
2. The raises of the classes 689, 690 and 706 (S27; section 7.2 of the analysis). The verified program has them
   without a premise on paper.
3. rank(<2,3,4>) = 20 [5], [6], [13].
4. The lemmas S5 and S11 to S21 of the analysis.
5. The rules of section 6 and their computation (S42, S44).
6. The rows (S38 to S40, S43) and the transposition (S37).
7. The certificate and its checker (S32).

## 8. The gates

`gate_proofs.py` -> `out/gate_proofs.out`. It uses its own tables K_r(j) and P_d(v; m), made by a count over all
matrices and by the product of polynomials of (22). Every comparison is in integers or fractions.

**A. The formulas are the program.** The script builds the unknowns with their denominators and every row from
the displays (20) and (27) to (33), and the rows x1, x3, x5 from (24). It compares them with the program of
`rows344.py`, which the certificates are about: the keys, the denominators, the fixed unknowns, and the rows with
every coefficient and right side. It does this for the cases K and D and for the program of length 47.

**B. The rules.** The script has its own code for the rules of section 6.2, written from (34) to (36). It gives
the table of S44.

**C. The facts of the proofs on three real decompositions.** Two are those of `gate_real.py`, with 48 and 47
terms. The third is the second one with one first label split in two: the term (A, B, C) becomes (A1, B, C) and
(A + A1, B, C). It has 48 terms. The first two have the same data as their transposed images. The third has
different data in slot X and slot Z. For every test of every slot of each decomposition:
- the weight is c i or more (S35 (a));
- the tests with a disjoint support in each other slot are 2^e in number, and (e, f) meets (32) (S35 (c), (d));
- the partners of rank j are N_j(p,q) at most (mass);
- the left side of (25) is 0 or more and is a multiple of |D|, for every s and d (S36).

For a sample of tests the script also finds a basis of D. It checks the product T T' = 0 or T'' T = 0 on the
basis (S35 (b)). It counts the pairs (M, S) of S36 directly: the count times |D| is the left side of (25). For
each slot it counts the sets of labels by a direct sum over the subsets and compares with (23), for every r and
d (S34).

For each of the 225 rank-one tests Y0 = p q^T of the square slot the script makes W and W' from the labels and
finds their classes. It checks the link to the class table that the rows `cap` use (S42 (d)): the partners of Y0
in slot X, by rank, are as many as the matrices of the annihilator of W, by rank, in the table. There are
2^(9-k) - 1 partners in all. The same holds for slot Z and W'. The class of the transposed matrices of W' is the
transposed class. The inequalities (9), (11) and (12) hold with the length of the decomposition in the place
of 32.

**D. The transposition.** The script builds Omega^T, counts its data again and compares with (26). It makes
Pi(Omega) from (21) and compares it with the point that `gate_exact.py` puts into the rows. For the third
decomposition it puts the point into every row of the program of length 48, and every row holds. The first two
decompositions cannot test (26) and the mean of (21), because their slots X and Z have the same data. The third
one can.

**E. Controls.** A gate that passes must be able to fail. Each of thirteen planted faults makes its check fail:
- in A: one coefficient doubled, one denominator changed, one more fixed key, one right side changed;
- in B: the class 706 at 24, and the rules without the step of Sylvester;
- in C: a set of terms that is no decomposition, a wrong table in (23), a wrong table in (25), the labels of the
  wrong slot in the count of S36, and the projections of the first labels along a wrong vector;
- in D: the data of the transposed image without the exchange of (26), and the point without the mean of (21).

The first run of the controls found a fault of the gate itself. The two decompositions of `gate_real.py` passed
part D with and without the exchange, because their data are the same as those of their transposed images. The
third decomposition was added for that reason.

**F. The check of the paper session (2027-01-01).** The session that prepares the paper on <3,3,4> read this
document at commit 9c5876c. It derived every statement again without these proofs in view and then compared. It
found no error. Its own tests passed (`check/rows_recheck.py` -> `check/out/rows_recheck.out`):
- the two products of S35 (e) are equal for the three formats and all ranks, also for the previous slot, and a
  direct count for a small format agrees;
- (23) holds on five random sets of labels, with equal labels and a zero label: it needs no decomposition;
- (25) holds as linear algebra, on 21 random subspaces with random linear forms;
- the rules (34) to (36), as this text has them, give the table of S44 for both cases, on two sets of bounds.

Its seven remarks, and where this version has them:
1. The rules of the text are sound without the condition on words of weight 5, and S41 is no input of S42
   (section 6.2).
2. The row x5 needs m2 = 1 (S39).
3. Two rows of the table under S45 had inputs missing.
4. The rules do not use the transposed class (section 6.2).
5. The raises have no premise on paper any more (section 7).
6. Tomar's statement has another form than lb(W); a step on paper joins them (section 7, and section 2.4 of the
   analysis).
7. Why the start set begins at 5 (S42).

Both readers are sessions of one assistant.

What the gates do not show. The rows `cap`, `n1`, x1, x3, x5 and the fixed unknowns hold at length 32 only, and no
decomposition of that length is known. Their proofs rest on the lemmas of the analysis. Gate A shows that the
program has the rows that section 4 and section 6 state. It does not test the lemmas.

## 9. Files

| File | Content |
|---|---|
| `ROWS.md` | this document |
| `gate_proofs.py` | the gates of section 8 |
| `out/gate_proofs.out` | its output |

`run_cert.sh` runs the gate with the other gates of the certificate.
