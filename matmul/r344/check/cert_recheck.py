#!/usr/bin/env python3
"""cert_recheck.py : an independent check of a certificate of ../out (a check of S32 of ../ANALYSIS.md, written on
2027-01-01 by the session that prepares the paper on <3,3,4>).

  python3 -I cert_recheck.py CERTIFICATE --caps 11:6,13:4,14:1,15:1,16:1,17:1,18-32:0 --limits 3,1,2
                             [--length 32] [--no-x6] [--no-x7]

It shares no code with the scripts of the folder above, with the linear program of the main session
(matmul/r334/exp/wupeng/wp_lp.py) or with the verifier of Wu and Peng.  It builds every row again from the
statements below, with its own rank function, its own character sums (by brute force over all matrices of a shape)
and its own Krawtchouk sums, all as fractions.  It keeps the ORDER of the rows of wp_lp.py, because a certificate
names a row by its number; for every row that the certificate uses it compares its own tag with the tag in the file.
Then it tests the three conditions:
  (a) the multiplier of a row <= is not negative;
  (b) the combined row has a coefficient >= 0 on every unknown that is not fixed to 0;
  (c) the combined right side is negative.

The unknowns (length L, format <3,4,4>; the two rectangular slots share their unknowns, which is right for the mean
of a decomposition and its transpose):
  s(shape, i, w)    the share of the tests of rank i of a slot that have weight w
  p(state, state)   the pairs of a test x (rank i, weight w) and a test y of another slot (rank j, weight v) with
                    x y = 0 and disjoint supports, divided by (number of tests of rank i) * (number of matrices of
                    rank j in the kernel shape of x)
The rows, for a slot of shape a x b with third dimension c (N_r = number of a x b matrices of rank r, chi_r(i) = the
sum of (-1)^<A,X> over the A of rank r for an X of rank i, K_d(n, w) = Krawtchouk):
  norm   the shares of one rank sum to 1
  pos1   the number of sets of d coefficients whose sum has rank r is >= 0:
         N_r C(L,d) + sum_{i,w} N_i chi_r(i) K_d(L,w) s(i,w) >= 0, divided by N_r C(L,d)
  n0     no coefficient is zero;   n1   no coefficient of a rectangular slot has rank one
  flat   the ranks of the coefficients of a slot sum to a b c at least
  mass   for a test x and a rank j: the partners of rank j are at most all matrices of rank j of the kernel shape
  pos2   for a test x: the disjoint partners form a subspace D of the kernel, and for every rank r and degree d the
         sum over y in D of chi_r(y) K_d(L - w, weight(y)) is >= 0
  cap    a rank-one test of the square slot of weight w has at most cap(w) disjoint partners of rank 3 in a
         rectangular slot
  dims   the dimensions e, f of the two spaces of disjoint partners: e >= c b - w, f >= c a - w, e <= c (b - i),
         f <= c (a - i), e + f >= c (a + b - i) - w (Sylvester); so alpha 2^e + beta 2^f >= the least such value
  x1     at most 15 coefficients of rank one in the square slot
  x3     no two equal coefficients in a rectangular slot
  x5     pairs of coefficients of a rectangular slot with a sum of rank one: at most 3 (m1 - 1) / 2 for each
         coefficient of rank 2 and 4 (0 if m3 = 1) for each of rank 3
Fixed to 0: s(4x4, 1, w) for a weight w that has no cap; with x6: s(3x4, 1, w) for w = 4, 5, 6; with x7:
s(4x4, 2, w) for w = 6, 7.
"""
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path


def mat_rank(bits, n, m):
    rows = [(bits >> (m * r)) & ((1 << m) - 1) for r in range(n)]
    rank = 0
    for col in range(m):
        piv = next((r for r in range(rank, n) if rows[r] >> col & 1), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(n):
            if r != rank and rows[r] >> col & 1:
                rows[r] ^= rows[rank]
        rank += 1
    return rank


@lru_cache(maxsize=None)
def chars(n, m):
    """t[r][i] = the sum of (-1)^<A,X_i> over the n x m matrices A of rank r, X_i = i ones on the diagonal."""
    k = min(n, m)
    diag = [sum(1 << (m * t + t) for t in range(i)) for i in range(k + 1)]
    t = [[0] * (k + 1) for _ in range(k + 1)]
    for bits in range(1 << (n * m)):
        r = mat_rank(bits, n, m)
        for i in range(k + 1):
            t[r][i] += -1 if bin(bits & diag[i]).count('1') & 1 else 1
    return t


@lru_cache(maxsize=None)
def kraw(n, d, w):
    return sum((-1) ** t * comb(w, t) * comb(n - w, d - t) for t in range(max(0, d + w - n), min(w, d) + 1))


def state(a, b, i, w):
    lo, hi = (a, b) if a <= b else (b, a)
    return (lo, hi, i, w)


class Rows:
    def __init__(self):
        self.ub, self.eq, self.fixed = [], [], set()

    def le(self, co, rhs, tag):
        self.ub.append((tag, {k: v for k, v in co.items() if v}, Fraction(rhs)))

    def ge(self, co, rhs, tag):
        self.ub.append((tag, {k: -v for k, v in co.items() if v}, -Fraction(rhs)))

    def equal(self, co, rhs, tag):
        self.eq.append((tag, {k: v for k, v in co.items() if v}, Fraction(rhs)))


def moment(a, b, c, rank, deg, length):
    """The number of sets of deg coefficients of the a x b slot whose sum has this rank: ({unknown: coef}, const)."""
    t = chars(a, b)
    co = {}
    for i in range(1, len(t)):
        for w in range(c * i, length + 1):
            num = t[i][0] * t[rank][i] * kraw(length, deg, w)
            if num:
                co[(state(a, b, i, w),)] = Fraction(num, 2 ** (a * b))
    return co, Fraction(t[rank][0] * comb(length, deg), 2 ** (a * b))


def build(length, caps, limits, x6, x7):
    R = Rows()
    F = Fraction
    for a, b, c in ((3, 4, 4), (4, 4, 3), (4, 3, 4)):
        t = chars(a, b)
        k = len(t) - 1
        states = [(i, w) for i in range(1, k + 1) for w in range(c * i, length + 1)]
        one = {(i, w): (state(a, b, i, w),) for i, w in states}
        for i in range(1, k + 1):
            R.equal({one[i, w]: F(1) for w in range(c * i, length + 1)}, 1, ('norm', a, b, i))
        for r in range(k + 1):
            for d in range(length + 1):
                den = t[r][0] * comb(length, d)
                co = {}
                for i, w in states:
                    num = t[i][0] * t[r][i] * kraw(length, d, w)
                    if num:
                        co[one[i, w]] = F(num, den)
                R.ge(co, -1, ('pos1', a, b, r, d))

        def ncoef(r):                 # the number of coefficients of rank r = const + sum
            return ({one[i, w]: F(t[i][0] * t[r][i] * (length - 2 * w), 2 ** (a * b)) for i, w in states},
                    F(t[r][0] * length, 2 ** (a * b)))

        co, const = ncoef(0)
        R.equal(co, -const, ('n0', a, b))
        co, const = {}, F(0)
        for r in range(1, k + 1):
            c1, k1 = ncoef(r)
            for key, val in c1.items():
                co[key] = co.get(key, F(0)) + r * val
            const += r * k1
        R.ge(co, a * b * c - const, ('flat', a, b))
        if a != b:
            co, const = ncoef(1)
            R.equal(co, -const, ('n1', a, b))
        for i, w in states:
            x = state(a, b, i, w)
            xi = one[i, w]
            avail = length - w
            totals = []
            for full, ker, cost in (((b, c), (b - i, c), a), ((c, a), (c, a - i), b)):
                tk = chars(*ker)
                kk = len(tk) - 1
                partners = [(j, v, tuple(sorted((x, state(full[0], full[1], j, v)))))
                            for j in range(1, kk + 1) for v in range(cost * j, avail + 1)]
                for j in range(1, kk + 1):
                    co = {p: F(1) for jj, v, p in partners if jj == j}
                    if co:
                        co[xi] = F(-1)
                        R.le(co, 0, ('mass', x, full, j))
                for r in range(kk + 1):
                    for d in range(avail + 1):
                        den = tk[r][0] * comb(avail, d)
                        co = {xi: F(1)}
                        for j, v, p in partners:
                            num = tk[j][0] * tk[r][j] * kraw(avail, d, v)
                            if num:
                                co[p] = F(num, den)
                        R.ge(co, 0, ('pos2', x, full, r, d))
                tot = {xi: F(1)}
                for j, v, p in partners:
                    tot[p] = F(tk[j][0])
                totals.append(tot)
                if i == 1 and a == b == 4 and kk >= 3 and w in caps:
                    co = {p: F(tk[3][0]) for j, v, p in partners if j == 3}
                    if co:
                        co[xi] = F(-caps[w])
                        R.le(co, 0, ('cap', x, full))
            if i == 1 and a == b == 4 and w not in caps:
                R.fixed.add(xi)
            e_range = range(max(0, c * b - w), c * (b - i) + 1)
            f_range = range(max(0, c * a - w), c * (a - i) + 1)
            dims = [(e, f) for e in e_range for f in f_range if e + f >= c * (a + b - i) - w]
            assert dims, x
            for alpha, beta in ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (1, 4), (4, 1), (1, 8), (8, 1)):
                need = min(alpha * (1 << e) + beta * (1 << f) for e, f in dims)
                co = {}
                for mult, tot in ((alpha, totals[0]), (beta, totals[1])):
                    for key, val in tot.items():
                        co[key] = co.get(key, F(0)) + mult * val
                co[xi] = co.get(xi, F(0)) - need
                R.ge(co, 0, ('dims', x, alpha, beta))
    # the rows from the labels
    m1, m2, m3 = limits
    co, const = moment(4, 4, 3, 1, 1, length)
    R.le(co, 15 - const, ('x1',))
    if 5 in caps:
        R.le({(state(4, 4, 1, 5),): F(1)}, F(15, 225), ('x2',))
    co, const = moment(3, 4, 4, 0, 2, length)
    R.equal(co, -const, ('x3',))
    co, const = moment(3, 4, 4, 1, 2, length)
    for r, per in ((2, F(3 * (m1 - 1), 2)), (3, F(4 if m3 >= 2 else 0))):
        c2, k2 = moment(3, 4, 4, r, 1, length)
        for key, val in c2.items():
            co[key] = co.get(key, F(0)) - per * val
        const -= per * k2
    R.le(co, -const, ('x5',))
    if x6:
        R.fixed |= {(state(3, 4, 1, w),) for w in (4, 5, 6)}
    if x7:
        R.fixed |= {(state(4, 4, 2, w),) for w in (6, 7)}
    return R


def parse_caps(text):
    caps = {}
    for item in text.split(','):
        ws, v = item.split(':')
        lo, _, hi = ws.partition('-')
        for w in range(int(lo), int(hi or lo) + 1):
            caps[w] = int(v)
    return caps


def main():
    path = Path(sys.argv[1])
    arg = lambda name, default=None: sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default
    length = int(arg('--length', '32'))
    caps = parse_caps(arg('--caps'))
    limits = tuple(int(v) for v in arg('--limits').split(','))
    R = build(length, caps, limits, '--no-x6' not in sys.argv, '--no-x7' not in sys.argv)
    unknowns = set()
    for tag, co, rhs in R.ub + R.eq:
        unknowns |= set(co)
    print('my program: length %d, %d rows <=, %d rows =, %d unknowns, %d of them fixed to 0'
          % (length, len(R.ub), len(R.eq), len(unknowns), len(R.fixed & unknowns)))
    combined, beta, seen, kinds = {}, Fraction(0), set(), {}
    lines = [l for l in path.read_text().splitlines() if l and not l.startswith('#')]
    for line in lines:
        store, idx, mult, tag = line.split(' ', 3)
        idx, mult = int(idx), Fraction(mult)
        assert (store, idx) not in seen, 'a row occurs twice'
        seen.add((store, idx))
        rows = R.ub if store == 'ub' else R.eq
        assert 0 <= idx < len(rows), 'no such row'
        if repr(rows[idx][0]) != tag:
            print('RESULT: REJECTED: the row %s %d is %r here, and %s in the file' % (store, idx, rows[idx][0], tag))
            sys.exit(1)
        if store == 'ub' and mult < 0:
            print('RESULT: REJECTED: (a) fails at the row ub %d' % idx)
            sys.exit(1)
        for key, val in rows[idx][1].items():
            combined[key] = combined.get(key, Fraction(0)) + mult * val
        beta += mult * rows[idx][2]
        kinds[rows[idx][0][0]] = kinds.get(rows[idx][0][0], 0) + 1
    bad = [key for key, v in combined.items() if v < 0 and key not in R.fixed]
    print('certificate %s: %d rows; by kind %s' % (path.name, len(lines), dict(sorted(kinds.items()))))
    if bad:
        worst = min(bad, key=lambda key: combined[key])
        print('RESULT: REJECTED: (b) fails at %d unknowns, the least coefficient is %.3e at %s'
              % (len(bad), float(combined[worst]), worst))
        sys.exit(1)
    if beta >= 0:
        print('RESULT: REJECTED: (c) fails, the right side is %.6e' % float(beta))
        sys.exit(1)
    used_fixed = sorted(key for key in R.fixed if combined.get(key, 0) < 0)
    print('(a) holds; (b) holds on the %d unknowns that occur and are not fixed (%d with the coefficient 0); '
          '(c) the right side is about %.6e' % (sum(1 for key in combined if key not in R.fixed),
                                               sum(1 for key, v in combined.items() if key not in R.fixed and v == 0),
                                               float(beta)))
    print('fixed unknowns with a negative coefficient: %s' % [key[0] for key in used_fixed])
    print('RESULT: the certificate HOLDS on my rows: no feasible point')


if __name__ == '__main__':
    main()
