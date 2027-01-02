#!/usr/bin/env python3
"""gate_proofs.py : the gates of ROWS.md, the proofs of the rows of the linear program.

  python3 -E gate_proofs.py WP_SRC TOMAR_INPUTS [--sample N]

A. The formulas are the program.  The unknowns with their denominators and every row are built here from the
   displays (20), (24) and (27) to (33) of ROWS.md, and compared with the program of rows344.py (the program of
   the certificates): keys, denominators, fixed unknowns, and the rows as a multiset, every coefficient and right
   side a fraction.  Cases: K, D, and the program of length 47.
B. The rules of section 6.2 of ROWS.md, written again from its displays (34) to (36), give the caps, the possible
   weights and the limits of the cases K and D.
C. The facts that the proofs use, for every test of every slot of three real decompositions: the two of
   gate_real.py (48 and 47 terms), and the second one with one first label split in two (48 terms).  The first
   two have the same data as their transposed images, the third one has not.  The facts: S35 (a), (c), (d); the fact of `mass`; the left side of (25) is >= 0 and a multiple of |D|;
   and (23) against a direct count of the sets of labels.  For a sample of tests (--sample, default 12 for each
   slot and side): a basis of D, the product of S35 (b), and the count of S36 made directly.  For the 225 rank-one
   tests of the square slot: the link to the class table that the rows `cap` use (S42 (d)), and (9), (11), (12).
D. The transposition: the data of the transposed decomposition against (26), and the point (21) against the
   point that gate_exact.py puts into the rows.  For the third decomposition the point is also put into every
   row of the program of length 48: this tests the mean of (21) on data that differ between the slots X and Z.

E. Controls.  A gate that passes must be able to fail.  Each of thirteen planted faults must make its check fail:
   a changed coefficient, denominator, fixed key or right side of the program; the rules with the class 706 at 24
   and without the step of Sylvester; a set of terms that is no decomposition; a wrong table in (23) and in (25);
   the labels of the wrong slot in the count of S36; the projections along a wrong vector; the data of the
   transposed decomposition without the exchange of (26); the point without the mean of (21).

The tables K_r(j) and P_d(v; m) are made here, by a count over all matrices and by a product of polynomials.  They
are not taken from the verifier of Wu and Peng.  The counting uses numpy, so the script runs with -E.  Every
comparison is in integers or in fractions.
"""
import random
import sys
import time
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np

import importlib.util
HERE = Path(__file__).resolve().parent


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


gate_exact = load(HERE / 'gate_exact.py', 'gate_exact')
gate_real = gate_exact.gate_real
rows344 = gate_exact.rows344
lib = rows344.lib

FORMATS = {'X': (3, 4, 4), 'Y': (4, 4, 3), 'Z': (4, 3, 4)}
NEXT = {'X': 'Y', 'Y': 'Z', 'Z': 'X'}
PREV = {'X': 'Z', 'Y': 'X', 'Z': 'Y'}
PAIRS9 = ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (1, 4), (4, 1), (1, 8), (8, 1))
FAULT = [None]          # a planted fault of the controls (part E); None in the gate itself

# ---------------------------------------------------------------------------------------------------------------
# own tables
# ---------------------------------------------------------------------------------------------------------------
_RT, _KR, _RANKS = {}, {}, {}


def ranks_all(p, q):
    """The rank of every matrix of M(p,q); the entry (r, s) is the bit q r + s."""
    if (p, q) not in _RANKS:
        _RANKS[p, q] = np.array([lib.rank_of(m, p, q) for m in range(1 << (p * q))], dtype=np.int64)
    return _RANKS[p, q]


def rank_table(p, q):
    """tab[r][j] = K_r(j; p,q) of S33 (a), by a count over all matrices; tab[r][0] = N_r(p,q)."""
    if (p, q) not in _RT:
        k = min(p, q)
        if k == 0:
            _RT[p, q] = [[1]]
        else:
            rk = ranks_all(p, q)
            idx = np.arange(1 << (p * q), dtype=np.int64)
            tab = [[0] * (k + 1) for _ in range(k + 1)]
            for j in range(k + 1):
                rep = sum(1 << (q * t + t) for t in range(j))
                sign = 1 - 2 * gate_real.PAR16[idx & rep].astype(np.int64)
                for r in range(k + 1):
                    tab[r][j] = int(sign[rk == r].sum())
            _RT[p, q] = tab
    return _RT[p, q]


def kraw(m, v):
    """P_d(v; m) for d = 0..m: the coefficients of (1 - z)^v (1 + z)^(m - v)."""
    if (m, v) not in _KR:
        poly = [1]
        for _ in range(v):
            poly = [x - y for x, y in zip(poly + [0], [0] + poly)]
        for _ in range(m - v):
            poly = [x + y for x, y in zip(poly + [0], [0] + poly)]
        _KR[m, v] = poly
    return _KR[m, v]


# ---------------------------------------------------------------------------------------------------------------
# A. the rows from the displays of ROWS.md
# ---------------------------------------------------------------------------------------------------------------
def state(a, b, i, w):
    return (min(a, b), max(a, b), i, w)


def build(n, caps, mult, n1, labels):
    """The keys with their denominators, the rows <=, the rows =, the fixed keys.  A row is (tag, {key: coefficient},
    right side); a row "left >= right" is stored as "-left <= -right", as the program stores it."""
    keys, ub, eq, fixed = {}, [], [], set()

    def unknown(key, den):
        assert keys.setdefault(key, den) == den, key
        return key

    def add(rows, tag, co, rhs, sign=1):
        rows.append((tag, {k: sign * v for k, v in co.items() if v}, sign * Fraction(rhs)))

    def mu(a, b, c, r, d):
        """(24): mu_P(r,d) = the constant + the sum of the coefficients times the shares."""
        tab = rank_table(a, b)
        co = {}
        for i in range(1, min(a, b) + 1):
            for w in range(c * i, n + 1):
                co[(state(a, b, i, w),)] = Fraction(tab[i][0] * tab[r][i] * kraw(n, w)[d], 2 ** (a * b))
        return co, Fraction(tab[r][0] * comb(n, d), 2 ** (a * b))

    def combine(parts):
        co, const = {}, Fraction(0)
        for factor, (c1, k1) in parts:
            for key, val in c1.items():
                co[key] = co.get(key, 0) + factor * val
            const += factor * k1
        return co, const

    for a, b, c in FORMATS.values():
        tab = rank_table(a, b)
        k = min(a, b)
        for i in range(1, k + 1):
            for w in range(c * i, n + 1):
                unknown((state(a, b, i, w),), tab[i][0])
        # (27) norm, pos1, flat, n0 and (28) n1
        for i in range(1, k + 1):
            add(eq, ('norm', a, b, i), {(state(a, b, i, w),): Fraction(1) for w in range(c * i, n + 1)}, 1)
        for r in range(k + 1):
            for d in range(n + 1):
                co, const = mu(a, b, c, r, d)
                add(ub, ('pos1', a, b, r, d), {key: val / const for key, val in co.items()}, -1, -1)
        co, const = mu(a, b, c, 0, 1)
        add(eq, ('n0', a, b), co, -const)
        co, const = combine([(r, mu(a, b, c, r, 1)) for r in range(1, k + 1)])
        add(ub, ('flat', a, b), co, a * b * c - const, -1)
        if n1 and a != b:
            co, const = mu(a, b, c, 1, 1)
            add(eq, ('n1', a, b), co, -const)
        # the rows of two slots
        for i in range(1, k + 1):
            for w in range(c * i, n + 1):
                x = state(a, b, i, w)
                xk = (x,)
                totals = []
                for shape, ker, third in (((b, c), (b - i, c), a), ((c, a), (c, a - i), b)):
                    tk = rank_table(*ker)
                    kk = min(ker)
                    gam = {}
                    for j in range(1, kk + 1):
                        for v in range(third * j, n - w + 1):
                            gam[j, v] = unknown(tuple(sorted((x, state(shape[0], shape[1], j, v)))),
                                                tab[i][0] * tk[j][0])
                    for j in range(1, kk + 1):                                     # (29) mass
                        co = {key: Fraction(1) for (jj, v), key in gam.items() if jj == j}
                        if co:
                            co[xk] = Fraction(-1)
                            add(ub, ('mass', x, shape, j), co, 0)
                    for s in range(kk + 1):                                        # (30) pos2
                        for d in range(n - w + 1):
                            den = tk[s][0] * comb(n - w, d)
                            co = {xk: Fraction(1)}
                            for (j, v), key in gam.items():
                                co[key] = Fraction(tk[j][0] * tk[s][j] * kraw(n - w, v)[d], den)
                            add(ub, ('pos2', x, shape, s, d), co, 0, -1)
                    if i == 1 and a == b == 4 and w in caps:                       # (33) cap
                        co = {key: Fraction(tk[3][0]) for (j, v), key in gam.items() if j == 3}
                        if co:
                            co[xk] = Fraction(-caps[w])
                            add(ub, ('cap', x, shape), co, 0)
                    tot = {xk: Fraction(1)}
                    tot.update({key: Fraction(tk[j][0]) for (j, v), key in gam.items()})
                    totals.append(tot)
                if i == 1 and a == b == 4 and w not in caps:                       # (33) fixed
                    fixed.add(xk)
                pairs = [(e, f) for e in range(max(0, b * c - w), c * (b - i) + 1)      # (32)
                         for f in range(max(0, c * a - w), c * (a - i) + 1) if e + f >= c * (a + b - i) - w]
                assert pairs
                for al, be in PAIRS9:                                              # (31) dims
                    rho = min(al * 2 ** e + be * 2 ** f for e, f in pairs)
                    co, _ = combine([(al, (totals[0], 0)), (be, (totals[1], 0))])
                    co[xk] = co.get(xk, 0) - rho
                    add(ub, ('dims', x, al, be), co, 0, -1)
    # (28) the rows from the labels
    if 'x1' in labels:
        co, const = mu(4, 4, 3, 1, 1)
        add(ub, ('x1',), co, 15 - const)
    if 'x2' in labels and 5 in caps:
        add(ub, ('x2',), {((4, 4, 1, 5),): Fraction(1)}, Fraction(15, 225))
    if 'x3' in labels:
        co, const = mu(3, 4, 4, 0, 2)
        add(eq, ('x3',), co, -const)
    if 'x5' in labels:
        assert mult[2] == 1                      # (28) x5 needs m2 = 1
        co, const = combine([(1, mu(3, 4, 4, 1, 2)), (-Fraction(3 * (mult[1] - 1), 2), mu(3, 4, 4, 2, 1)),
                             (-(4 if mult[3] >= 2 else 0), mu(3, 4, 4, 3, 1))])
        add(ub, ('x5',), co, -const)
    if 'x6' in labels:
        fixed |= {((3, 4, 1, w),) for w in (4, 5, 6)}
    if 'x7' in labels:
        fixed |= {((4, 4, 2, w),) for w in (6, 7)}
    return keys, ub, eq, fixed


def compare(case, prog, mine, quiet=False):
    keys, ub, eq, fixed = mine
    assert {key: den for key, den in zip(prog.keys, prog.scale)} == keys, case
    assert {prog.keys[j] for j in prog.fixed} == fixed, case
    for name, theirs, ours in (('<=', prog.ub, ub), ('=', prog.eq, eq)):
        a = Counter((tag, frozenset((prog.keys[j], v) for j, v in co.items()), rhs) for tag, co, rhs in theirs)
        b = Counter((tag, frozenset(co.items()), rhs) for tag, co, rhs in ours)
        assert a == b, (case, name, len(theirs), len(ours), list((a - b).items())[:2], list((b - a).items())[:2])
    if not quiet:
        print('   case %s: %d keys with their denominators, %d fixed keys, %d rows <= and %d rows = with %d '
              'coefficients: the rows of the displays are the rows of the program'
              % (case, len(keys), len(fixed), len(ub), len(eq), sum(len(co) for _, co, _ in ub + eq)))


# ---------------------------------------------------------------------------------------------------------------
# B. the rules of section 6.2
# ---------------------------------------------------------------------------------------------------------------
def griesmer(m, dmin, kmax):
    k, total = 0, 0
    while k < kmax and total + -(-dmin // (1 << k)) <= m:
        total += -(-dmin // (1 << k))
        k += 1
    return k


def rules(table, lb, n, start, sylvester=True):
    ws = set(start)
    while True:
        limit = [0, 0, 0, 0]
        for r, point in ((1, 706), (2, 707), (3, 708)):                           # (34)
            j = 0
            while j + 1 <= n - 4 - lb[point] + griesmer(j + 1, min(ws), 4):
                j += 1
            limit[r] = j

        def code(w, e):
            if e == 2:
                return any(x in ws and w - x in ws for x in range(1, w))
            return any(all(s in ws for s in (m0 + m1, m0 + m2, m0 + m3, m1 + m2, m1 + m3, m2 + m3))
                       for m0 in range(w + 1) for m1 in range(m0, w + 1) for m2 in range(m1, w + 1)
                       for m3 in (w - m0 - m1 - m2,) if m3 >= m2)

        adm = {}
        for w in sorted(ws):
            e = 1
            while e < 4 and 3 * (e + 1) <= w and code(w, e + 1):
                e += 1
            side = [c for c in range(710) if 1 <= table.dim[c] <= w - 3                 # (35)
                    and w <= sum(limit[r] * table.wh[c][r] for r in (1, 2, 3)) and lb[c] <= n - w - 4 + e]
            if side:
                kmin = min(table.dim[c] for c in side) if sylvester else 0
                good = [c for c in side if table.dim[c] + kmin <= w - 3]
                if good:
                    adm[w] = good
        if set(adm) == ws:
            return limit, {w: max(table.zh[c][3] for c in adm[w]) for w in adm}         # (36)
        ws = set(adm)


# ---------------------------------------------------------------------------------------------------------------
# C and D. the data of a decomposition
# ---------------------------------------------------------------------------------------------------------------
def transposed(terms):
    def tr(x, rows, cols):
        return sum(1 << (rows * s + r) for r in range(rows) for s in range(cols) if x >> (cols * r + s) & 1)
    return [(tr(c, 4, 3), tr(b, 4, 4), tr(a, 3, 4)) for a, b, c in terms]


def split_one(terms):
    """The decomposition with the first label of its first term split in two: A = A1 + A2, so one term becomes
    two terms with the second and the third label of the old one.  Its slots X and Z have different data."""
    a, b, c = terms[0]
    a1 = 1 | 1 << 5 | 1 << 10                       # E11 + E22 + E33
    assert a1 != a
    return [(a1, b, c), (a ^ a1, b, c)] + terms[1:]


class Data:
    def __init__(self, terms):
        self.terms, self.n = terms, len(terms)
        self.tests, self.mask, self.rank, self.weight, self.code = {}, {}, {}, {}, {}
        for which, slot in enumerate('XYZ'):
            a, b, c = FORMATS[slot]
            tests = np.arange(1, 1 << (a * b), dtype=np.int64)
            mask = np.zeros(len(tests), dtype=np.uint64)
            for pos, t in enumerate(terms):
                mask |= gate_real.PAR16[tests & t[which]] << np.uint64(pos)
            self.tests[slot], self.mask[slot] = tests, mask
            self.rank[slot] = ranks_all(a, b)[1:]
            self.weight[slot] = np.array([bin(int(v)).count('1') for v in mask], dtype=np.int64)
            self.code[slot] = self.rank[slot] * 64 + self.weight[slot]
        self._tab = {}

    def partners(self, p, q):
        """For each test of slot p: the numbers of its partners in slot q by (rank, weight), at 64 rank + weight."""
        if (p, q) not in self._tab:
            mp, mq, cq = self.mask[p], self.mask[q], self.code[q]
            out = np.zeros((len(mp), 320), dtype=np.int32)
            for idx in range(len(mp)):
                out[idx] = np.bincount(cq[(mq & mp[idx]) == 0], minlength=320)
            self._tab[p, q] = out
        return self._tab[p, q]

    def t(self, p):
        return Counter(zip(self.rank[p].tolist(), self.weight[p].tolist()))

    def u(self, p):
        """u_P: (i, w, j, v) -> the number of the pairs of slot p."""
        tab, out = self.partners(p, NEXT[p]), Counter()
        for code in np.unique(self.code[p]):
            row = tab[self.code[p] == code].sum(axis=0)
            for c2 in np.nonzero(row)[0]:
                out[int(code) // 64, int(code) % 64, int(c2) // 64, int(c2) % 64] = int(row[c2])
        return out


def facts(data, rng, sample):
    n = data.n
    for slot in 'XYZ':
        a, b, c = FORMATS[slot]
        k = min(a, b)
        rank, weight = data.rank[slot], data.weight[slot]
        assert (weight >= c * rank).all()                                          # S35 (a)
        # S34: the sets of labels by the rank of their sum, by a sum over the subsets
        which = 'XYZ'.index(slot)
        cnt = np.zeros((n + 1, 1 << (a * b)), dtype=np.int64)
        cnt[0, 0] = 1
        idx = np.arange(1 << (a * b), dtype=np.int64)
        for term in data.terms:
            new = cnt.copy()
            new[1:] += cnt[:-1][:, idx ^ term[which]]
            cnt = new
        rk, tab, t = ranks_all(a, b), rank_table(a, b), data.t(slot)
        for r in range(k + 1):
            direct = cnt[:, rk == r].sum(axis=1)
            for d in range(n + 1):
                length = n + 1 if FAULT[0] == 'table23' else n
                right = tab[r][0] * comb(n, d) + sum(num * tab[r][i] * kraw(length, w)[d] for (i, w), num in t.items())
                assert 2 ** (a * b) * int(direct[d]) == right, (slot, r, d)
        assert sum(r * int(cnt[1, rk == r].sum()) for r in range(k + 1)) >= a * b * c      # flat
        assert int(cnt[1, 0]) == 0                                                 # n0: no label is zero
        # the partners in the next slot and in the previous slot
        dims = {}
        for side, q in (('+', NEXT[slot]), ('-', PREV[slot])):
            tabq = data.partners(slot, q).reshape(-1, 5, 64)
            total = 1 + tabq.sum(axis=(1, 2))
            assert ((total & (total - 1)) == 0).all()                              # D is a subspace: 2^e tests
            dims[side] = np.log2(total).round().astype(np.int64)
            assert (2 ** dims[side] == total).all()
            third = FORMATS[q][2]
            for i in range(1, k + 1):
                sel = rank == i
                ker = (b - i, c) if side == '+' else (c, a - i)
                tk, kk = rank_table(*ker), min(ker)
                part = tabq[sel]
                assert (part[:, kk + 1:, :] == 0).all()                            # the ranks of the partners
                for j in range(1, kk + 1):
                    assert (part[:, j, :third * j] == 0).all()                     # their weights
                    assert (part[:, j, :].sum(axis=1) <= tk[j][0]).all()           # mass
                for w in np.unique(weight[sel]):
                    w = int(w)
                    avail = n - w
                    grp = np.unique(part[weight[sel] == w][:, :kk + 1, :avail + 1], axis=0).astype(np.int64)
                    assert (part[weight[sel] == w][:, :, avail + 1:] == 0).all()
                    if kk == 0:
                        continue
                    # the left side of (25) for every s and d, as hi 2^32 + lo
                    length = avail + 1 if FAULT[0] == 'table25' else avail
                    pm = np.array([kraw(length, v)[:avail + 1] for v in range(avail + 1)], dtype=np.int64).T   # [d, v]
                    uu = np.einsum('ujv,dv->ujd', grp[:, 1:, :], pm)
                    km = np.array([[tk[s][j] for j in range(1, kk + 1)] for s in range(kk + 1)], dtype=np.int64)
                    lo = np.einsum('sj,ujd->usd', km, uu & 0xFFFFFFFF)
                    hi = np.einsum('sj,ujd->usd', km, uu >> 32)
                    const = np.array([[tk[s][0] * comb(avail, d) for d in range(avail + 1)]
                                      for s in range(kk + 1)], dtype=np.int64)
                    lo = lo + const[None, :, :]
                    hi = hi + (lo >> 32)
                    lo = lo & 0xFFFFFFFF
                    size = 1 + grp[:, 1:, :].sum(axis=(1, 2))
                    assert (hi >= 0).all()                                         # (25): 0 or more
                    assert ((lo & (size[:, None, None] - 1)) == 0).all()           # (25): a multiple of |D|
        e, f = dims['+'], dims['-']                                                # (32)
        assert (e >= np.maximum(0, b * c - weight)).all() and (e <= c * (b - rank)).all()
        assert (f >= np.maximum(0, c * a - weight)).all() and (f <= c * (a - rank)).all()
        assert (e + f >= c * (a + b - rank) - weight).all()
        # a sample of tests: a basis of D, the product of S35 (b), and the count of S36 made directly
        for side, q in (('+', NEXT[slot]), ('-', PREV[slot])):
            qa, qb, _ = FORMATS[q]
            qwhich = 'XYZ'.index(slot if FAULT[0] == 'labels36' else q)
            for pick in rng.sample(range(len(rank)), sample):
                direct_count(data, slot, side, q, pick, (a, b, c), (qa, qb), qwhich)
    return True


def square_tests(data, table, fast, lb):
    """The 225 rank-one tests Y0 = p q^T of the square slot.  W is the span of the projections along p of the first
    labels of the support, W' the same for the third labels and q (section 6.2 of ROWS.md).  Checked for each:
    the partners of Y0 in slot X, by rank, are the matrices of the annihilator of W, by rank, as the class table
    has them (S42 (d)), and they are 2^(9-k) - 1 in number; the same for slot Z and W'; the class of the
    transposed matrices of W' is the transposed class; and (9), (11), (12) at the length of the decomposition."""
    n, terms, tr = data.n, data.terms, table.transposes()
    px = data.partners('Y', 'X').reshape(-1, 5, 64)
    pz = data.partners('Y', 'Z').reshape(-1, 5, 64)
    seen = set()

    def drop(vec, modulus, at):
        """A vector of F^4 modulo the vector `modulus`, which has a one at the coordinate `at`, without that
        coordinate."""
        if vec >> at & 1:
            vec ^= modulus
        return (vec & ((1 << at) - 1)) | (vec >> (at + 1)) << at

    for p in range(1, 16):
        for q in range(1, 16):
            y0 = sum(1 << (4 * r + s) for r in range(4) for s in range(4) if p >> r & 1 and q >> s & 1)
            idx = y0 - 1
            assert int(data.tests['Y'][idx]) == y0 and int(data.rank['Y'][idx]) == 1
            support, w = int(data.mask['Y'][idx]), int(data.weight['Y'][idx])
            inside = [pos for pos in range(n) if support >> pos & 1]
            pp = p if FAULT[0] != 'projection' else (p % 15) + 1
            tp, tq = pp.bit_length() - 1, q.bit_length() - 1
            first = [sum(drop((terms[pos][0] >> (4 * r)) & 15, pp, tp) << (3 * r) for r in range(3)) for pos in inside]
            third = []
            for pos in inside:
                cols = [sum(((terms[pos][2] >> (3 * r + s)) & 1) << r for r in range(4)) for s in range(3)]
                red = [drop(col, q, tq) for col in cols]
                third.append(sum(((red[s] >> r) & 1) << (3 * r + s) for r in range(3) for s in range(3)))
            sides = []
            for name, proj, part, label in (('X', first, px[idx], 0), ('Z', third, pz[idx], 2)):
                span = lib.span(proj)
                c = fast.class_of(span)
                k = table.dim[c]
                assert 1 + int(part.sum()) == 2 ** (9 - k), (p, q, name)
                assert [int(part[j].sum()) for j in (1, 2, 3)] == list(table.zh[c][1:4]), (p, q, name)
                assert k <= w - 3                                                   # (11)
                if name == 'Z':                                                     # the transposed matrices of W'
                    assert fast.class_of(lib.span([lib.transpose(x) for x in proj])) == tr[c]
                sides.append((c, k))
                seen.add(c)
            assert sides[0][1] + sides[1][1] <= w - 3                               # (12)
            for (c, k), other in ((sides[0], [sum(1 << (4 * r + s) for r in range(4) for s in range(4)
                                                   if p >> r & 1 and x >> s & 1) for x in range(1, 16)]),
                                  (sides[1], [sum(1 << (4 * r + s) for r in range(4) for s in range(4)
                                                   if x >> r & 1 and q >> s & 1) for x in range(1, 16)])):
                within = sum(1 for y in other if int(data.mask['Y'][y - 1]) & ~support == 0)
                e = (within + 1).bit_length() - 1
                assert 2 ** e == within + 1 and 3 * e <= w
                assert w <= n - 4 - lb[c] + e                                       # (9)
    return len(seen)


def rows_of(x, rows, cols):
    return [(x >> (cols * r)) & ((1 << cols) - 1) for r in range(rows)]


def cols_of(x, rows, cols):
    return [sum(((x >> (cols * r + s)) & 1) << r for r in range(rows)) for s in range(cols)]


def free_positions(vectors, width):
    """The positions that are no pivot of the row echelon form of these vectors: the coordinates of the kernel."""
    pivots, basis = set(), {}
    for v in vectors:
        while v:
            pos = v.bit_length() - 1
            if pos not in basis:
                basis[pos] = v
                pivots.add(pos)
                break
            v ^= basis[pos]
    return [pos for pos in range(width) if pos not in pivots]


def direct_count(data, slot, side, q, pick, fmt, qshape, qwhich):
    a, b, c = fmt
    qa, qb = qshape
    n = data.n
    t = int(data.tests[slot][pick])
    i, w = int(data.rank[slot][pick]), int(data.weight[slot][pick])
    support = int(data.mask[slot][pick])
    disjoint = data.tests[q][(data.mask[q] & data.mask[slot][pick]) == 0].tolist()
    basis, reduced = [], {}
    for v in disjoint:                                      # a basis of D
        x = v
        while x:
            pos = x.bit_length() - 1
            if pos not in reduced:
                reduced[pos] = x
                basis.append(v)
                break
            x ^= reduced[pos]
    e = len(basis)
    assert 2 ** e == len(disjoint) + 1
    if side == '+':                                         # T T' = 0: each row of T against each column of T'
        assert all(bin(r & s).count('1') % 2 == 0 for v in basis for r in rows_of(t, a, b) for s in cols_of(v, qa, qb))
        free = free_positions(rows_of(t, a, b), b)          # coordinates of the kernel of T: rows of T'
        ker = (b - i, c)
        place = [[1 << (qb * free[r] + s) for s in range(c)] for r in range(b - i)]
    else:                                                   # T'' T = 0: each row of T'' against each column of T
        assert all(bin(r & s).count('1') % 2 == 0 for v in basis for r in rows_of(v, qa, qb) for s in cols_of(t, a, b))
        free = free_positions(cols_of(t, a, b), a)          # coordinates of the left kernel of T: columns of T''
        ker = (c, a - i)
        place = [[1 << (qb * r + free[s]) for s in range(a - i)] for r in range(c)]
    assert len(free) == (b - i if side == '+' else a - i)
    p, qq = ker
    kk = min(ker)

    def functional(v):                                      # the values of <v, .> on the basis of D
        return sum((bin(v & x).count('1') & 1) << pos for pos, x in enumerate(basis))

    # the matrices M of the kernel format, by rank, as functionals on D
    fm = np.zeros(1 << (p * qq), dtype=np.int64)
    for r in range(p):
        for s in range(qq):
            bit = 1 << (qq * r + s)
            fm[bit:2 * bit] = fm[:bit] ^ functional(place[r][s])
    rkm = ranks_all(p, qq) if kk else np.zeros(1, dtype=np.int64)
    cnt_m = np.array([np.bincount(fm[rkm == s], minlength=1 << e) for s in range(kk + 1)], dtype=np.int64)
    # the sets S of d terms outside the support, as functionals on D
    outside = [pos for pos in range(n) if not support >> pos & 1]
    avail = len(outside)
    assert avail == n - w
    cnt_s = np.zeros((avail + 1, 1 << e), dtype=np.int64)
    cnt_s[0, 0] = 1
    idx = np.arange(1 << e, dtype=np.int64)
    for pos in outside:
        new = cnt_s.copy()
        new[1:] += cnt_s[:-1][:, idx ^ functional(data.terms[pos][qwhich])]
        cnt_s = new
    lo = cnt_m @ (cnt_s & 0xFFFFFFFF).T                      # [s, d]
    hi = cnt_m @ (cnt_s >> 32).T
    tk = rank_table(*ker)
    row = data.partners(slot, q)[pick].reshape(5, 64)
    for s in range(kk + 1):
        for d in range(avail + 1):
            count = int(hi[s, d]) * 2 ** 32 + int(lo[s, d])
            left = tk[s][0] * comb(avail, d) + sum(int(row[j, v]) * tk[s][j] * kraw(avail, v)[d]
                                                   for j in range(1, kk + 1) for v in range(avail + 1) if row[j, v])
            assert left == 2 ** e * count, (slot, side, pick, s, d, left, e, count)      # (25)


def point(data, keys):
    """(21): the point of the decomposition, as fractions."""
    t = {p: data.t(p) for p in 'XYZ'}
    u = {p: data.u(p) for p in 'XYZ'}
    x = {}
    for key, den in keys.items():
        if len(key) == 1:
            (p, q, i, w), = key
            other = 'X' if FAULT[0] == 'nomean' else 'Z'
            x[key] = (Fraction(t['X'][i, w] + t[other][i, w], 2 * den) if (p, q) == (3, 4)
                      else Fraction(t['Y'][i, w], den))
        else:
            (s1, s2) = key
            if s2[:2] == (4, 4):                            # a state of X or Z with a state of Y
                x[key] = Fraction(u['X'][s1[2], s1[3], s2[2], s2[3]] + u['Y'][s2[2], s2[3], s1[2], s1[3]], 2 * den)
            else:                                           # a state of Z with a state of X
                x[key] = Fraction(u['Z'][s1[2], s1[3], s2[2], s2[3]] + u['Z'][s2[2], s2[3], s1[2], s1[3]], 2 * den)
    return x


def main():
    sample = int(sys.argv[sys.argv.index('--sample') + 1]) if '--sample' in sys.argv else 12
    wp, table, wplp = rows344.setup(sys.argv[1], sys.argv[2])
    t0 = time.time()

    print('B. the rules of section 6.2 of ROWS.md, written again from its displays')
    tr = table.transposes()
    assert all(table.dim[tr[c]] == table.dim[c] and table.wh[tr[c]] == table.wh[c] and table.zh[tr[c]] == table.zh[c]
               for c in range(710))
    lb = list(table.ours)
    lb[706] = 25
    assert (lb[706], lb[707], lb[708], lb[709]) == (25, 27, 26, 28)
    own = {}
    for case, start in (('K', range(5, 33)), ('D', [w for w in range(5, 33) if w != 9])):
        limit, caps = rules(table, lb, 32, start)
        own[case] = (limit, caps)
        print('   case %s: limits %s; possible weights %s; caps %s'
              % (case, limit[1:], sorted(caps), {w: caps[w] for w in sorted(caps)}))

    print('A. the rows of the displays (20), (24), (27) to (33) of ROWS.md against the program of rows344.py')
    kept = {}
    for case in ('K', 'D'):
        prog = rows344.program(case, wp, table, wplp)
        limit, caps = own[case]
        assert caps == prog.caps and limit == list(prog.mult), (case, caps, prog.caps, limit, prog.mult)
        kept[case] = (prog, build(32, caps, limit, True, rows344.ALL_LABEL_ROWS))
        compare(case, *kept[case])
    print('   (the caps and the limits of the two programs are the ones of B)')
    progs = {}
    for length in (47, 48):
        progs[length] = rows344.program('real%d' % length, wp, table, wplp)
    mine47 = build(47, {w: 10 ** 9 for w in range(48)}, None, False, ())
    compare('real47', progs[47], mine47)
    print('   %.0f s' % (time.time() - t0))

    rng = random.Random(344)
    fast = lib.FastClasses(table)
    strassen = gate_real.with_strassen()
    for name, terms in (('the schoolbook decomposition', gate_real.schoolbook()),
                        ('the schoolbook decomposition with one block by Strassen', strassen),
                        ('the last one with one first label split in two', split_one(strassen))):
        t1 = time.time()
        n = len(terms)
        assert gate_real.is_decomposition(terms)
        data = Data(terms)
        print('C. %s, %d terms: the facts of the proofs' % (name, n))
        facts(data, rng, sample)
        print('   every test of every slot: weight >= c i; 2^e tests with a disjoint support on each side, and '
              '(e, f) meets (32); the ranks and the weights of the partners; mass; the left side of (25) is >= 0 '
              'and a multiple of |D| for every s and d')
        print('   each slot: (23) for every r and d against a sum over the subsets; flat; no zero label')
        print('   %d tests for each slot and side: a basis of D, the product of S35 (b), and the left side of '
              '(25) = |D| times the direct count, for every s and d' % sample)
        classes = square_tests(data, table, fast, lb)
        print('   the 225 rank-one tests of the square slot: their partners in slot X, by rank, are the matrices of '
              'the annihilator of W as the class table has them, 2^(9-k) tests in all; the same for slot Z and W\'; '
              '(9), (11), (12) at this length; %d classes occur' % classes)
        print('D. the transposition')
        other = Data(transposed(terms))
        assert gate_real.is_decomposition(other.terms)
        assert other.t('X') == data.t('Z') and other.t('Z') == data.t('X') and other.t('Y') == data.t('Y')
        ux, uy, uz = data.u('X'), data.u('Y'), data.u('Z')
        swap = lambda cnt: Counter({(j, v, i, w): num for (i, w, j, v), num in cnt.items()})
        assert other.u('X') == swap(uy) and other.u('Y') == swap(ux) and other.u('Z') == swap(uz)
        same = other.t('X') == data.t('X') and other.u('X') == ux and other.u('Y') == uy and other.u('Z') == uz
        keys = {key: den for key, den in zip(progs[n].keys, progs[n].scale)}
        mine, theirs = point(data, keys), gate_exact.histogram(terms, progs[n])
        assert all(mine[key] == theirs[j] for j, key in enumerate(progs[n].keys))
        assert point(other, keys) == mine
        print('   the data of the transposed decomposition are (26); the point (21) is the point that '
              'gate_exact.py puts into the rows, and it is the same for the transposed decomposition')
        print('   this decomposition and its transposed image have %s'
              % ('the same data: it is no test of the exchange of (26)' if same else
                 'DIFFERENT data: the slots X and Z differ, so the exchange of (26) and the mean of (21) are tested'))
        if not same:
            tight = 0
            for tag, co, rhs in progs[n].ub:
                left = sum(val * theirs[j] for j, val in co.items())
                assert left <= rhs, (tag, float(left), float(rhs))
                tight += left == rhs
            for tag, co, rhs in progs[n].eq:
                assert sum(val * theirs[j] for j, val in co.items()) == rhs, tag
            print('   its point satisfies every row of the program of length %d exactly: %d rows <= (%d with '
                  'equality), %d rows =' % (n, len(progs[n].ub), tight, len(progs[n].eq)))
        print('   %.0f s' % (time.time() - t1))
    assert not same                                 # the last decomposition is the one for the controls of D

    print('E. controls: each planted fault must make its check fail (the last decomposition, with 48 terms)')
    t1 = time.time()

    def must_fail(name, check, fault=None):
        FAULT[0] = fault
        try:
            check()
        except AssertionError:
            print('   %s: the check fails, as it must' % name)
        else:
            raise SystemExit('CONTROL FAILED: the check did not fail for: %s' % name)
        finally:
            FAULT[0] = None

    prog, (keys_k, ub, eq, fixed) = kept['K']
    tag, co, rhs = ub[len(ub) // 2]
    co2 = dict(co)
    first = sorted(co2)[0]
    co2[first] *= 2
    ub2 = ub[:len(ub) // 2] + [(tag, co2, rhs)] + ub[len(ub) // 2 + 1:]
    must_fail('one coefficient of the row %s doubled' % (tag,), lambda: compare('K', prog, (keys_k, ub2, eq, fixed), True))
    keys2 = dict(keys_k)
    keys2[first] += 1
    must_fail('one denominator changed', lambda: compare('K', prog, (keys2, ub, eq, fixed), True))
    free = sorted(key for key in keys_k if key not in fixed)[0]
    must_fail('one more fixed key', lambda: compare('K', prog, (keys_k, ub, eq, fixed | {free}), True))
    eq2 = [(eq[0][0], eq[0][1], eq[0][2] + 1)] + eq[1:]
    must_fail('one right side changed', lambda: compare('K', prog, (keys_k, ub, eq2, fixed), True))

    def rules_again(lb2, sylvester):
        limit, caps = rules(table, lb2, 32, range(5, 33), sylvester)
        assert caps == prog.caps and limit == list(prog.mult)

    rules_again(lb, True)
    lb24 = list(lb)
    lb24[706] = 24
    must_fail('the rules with the class 706 at 24', lambda: rules_again(lb24, True))
    must_fail('the rules without the step of Sylvester', lambda: rules_again(lb, False))

    bad = [(terms[0][0] ^ 1, terms[0][1], terms[0][2])] + terms[1:]
    assert not gate_real.is_decomposition(bad)
    must_fail('a set of terms that is no decomposition (one entry of one label changed)',
              lambda: facts(Data(bad), random.Random(1), 2))
    must_fail('(23) with the table P of the length n + 1', lambda: facts(data, random.Random(1), 2), 'table23')
    must_fail('(25) with the table P of the length n - w + 1', lambda: facts(data, random.Random(1), 2), 'table25')
    must_fail('the count of S36 with the labels of the wrong slot', lambda: facts(data, random.Random(1), 2), 'labels36')

    must_fail('the projections of the first labels along a wrong vector',
              lambda: square_tests(data, table, fast, lb), 'projection')

    def no_exchange():
        assert other.u('X') == data.u('X')

    must_fail('the data of the transposed decomposition without the exchange of (26)', no_exchange)

    def no_mean():
        mine2 = point(data, keys)
        assert all(mine2[key] == theirs[j] for j, key in enumerate(progs[n].keys))

    must_fail('the point without the mean of (21)', no_mean, 'nomean')
    print('   %.0f s' % (time.time() - t1))
    print('GATE passed: the formulas of ROWS.md are the rows of the programs, the facts of its proofs hold on the '
          'three real decompositions, and each of the thirteen planted faults makes its check fail')


if __name__ == '__main__':
    main()
