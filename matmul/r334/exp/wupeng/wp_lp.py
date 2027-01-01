#!/usr/bin/env python3
"""wp_lp.py : the relaxation of Wu and Peng for <3,4,4>, written again as a linear program.

Every assert of check_witness in their verify_rectangular_bootstrap.py (read as a module) that is about entries of
one slot or of two slots is a row here, for every state and not only for the states of one witness.  The three-slot
part of their check is left out.  So this program is WEAKER than their relaxation, never stronger: when it has no
feasible point, their relaxation has none.  When it has one, that settles nothing until the point is completed to a
witness that their own check accepts.

  python3 -E wp_lp.py WP_SRC TOMAR_INPUTS ROUTE_TXT CASE [--time SECONDS] [--dump FILE] [--elastic] [--notriple]
                      [--method highs|highs-ds|highs-ipm]

It needs numpy and scipy (linprog with HiGHS).  -E and not -I: -I also leaves out the user's site-packages, where the
two packages may be.  Run it from this folder, not from the folder of the downloaded files; run_lp.sh runs every case.

--elastic   one more variable t >= 0 by which every row <= may be violated, and t is minimized: t = 0 means feasible,
            t > 0 not feasible.  (The plain feasibility run of gate31 ended with a solver error after 69 s; this form
            gave an answer.)
--notriple  the entries of two slots for which their check asks for entries of three slots are fixed to 0, so that a
            feasible point needs no entry of three slots and is a complete witness
--dump      the feasible point, one entry a line

CASE  gate31  length 31, their constraints (limits 0,3,1,1, least weight 7, no rectangular coefficient of rank one):
              their paper proves that no decomposition exists, so the program must have NO feasible point
      gate31x as gate31, but rectangular coefficients of rank one are allowed (to see what that constraint does)
      gate32  length 32, their constraints at that length (limits 1,6,2,2, Tomar's table): their witness is a
              feasible point of the full relaxation, so the program must be FEASIBLE; the witness is also put into
              the rows, and no row may be violated
      test32  length 32 with our bounds: limits 0,6,1,2, the caps from our class bounds, and no rectangular
              coefficient of rank one (the constraint that the bound 28 adds)
      test32b as test32, with the limits 0,5,1,2

Variables: the entries of their histograms with the denominator 1: for a state (shape, rank i, weight w) of one slot
the share of the rank-i tests of that slot that have weight w; for two states the share of the pairs of tests of
those ranks with zero product that have those weights and disjoint supports.
"""
import importlib.util
import json
import re
import sys
import time
from math import comb
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def our_bounds(route):
    b = {}
    for line in Path(route).read_text().splitlines():
        f = line.split()
        if not f or f[0].startswith('#'):
            continue
        if f[0] == 'raise':
            level = int(re.search(r'_L(\d+)\.txt$', f[2]).group(1))
            b[int(f[1])] = max(b.get(int(f[1]), 0), level + 1)
        elif f[0] == 'tr':
            b[int(f[1])] = b[int(f[2])]
    b[709] = 28
    return b


def rect_caps(classes, length, mult, minimum, which, bootstrap=True, weights=None):
    """As in test_ours.py: weight of a rank-one test of the square slot -> the largest number of full-rank disjoint
    partners in one rectangular slot; a weight that is not a key is not possible."""
    while True:
        caps = {}
        for w in (weights or range(minimum, length + 1)):
            p = 1 if w < 2 * minimum else min(4, w // 3)
            good = []
            for cl in classes:
                wh, zh = cl[0], cl[1]
                d = sum(zh).bit_length() - 1
                if (cl[which] <= length - w - 4 + p and d >= 12 - w
                        and w <= sum(mult[j] * wh[j] for j in range(4))):
                    good.append((d, zh[3]))
            largest = max((d for d, _ in good), default=-100)
            keep = [n for d, n in good if d + largest >= 21 - w]
            if keep:
                caps[w] = max(keep)
        if not bootstrap or not caps or min(caps) == minimum:
            return minimum, caps
        minimum = min(caps)


class LP:
    def __init__(self):
        self.var, self.keys, self.scale = {}, [], []
        self.ub = ([], [], [], [])           # row, col, value, rhs (rows: sum <= rhs)
        self.eq = ([], [], [], [])
        self.tags_ub, self.tags_eq = [], []
        self.fixed0 = set()
        self.needs3 = {}                     # entry of two slots -> the factor 2^e - 1 of three-slot entries it needs

    def v(self, scale, *states):
        """The index of the entry for these states; scale: the number of tests (pairs) that the share 1 stands for."""
        key = tuple(sorted(states))
        if key not in self.var:
            self.var[key] = len(self.keys)
            self.keys.append(key)
            self.scale.append(scale)
        else:
            assert self.scale[self.var[key]] == scale, (key, self.scale[self.var[key]], scale)
        return self.var[key]

    def _add(self, store, tags, coefs, rhs, tag):
        r = len(store[3])
        for c, val in coefs.items():
            if val:
                store[0].append(r)
                store[1].append(c)
                store[2].append(val)
        store[3].append(rhs)
        tags.append(tag)

    def le(self, coefs, rhs, tag):
        self._add(self.ub, self.tags_ub, coefs, rhs, tag)

    def ge(self, coefs, rhs, tag):
        self._add(self.ub, self.tags_ub, {c: -val for c, val in coefs.items()}, -rhs, tag)

    def equal(self, coefs, rhs, tag):
        self._add(self.eq, self.tags_eq, coefs, rhs, tag)

    def matrices(self):
        n = len(self.keys)
        out = []
        for store in (self.ub, self.eq):
            m = len(store[3])
            out.append(csr_matrix((np.array(store[2], dtype=float), (np.array(store[0]), np.array(store[1]))),
                                  shape=(m, n)))
            out.append(np.array(store[3], dtype=float))
        return out


def build(wp, fmt, length, caps, n1_zero_rect, exact=False, support=None):
    """The rows, in the order of check_witness.  caps: weight -> cap for the rank-one tests of the square slot.
    exact: the coefficients are fractions (for the check of a point in exact arithmetic), and only the columns of
    `support` are kept; the variables get the same numbers as in the floating-point build."""
    lp = LP()
    if exact:
        from fractions import Fraction

        def q(num, den=1):
            return Fraction(num, den)
        keep = lp._add

        def add_support(store, tags, coefs, rhs, tag):
            keep(store, tags, {c: v for c, v in coefs.items() if c in support}, rhs, tag)
        lp._add = add_support
    else:
        def q(num, den=1):
            return num / den
    a0, b0, c0 = fmt
    kraw = wp.binary_character

    def st(a, b, i, w):
        return (*sorted((a, b)), i, w)

    for a, b, c in ((a0, b0, c0), (b0, c0, a0), (c0, a0, b0)):
        table = wp.rank_characters(a, b)
        k = len(table) - 1
        states = [(i, w) for i in range(1, k + 1) for w in range(c * i, length + 1)]
        one = {(i, w): lp.v(table[i][0], st(a, b, i, w)) for i, w in states}
        # the shares of one rank sum to 1
        for i in range(1, k + 1):
            lp.equal({one[i, w]: q(1) for w in range(c * i, length + 1)}, q(1), ('norm', a, b, i))
        # positive transforms of the histogram of one slot (the zero test is the constant 1 after the division)
        for ap in range(k + 1):
            for deg in range(length + 1):
                den = table[ap][0] * comb(length, deg)
                co = {}
                for i, w in states:
                    num = table[i][0] * table[ap][i] * kraw(length, deg, w)
                    if num:
                        co[one[i, w]] = q(num, den)
                lp.ge(co, q(-1), ('pos1', a, b, ap, deg))

        # the numbers of coefficients of each rank: n[ap] = (N_ap L + sum N_i K_ap(i) (L - 2w) share) / 2^(ab)
        def ncoef(ap):
            return ({one[i, w]: q(table[i][0] * table[ap][i] * (length - 2 * w), 2 ** (a * b)) for i, w in states},
                    q(table[ap][0] * length, 2 ** (a * b)))

        co, const = ncoef(0)
        lp.equal(co, -const, ('n0', a, b))
        co, const = {}, q(0)
        for ap in range(1, k + 1):
            c1, k1 = ncoef(ap)
            for idx, val in c1.items():
                co[idx] = co.get(idx, q(0)) + ap * val
            const += ap * k1
        lp.ge(co, a * b * c - const, ('flat', a, b))
        if n1_zero_rect and a != b:
            co, const = ncoef(1)
            lp.equal(co, -const, ('n1', a, b))

        # one test fixed: the disjoint tests of the two other slots
        for i, w in states:
            x = st(a, b, i, w)
            xi = one[i, w]
            avail = length - w
            totals = []
            for full, ker, cost in (((b, c), (b - i, c), a), ((c, a), (c, a - i), b)):
                tk = wp.rank_characters(*ker)
                kk = len(tk) - 1
                partners = [(j, v, lp.v(table[i][0] * tk[j][0], x, st(full[0], full[1], j, v)))
                            for j in range(1, kk + 1) for v in range(cost * j, avail + 1)]
                if full == (b, c):
                    # their check asks, for a pair with the next slot, for entries of three slots with the total
                    # pair * 2^e, e = c a + i j - w - v, where the pair itself counts once
                    for j, v, p in partners:
                        e = c * a + i * j - w - v
                        if e > 0:
                            lp.needs3[p] = max(lp.needs3.get(p, 0), (1 << e) - 1)
                for j in range(1, kk + 1):
                    co = {p: q(1) for jj, v, p in partners if jj == j}
                    if co:
                        co[xi] = q(-1)
                        lp.le(co, q(0), ('mass', x, full, j))
                for app in range(kk + 1):
                    for deg in range(avail + 1):
                        den = tk[app][0] * comb(avail, deg)
                        co = {xi: q(1)}
                        for j, v, p in partners:
                            num = tk[j][0] * tk[app][j] * kraw(avail, deg, v)
                            if num:
                                co[p] = q(num, den)
                        lp.ge(co, q(0), ('pos2', x, full, app, deg))
                tot = {xi: q(1)}
                for j, v, p in partners:
                    tot[p] = q(tk[j][0])
                totals.append(tot)
                if i == 1 and a == b == 4 and kk >= 3:
                    if w in caps:
                        co = {p: q(tk[3][0]) for j, v, p in partners if j == 3}
                        if co:
                            co[xi] = q(-caps[w])
                            lp.le(co, q(0), ('cap', x, full))
            if i == 1 and a == b == 4 and w not in caps:
                lp.fixed0.add(xi)
            ranges = [range(max(0, c * width - w), c * (width - i) + 1) for width in (b, a)]
            dims = [(e, f) for e in ranges[0] for f in ranges[1] if e + f >= c * (a + b - i) - w]
            assert dims, (x,)
            for alpha, beta in ((1, 0), (0, 1), (1, 1), (1, 2), (2, 1), (1, 4), (4, 1), (1, 8), (8, 1)):
                required = min(alpha * (1 << e) + beta * (1 << f) for e, f in dims)
                co = {}
                for mult, tot in ((alpha, totals[0]), (beta, totals[1])):
                    for idx, val in tot.items():
                        co[idx] = co.get(idx, q(0)) + mult * val
                co[xi] = co.get(xi, q(0)) - required
                lp.ge(co, q(0), ('dims', x, alpha, beta))
    return lp


def scaled(lp):
    """Columns in numbers of tests and pairs, rows divided by their largest coefficient."""
    a_ub, b_ub, a_eq, b_eq = lp.matrices()
    col = 1.0 / np.array(lp.scale, dtype=float)
    out = []
    for mat, rhs in ((a_ub, b_ub), (a_eq, b_eq)):
        m = mat.multiply(col[None, :]).tocsr()
        big = np.maximum(abs(m).max(axis=1).toarray().ravel(), 1e-300)
        out.append(csr_matrix(m.multiply(1.0 / big[:, None])))
        out.append(rhs / big)
    return out, col


def witness_vector(lp, case):
    """Their witness as a point of this program (entries of one and two slots)."""
    scale = int(case['denominator'])
    x = np.zeros(len(lp.keys))
    unknown = []
    for rec in case['entries']:
        key = tuple(sorted(tuple(s) for s in rec[:-1]))
        if len(key) > 2:
            continue
        if len(key) == 1 and key[0][2] == 0:
            assert int(rec[-1]) == scale            # the zero test
            continue
        if key in lp.var:
            x[lp.var[key]] = int(rec[-1]) / scale
        else:
            unknown.append(key)
    return x, unknown


def main():
    src, inputs, route = (Path(a) for a in sys.argv[1:4])
    case = sys.argv[4]
    tlimit = float(sys.argv[sys.argv.index('--time') + 1]) if '--time' in sys.argv else 600.0
    dump = sys.argv[sys.argv.index('--dump') + 1] if '--dump' in sys.argv else None
    wp = load(src / 'verify_rectangular_bootstrap.py', 'wp')
    classes = wp.load_classes(inputs)
    ours = our_bounds(route)
    cl_ours = [(wh, zh, max(base, ours.get(i, 0)), max(strong, ours.get(i, 0)))
               for i, (wh, zh, base, strong) in enumerate(classes)]
    fmt = (3, 4, 4)
    if case in ('gate31', 'gate31x'):
        length, n1 = 31, case == 'gate31'       # gate31x: the same without the constraint on the rank-one coefficients
        _, caps = rect_caps(classes, 31, (0, 3, 1, 1), 7, 2, bootstrap=False, weights=range(7, 32))
    elif case == 'gate32':
        length, n1 = 32, False
        _, caps = rect_caps(classes, 32, (1, 6, 2, 2), 5, 3)
    elif case in ('test32', 'test32b'):
        length, n1 = 32, True
        _, caps = rect_caps(cl_ours, 32, (0, 6, 1, 2) if case == 'test32' else (0, 5, 1, 2), 5, 3)
    else:
        raise SystemExit('unknown case ' + case)
    print('case %s: length %d, no rectangular coefficient of rank one: %s' % (case, length, n1))
    print('caps of the rank-one tests of the square slot:', caps)
    t0 = time.time()
    lp = build(wp, fmt, length, caps, n1)
    (a_ub, b_ub, a_eq, b_eq), col = scaled(lp)
    print('variables %d (one slot %d, two slots %d), rows <= %d, rows = %d, nonzeros %d; built in %.1f s'
          % (len(lp.keys), sum(len(k) == 1 for k in lp.keys), sum(len(k) == 2 for k in lp.keys),
             a_ub.shape[0], a_eq.shape[0], a_ub.nnz + a_eq.nnz, time.time() - t0))
    print('entries of two slots that need entries of three slots in their check: %d' % len(lp.needs3))
    if '--notriple' in sys.argv:
        lp.fixed0 |= set(lp.needs3)
        print('   --notriple: these entries are fixed to 0, so a feasible point needs no entry of three slots')
    ub = np.array([0.0 if j in lp.fixed0 else np.inf for j in range(len(lp.keys))])

    if case == 'gate32':
        cases = json.loads((src / 'disjoint-relaxation-witnesses.json').read_text())
        wit = next(c for c in cases if tuple(c['format']) == fmt and c['length'] == length)
        x, unknown = witness_vector(lp, wit)
        y = x / col                                   # the point in the scaled columns
        v_ub = a_ub @ y - b_ub
        v_eq = a_eq @ y - b_eq
        print('their witness in the rows: entries not among the variables %d; largest violation of a row <= %.3e, '
              'of a row = %.3e; on a variable that is fixed to 0: %.3e'
              % (len(unknown), v_ub.max(), abs(v_eq).max(), max([x[j] for j in lp.fixed0], default=0.0)))
        worst = np.argsort(-v_ub)[:3]
        print('   the rows nearest to violation:', [(lp.tags_ub[r], float(v_ub[r])) for r in worst])

    method = sys.argv[sys.argv.index('--method') + 1] if '--method' in sys.argv else 'highs'
    if '--elastic' in sys.argv:
        # one more variable t >= 0: every row <= may be violated by t (in the scaled rows); minimize t.
        # t = 0: feasible.  t > 0: not feasible, and t says by how much.
        from scipy.sparse import hstack
        n = len(lp.keys)
        a_ub_e = hstack([a_ub, csr_matrix(-np.ones((a_ub.shape[0], 1)))]).tocsr()
        a_eq_e = hstack([a_eq, csr_matrix((a_eq.shape[0], 1))]).tocsr()
        obj = np.zeros(n + 1)
        obj[n] = 1.0
        t0 = time.time()
        res = linprog(obj, A_ub=a_ub_e, b_ub=b_ub, A_eq=a_eq_e, b_eq=b_eq,
                      bounds=list(zip(np.zeros(n + 1), list(ub) + [np.inf])), method=method,
                      options={'time_limit': tlimit, 'presolve': True})
        print('HiGHS (%s, elastic): status %d (%s) in %.1f s' % (method, res.status, res.message.strip()[:120],
                                                                   time.time() - t0))
        if res.status == 0:
            tval = res.x[n]
            print('   least common violation t = %.6e; rows = violated by at most %.3e'
                  % (tval, abs(a_eq @ res.x[:n] - b_eq).max()))
            print('RESULT %s: %s' % (case, 'FEASIBLE (t = 0 within 1e-7)' if tval < 1e-7 else 'NOT FEASIBLE (t > 0)'))
            if tval >= 1e-7 and hasattr(res, 'ineqlin'):
                y = -res.ineqlin.marginals                      # multipliers of the rows <=, they sum to 1
                tight = np.argsort(-y)[:12]
                print('   multipliers: sum %.6f, rows with a multiplier above 1e-9: %d' % (y.sum(), (y > 1e-9).sum()))
                print('   the rows with the largest multipliers:', [(lp.tags_ub[r], round(float(y[r]), 5)) for r in tight])
        else:
            print('RESULT %s: NO ANSWER' % case)
        return
    t0 = time.time()
    res = linprog(np.zeros(len(lp.keys)), A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq,
                  bounds=list(zip(np.zeros(len(lp.keys)), ub)), method=method,
                  options={'time_limit': tlimit, 'presolve': True})
    print('HiGHS (%s): status %d (%s) in %.1f s' % (method, res.status, res.message.strip()[:120], time.time() - t0))
    print('RESULT %s: %s' % (case, {0: 'FEASIBLE', 2: 'NOT FEASIBLE'}.get(res.status, 'NO ANSWER')))
    if res.status == 0:
        x = res.x * col
        print('   largest violation of a row <= %.3e, of a row = %.3e'
              % ((a_ub @ res.x - b_ub).max(), abs(a_eq @ res.x - b_eq).max()))
        if dump:
            with open(dump, 'w') as f:
                for key, val in sorted(zip(lp.keys, x)):
                    if val > 1e-12:
                        f.write('%r %.12g\n' % (key, val))
            print('   wrote', dump)


if __name__ == '__main__':
    main()
