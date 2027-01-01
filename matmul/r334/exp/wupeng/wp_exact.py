#!/usr/bin/env python3
"""wp_exact.py : a witness in exact arithmetic for <3,4,4> at length 32 with the constraints of our bounds.

  python3 -E wp_exact.py WP_SRC TOMAR_INPUTS ROUTE_TXT WP_MOD_PY OUT_JSON [--mult 0,6,1,2] [--seed N]

Steps:
1. the program of wp_lp.py for length 32 with our bounds (caps from our class bounds with the given limits, no
   rectangular coefficient of rank one) and with no entry that needs three slots; a vertex from HiGHS (simplex);
2. the same vertex in exact rational arithmetic: the entries that are zero stay zero, and the rows that hold with
   equality at the vertex are solved as equations over the fractions;
3. checks in exact arithmetic: every row of the program; then the point, written as a witness in the format of Wu
   and Peng, goes through THEIR check_witness (the copy with the limits as a variable) with our class bounds; then
   the numbers of coefficients of rank one in the rectangular slots, which must be exactly 0.
A witness that passes shows that their relaxation, with the constraint that the bound 28 adds, cannot exclude
length 32.  It is not a decomposition and proves nothing about the rank.
"""
import json
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog

import wp_lp
import test_ours


def solve_exact(eqs, cols):
    """Gauss-Jordan over the fractions.  eqs: list of (dict col -> Fraction, rhs).  Returns (solution dict or None,
    rank, inconsistent equation numbers)."""
    piv = {}                                  # pivot col -> (row dict, rhs)
    bad = []
    for n, (co, rhs) in enumerate(eqs):
        co = dict(co)
        for pc, (prow, prhs) in piv.items():
            f = co.get(pc)
            if f:
                for c, v in prow.items():
                    nv = co.get(c, 0) - f * v
                    if nv:
                        co[c] = nv
                    else:
                        co.pop(c, None)
                rhs -= f * prhs
        if not co:
            if rhs != 0:
                bad.append(n)
            continue
        pc = max(co, key=lambda c: abs(co[c]))
        f = co[pc]
        co = {c: v / f for c, v in co.items()}
        rhs = rhs / f
        for qc, (qrow, qrhs) in list(piv.items()):
            g = qrow.get(pc)
            if g:
                for c, v in co.items():
                    nv = qrow.get(c, 0) - g * v
                    if nv:
                        qrow[c] = nv
                    else:
                        qrow.pop(c, None)
                piv[qc] = (qrow, qrhs - g * rhs)
        piv[pc] = (co, rhs)
    free = [c for c in cols if c not in piv]
    return piv, free, bad


def main():
    src, inputs, route, modpath, out = (Path(a) for a in sys.argv[1:6])
    mult = tuple(int(s) for s in sys.argv[sys.argv.index('--mult') + 1].split(',')) if '--mult' in sys.argv else (0, 6, 1, 2)
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 0
    wp = wp_lp.load(src / 'verify_rectangular_bootstrap.py', 'wp')
    wpm = wp_lp.load(modpath, 'wpm')
    classes = wp.load_classes(inputs)
    ours = wp_lp.our_bounds(route)
    cl_ours = [(wh, zh, max(base, ours.get(i, 0)), max(strong, ours.get(i, 0)))
               for i, (wh, zh, base, strong) in enumerate(classes)]
    fmt, length = (3, 4, 4), 32
    _, caps = wp_lp.rect_caps(cl_ours, length, mult, 5, 3)
    print('length %d, limits %s, caps %s' % (length, mult, caps))

    # 1. a vertex in floating point
    lp = wp_lp.build(wp, fmt, length, caps, True)
    lp.fixed0 |= set(lp.needs3)
    (a_ub, b_ub, a_eq, b_eq), col = wp_lp.scaled(lp)
    n = len(lp.keys)
    ub = [0.0 if j in lp.fixed0 else None for j in range(n)]
    rng = np.random.default_rng(seed)
    obj = rng.random(n) if seed else np.zeros(n)          # a random objective picks another vertex
    res = linprog(obj, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=[(0.0, u) for u in ub],
                  method='highs-ds', options={'time_limit': 600.0, 'presolve': True})
    print('HiGHS (dual simplex): status %d (%s)' % (res.status, res.message.strip()[:100]))
    if res.status != 0:
        raise SystemExit('no vertex')
    xs = res.x
    support = sorted(j for j in range(n) if xs[j] > 1e-7)
    slack = b_ub - a_ub @ xs
    print('vertex: %d entries above 1e-7 (one slot %d, two slots %d); least slack %.2e'
          % (len(support), sum(len(lp.keys[j]) == 1 for j in support), sum(len(lp.keys[j]) == 2 for j in support),
             slack.min()))

    # 2. the vertex in exact arithmetic
    sup = set(support)
    lx = wp_lp.build(wp, fmt, length, caps, True, exact=True, support=sup)
    assert lx.keys == lp.keys and len(lx.ub[3]) == len(lp.ub[3]) and len(lx.eq[3]) == len(lp.eq[3])

    def rows_of(store):
        rows = [dict() for _ in store[3]]
        for r, c, v in zip(store[0], store[1], store[2]):
            rows[r][c] = rows[r].get(c, 0) + v
        return rows

    ub_rows, eq_rows = rows_of(lx.ub), rows_of(lx.eq)
    active = [r for r in range(len(ub_rows)) if ub_rows[r] and slack[r] < 1e-7]
    print('rows = %d; rows <= with an entry of the vertex %d, of them active in floating point %d'
          % (len(eq_rows), sum(1 for r in ub_rows if r), len(active)))
    # choose independent rows in floating point (pivoted QR), equations first
    cand = [('eq', r) for r in range(len(eq_rows)) if eq_rows[r]] + [('ub', r) for r in active]
    pos = {c: k for k, c in enumerate(support)}
    mat = np.zeros((len(cand), len(support)))
    for k, (kind, r) in enumerate(cand):
        row = eq_rows[r] if kind == 'eq' else ub_rows[r]
        big = max(abs(float(v)) for v in row.values())
        for c, v in row.items():
            mat[k, pos[c]] = float(v) / big
    neq = sum(1 for kind, _ in cand if kind == 'eq')
    _, rr, perm = qr(mat.T, mode='economic', pivoting=True)
    diag = abs(np.diag(rr))
    rank = int((diag > 1e-9 * diag[0]).sum())
    chosen = sorted(perm[:rank], key=lambda k: (cand[k][0] != 'eq', k))
    print('floating-point rank of the active rows %d of %d unknowns; equations among the candidates %d'
          % (rank, len(support), neq))
    eqs = []
    for k in list(range(neq)) + [k for k in chosen if k >= neq]:
        kind, r = cand[k]
        eqs.append((eq_rows[r], lx.eq[3][r]) if kind == 'eq' else (ub_rows[r], lx.ub[3][r]))
    piv, free, bad = solve_exact(eqs, support)
    print('exact elimination: pivots %d, free entries %d, equations without a solution %d' % (len(piv), len(free), len(bad)))
    if bad:
        raise SystemExit('the chosen rows have no common point in exact arithmetic')
    x = {}
    for c in free:                                        # an entry that the active rows leave free: its rounded value
        x[c] = Fraction(float(xs[c] * col[c])).limit_denominator(10 ** 9)
    for pc, (prow, prhs) in piv.items():
        x[pc] = prhs - sum(v * x[c] for c, v in prow.items() if c != pc)
    neg = [c for c in support if x[c] <= 0]
    print('exact point: entries <= 0: %d; largest change from the floating-point vertex %.2e'
          % (len(neg), max(abs(float(x[c]) - xs[c] * col[c]) for c in support)))

    # 3a. every row of the program in exact arithmetic
    viol_eq = [r for r in range(len(eq_rows)) if sum(v * x[c] for c, v in eq_rows[r].items()) != lx.eq[3][r]]
    viol_ub = [(r, sum(v * x[c] for c, v in ub_rows[r].items()) - lx.ub[3][r]) for r in range(len(ub_rows))]
    viol_ub = [(r, d) for r, d in viol_ub if d > 0]
    print('exact check of the program: rows = violated %d of %d, rows <= violated %d of %d'
          % (len(viol_eq), len(eq_rows), len(viol_ub), len(ub_rows)))
    for r, d in viol_ub[:5]:
        print('   violated:', lx.tags_ub[r], float(d))
    if neg or viol_eq or viol_ub:
        raise SystemExit('the exact point is not feasible: try another --seed')

    # 3b. the witness in their format, through their own check
    den = 1
    for c in support:
        den = den * x[c].denominator // gcd(den, x[c].denominator)
    entries = [[[3, 4, 0, 0], str(den)], [[4, 4, 0, 0], str(den)]]
    for c in support:
        entries.append([list(s) for s in lp.keys[c]] + [str(int(x[c] * den))])
    case = {'format': list(fmt), 'length': length, 'model': 'nested', 'denominator': str(den), 'entries': entries}
    Path(out).write_text(json.dumps([case]) + '\n')
    print('witness: %d entries, denominator with %d digits, written to %s' % (len(entries), len(str(den)), out.name))
    wpm.RECT_MULT = mult
    wpm.check_witness(case, cl_ours)                     # raises when a check fails
    print('THEIR CHECK (check_witness, our class bounds, limits %s): passed' % (mult,))
    cc = test_ours.coefficient_counts(wp, case)
    for shape, nums in cc:
        print('   slot %dx%d: coefficients of rank 0, 1, 2, ..: %s' % (shape[0], shape[1], ' '.join(str(v) for v in nums)))
    assert all(nums[1] == 0 for shape, nums in cc if shape != (4, 4)), 'a rectangular coefficient of rank one'
    assert all(nums[0] == 0 and sum(nums) == length for shape, nums in cc)
    print('RESULT: a feasible point of their relaxation at length 32 with no rectangular coefficient of rank one,'
          ' in exact arithmetic')


if __name__ == '__main__':
    main()
