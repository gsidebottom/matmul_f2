#!/usr/bin/env python3
"""lp344.py : Wu and Peng's relaxation for <3,4,4> at length 32 as a linear program, with the caps of the refined
rules (words.py) and with rows that come from the labels of the terms (ANALYSIS.md, section 8).

  python3 -E lp344.py WP_SRC TOMAR_INPUTS CASE [--time SECONDS] [--rows x1,x3,..] [--method highs|highs-ds|highs-ipm]
                      [--dump FILE]

The program of the relaxation is the main session's (matmul/r334/exp/wupeng/wp_lp.py, read as a module): every
check of Wu and Peng's verifier on entries of one slot and of two slots is a row.  It is WEAKER than their
relaxation.  So "NOT FEASIBLE" here means that their relaxation with the added rows has no point, and "FEASIBLE"
means that this program cannot exclude the length.  The answers are in floating point (HiGHS); nothing here is a
proof.  It needs numpy and scipy, so it runs with -E and not -I (as wp_lp.py).

CASE   the caps of the rank-one tests of the square slot come from
  main   the rules of Wu and Peng with the 58 bounds of our route (the main session's test32; gate: FEASIBLE)
  A      refined rules, our bounds, the classes 689 and 690 at 22
  B      refined rules, our bounds (689 and 690 at 23)
  C      refined rules, the survey bounds (not verified)
  D      as B with the class 706 (the point of rank one) at 25, which raise_ip.py gives
  E      as C with the class 706 at 25 and a projected first factor of rank 3 at most once (not verified)
  F      HYPOTHESIS: as D with the class 379 at 19 (no weight 11)
  K      as D without the rule (kernels) of words.py, so without S21: the weight 9 stays possible
  L      as K with the classes 594 and 602 at 19, so without the exact rank of <2,3,4> in the caps
  G      HYPOTHESIS: as B, and no rank-one test of the square slot has weight 5 (the bound of class 706 stays 24)
  H      HYPOTHESIS: as A (689 and 690 at 22), and no rank-one test of the square slot has weight 5
  I      HYPOTHESIS: as G, and a projected first factor of rank 3 at most once (the lift test of class 708)
  J      HYPOTHESIS: as G with the survey bounds (not verified)

Rows from the labels (--rows, default all that the case allows):
  x1   at most 15 coefficients of rank one in the square slot (S12)
  x2   at most 15 rank-one tests of weight 5 in the square slot (S20)
  x3   the coefficients of a rectangular slot are distinct: no pair with the sum 0 (S14)
  x5   pairs of coefficients of a rectangular slot with a sum of rank one: at most
       3 (m1 - 1) / 2 for each coefficient of rank 2 and 4 (or 0) for each of rank 3 (S15)
  x6   a rank-one test of a rectangular slot has weight 7 or more (S16)
  x7   a test of rank two of the square slot has weight 8 or more (S17)
"""
import sys
import time
from math import comb
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

import importlib.util
HERE = Path(__file__).resolve().parent


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


lib = load(HERE / 'lib344.py', 'lib344')
words = load(HERE / 'words.py', 'words')
wplp = load(lib.R334 / 'exp/wupeng/wp_lp.py', 'wplp')


def moment(wp, lp, shape, c, rank, deg, length):
    """The number of sets of `deg` coefficients of the slot whose sum has the given rank, as a linear function of
    the shares: (coefficients, constant).  shape = (a, b) of the slot, c = the third dimension."""
    a, b = shape
    table = wp.rank_characters(a, b)
    co = {}
    for i in range(1, len(table)):
        for w in range(c * i, length + 1):
            num = table[i][0] * table[rank][i] * wp.binary_character(length, deg, w)
            if num:
                co[lp.var[((*sorted((a, b)), i, w),)]] = num / 2 ** (a * b)
    return co, table[rank][0] * comb(length, deg) / 2 ** (a * b)


def scenario(case, table):
    survey = table.with_survey()
    if case == 'main':
        lb = [max(table.wp[c], table.ours58[c][1] if c in table.ours58 else 0) for c in range(710)]
        m, caps, _ = words.wp_rules(table, lb, 32, (0, 6, 1, 2), 5)
        return caps, [0, 6, 1, 2], 'the rules of Wu and Peng'
    opts = {'kernels': True}
    if case == 'A':
        lb = list(table.ours)
        lb[689] = lb[690] = 22
    elif case == 'B':
        lb = list(table.ours)
    elif case == 'C':
        lb = list(survey)
    elif case in ('D', 'F'):
        lb = list(table.ours)
        lb[706] = 25
        if case == 'F':
            lb[379] = 19
    elif case == 'E':
        lb = list(survey)
        lb[706] = 25
        opts['mult3'] = 1
    elif case in ('K', 'L'):
        lb = list(table.ours)
        lb[706] = 25
        opts = {}                                  # without the rule (kernels): the weight 9 stays possible
        if case == 'L':
            lb[594] = lb[602] = 19                 # without the exact rank of <2,3,4>
    elif case == 'G':
        lb = list(table.ours)
        opts['exclude'] = {5}
    elif case == 'I':
        lb = list(table.ours)
        opts['exclude'] = {5}
        opts['mult3'] = 1
    elif case == 'J':
        lb = list(survey)
        opts['exclude'] = {5}
    elif case == 'H':
        lb = list(table.ours)
        lb[689] = lb[690] = 22
        opts['exclude'] = {5}
    else:
        raise SystemExit('unknown case ' + case)
    mult, adm = words.refined_rules(table, lb, 32, opts)
    caps = {w: max(table.zh[c][3] for c in adm[w]) for w in adm}
    return caps, mult, 'refined rules'


def program(wp, caps, mult, rows, length=32, fmt=(3, 4, 4)):
    """The program of the relaxation with these caps, and the rows from the labels that `rows` names.  Returns
    (the program, the number of its rows <= before the rows from the labels).  rows344.py builds the same program
    with fractions, and gate_rows.py compares the two."""
    lp = wplp.build(wp, fmt, length, caps, True)
    n_base = len(lp.ub[3])
    if 'x1' in rows:
        co, const = moment(wp, lp, (4, 4), 3, 1, 1, length)
        lp.le(co, 15 - const, ('x1',))
    if 'x2' in rows and 5 in caps:
        lp.le({lp.var[((4, 4, 1, 5),)]: 1.0}, 15 / 225, ('x2',))
    if 'x3' in rows:
        co, const = moment(wp, lp, (3, 4), 4, 0, 2, length)
        lp.equal(co, -const, ('x3',))
    if 'x5' in rows:
        assert mult[2] == 1                  # S15 needs it: a projection of rank two occurs once, so no pair
        co, const = moment(wp, lp, (3, 4), 4, 1, 2, length)
        for r, per in ((2, 1.5 * (mult[1] - 1)), (3, 4.0 if mult[3] >= 2 else 0.0)):
            c2, k2 = moment(wp, lp, (3, 4), 4, r, 1, length)
            for idx, val in c2.items():
                co[idx] = co.get(idx, 0.0) - per * val
            const -= per * k2
        lp.le(co, -const, ('x5',))
    if 'x6' in rows:
        lp.fixed0 |= {lp.var[((3, 4, 1, w),)] for w in (4, 5, 6)}
    if 'x7' in rows:
        lp.fixed0 |= {lp.var[((4, 4, 2, w),)] for w in (6, 7)}
    return lp, n_base


def main():
    src, inputs, case = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3]
    tlimit = float(sys.argv[sys.argv.index('--time') + 1]) if '--time' in sys.argv else 900.0
    rows = sys.argv[sys.argv.index('--rows') + 1].split(',') if '--rows' in sys.argv else None
    dump = sys.argv[sys.argv.index('--dump') + 1] if '--dump' in sys.argv else None
    method = sys.argv[sys.argv.index('--method') + 1] if '--method' in sys.argv else 'highs'
    wp = lib.load_module(src / 'verify_rectangular_bootstrap.py', 'wp')
    table = lib.Table(wp, inputs, lib.Group())
    caps, mult, how = scenario(case, table)
    if rows is None:
        rows = [] if case == 'main' else ['x1', 'x2', 'x3', 'x5', 'x6', 'x7']
    rows = [r for r in rows if r]
    length, fmt = 32, (3, 4, 4)
    print('case %s (%s): length %d' % (case, how, length))
    print('limits on equal projected first factors of rank 1, 2, 3:', mult[1:])
    print('caps of the rank-one tests of the square slot (a weight that is not listed is not possible):', caps)
    print('rows from the labels:', rows)
    t0 = time.time()
    lp, n_base = program(wp, caps, mult, rows, length, fmt)
    (a_ub, b_ub, a_eq, b_eq), col = wplp.scaled(lp)
    n = len(lp.keys)
    print('variables %d, rows <= %d (%d added), rows = %d; built in %.1f s'
          % (n, a_ub.shape[0], a_ub.shape[0] - n_base, a_eq.shape[0], time.time() - t0))
    ub = np.array([0.0 if j in lp.fixed0 else np.inf for j in range(n)])
    # one more variable t >= 0 by which every row <= may be violated; minimize t (as --elastic of wp_lp.py)
    a_ub_e = hstack([a_ub, csr_matrix(-np.ones((a_ub.shape[0], 1)))]).tocsr()
    a_eq_e = hstack([a_eq, csr_matrix((a_eq.shape[0], 1))]).tocsr()
    obj = np.zeros(n + 1)
    obj[n] = 1.0
    t0 = time.time()
    res = linprog(obj, A_ub=a_ub_e, b_ub=b_ub, A_eq=a_eq_e, b_eq=b_eq,
                  bounds=list(zip(np.zeros(n + 1), list(ub) + [np.inf])), method=method,
                  options={'time_limit': tlimit, 'presolve': True})
    print('HiGHS (%s): status %d (%s) in %.1f s' % (method, res.status, res.message.strip()[:100], time.time() - t0))
    if res.status != 0:
        print('RESULT %s: NO ANSWER' % case)
        return
    tval = res.x[n]
    print('   least common violation t = %.6e; rows = violated by at most %.3e'
          % (tval, abs(a_eq @ res.x[:n] - b_eq).max()))
    feasible = tval < 1e-7
    print('RESULT %s: %s' % (case, 'FEASIBLE (t = 0 within 1e-7)' if feasible else 'NOT FEASIBLE (t > 0)'))
    if not feasible and hasattr(res, 'ineqlin'):
        y = -res.ineqlin.marginals
        tight = np.argsort(-y)[:15]
        print('   multipliers: sum %.6f, rows with a multiplier above 1e-9: %d' % (y.sum(), (y > 1e-9).sum()))
        print('   the rows with the largest multipliers:')
        for r in tight:
            print('      %.5f %s' % (float(y[r]), lp.tags_ub[r]))
    if feasible:
        x = res.x[:n] * col
        print('   the point, entries of one slot (shape, rank, weight: share of the tests of that rank):')
        for key, val in sorted(zip(lp.keys, x)):
            if len(key) == 1 and val > 1e-9:
                print('      %s %.6f' % (key[0], val))
        for shape, c in (((3, 4), 4), ((4, 4), 3)):
            tab = wp.rank_characters(*shape)
            ns = []
            for r in range(len(tab)):
                co, const = moment(wp, lp, shape, c, r, 1, length)
                ns.append(const + sum(v * x[i] for i, v in co.items()))
            ms = []
            for r in range(len(tab)):
                co, const = moment(wp, lp, shape, c, r, 2, length)
                ms.append(const + sum(v * x[i] for i, v in co.items()))
            print('   slot %dx%d: coefficients by rank %s; pairs by the rank of the sum %s'
                  % (shape[0], shape[1], ' '.join('%.3f' % v for v in ns), ' '.join('%.3f' % v for v in ms)))
        if dump:
            with open(dump, 'w') as f:
                for key, val in sorted(zip(lp.keys, x)):
                    if val > 1e-12:
                        f.write('%r %.12g\n' % (key, val))


if __name__ == '__main__':
    main()
