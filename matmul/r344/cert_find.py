#!/usr/bin/env python3
"""cert_find.py : find a certificate that a linear program of ANALYSIS.md has no feasible point.

  python3 -E cert_find.py WP_SRC TOMAR_INPUTS CASE OUT_CERTIFICATE [--time SECONDS] [--margin] [--noprune]
                          [--attempt] [--method highs|highs-ds|highs-ipm]

This script proposes the multipliers.  It is NOT part of the check: cert_check.py checks the file that it writes,
and shares only rows344.py (the rows in fractions) with it.

The steps:
1. The program of the case from rows344.py, every coefficient a fraction.
2. A copy in floating point for HiGHS: every row divided by its largest coefficient, the unknowns as they are
   (shares between 0 and 1), and one more unknown t >= 0 by which every row <= may be violated.  HiGHS minimizes t.
   t = 0: the program is feasible in floating point, and the script writes no certificate.
   With --margin a second run rewards every unknown a little, so that the combined coefficients stay above 0.
3. The multipliers of HiGHS, rounded to fractions with the denominator 2^64 and divided by the exact scale of the row.
4. An exact repair: where the combined coefficient R[j] of an unknown that is not fixed is negative, the script
   raises the multiplier of one row that has the coefficient 1 on it: a row "mass" (pairs of a kind <= their test)
   for an entry of two slots, then a row "norm" (the shares of a rank sum to 1) for an entry of one slot.
5. Pruning: a row whose removal keeps (b) and (c) of cert_check.py is removed, until no row can be removed.
6. The certificate file: one line a row.  The script ends with the values of (b) and (c) as it sees them; the
   verdict is the one of cert_check.py.

--attempt   for a gate on a program that is feasible: the script does not stop at t = 0.  It runs HiGHS again with a
            reward of 1e-6 for each unknown, takes those multipliers through the steps 3 and 4, and writes them.  They
            have (a) and (b) of cert_check.py, and a right side that cannot be negative if the rows are right.  So
            cert_check.py must reject the file.

It needs numpy and scipy (HiGHS), so it runs with -E.  Exit status: 0 a certificate is written, 2 no answer from
HiGHS, 3 the program is feasible in floating point, 4 the repair lost the negative right side.
"""
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('rows344', str(HERE / 'rows344.py'))
rows344 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rows344)

GRID = 1 << 64
ATTEMPT_REWARD = 1e-6


def float_program(prog):
    """(A_ub, b_ub, A_eq, b_eq, scales of the rows <=, scales of the rows =), rows divided by their largest
    coefficient."""
    out, scales = [], []
    n = len(prog.keys)
    for rows in (prog.ub, prog.eq):
        ri, ci, vals, rhs, sc = [], [], [], [], []
        for r, (tag, coefs, b) in enumerate(rows):
            rho = max((abs(v) for v in coefs.values()), default=Fraction(1))
            sc.append(rho)
            f = float(rho)
            for col, val in coefs.items():
                ri.append(r)
                ci.append(col)
                vals.append(float(val) / f)
            rhs.append(float(b) / f)
        out.append(csr_matrix((np.array(vals), (np.array(ri), np.array(ci))), shape=(len(rows), n)))
        out.append(np.array(rhs))
        scales.append(sc)
    return out[0], out[1], out[2], out[3], scales[0], scales[1]


def solve(prog, fp, tlimit, method, reward=0.0, fixed=None, keep_ub=None, keep_eq=None):
    """HiGHS on the program with the unknown t.  fixed: the unknowns that are 0 (default: those of the program).
    keep_ub, keep_eq: the numbers of the rows to use (default: all).  Returns (result, seconds, y, z); y and z are
    the multipliers for all rows, 0 for a row that is left out."""
    a_ub, b_ub, a_eq, b_eq = fp[:4]
    m_ub, m_eq = a_ub.shape[0], a_eq.shape[0]
    if keep_ub is not None:
        a_ub, b_ub = a_ub[keep_ub], b_ub[keep_ub]
    if keep_eq is not None:
        a_eq, b_eq = a_eq[keep_eq], b_eq[keep_eq]
    fixed = prog.fixed if fixed is None else fixed
    n = len(prog.keys)
    a_ub_e = hstack([a_ub, csr_matrix(-np.ones((a_ub.shape[0], 1)))]).tocsr()
    a_eq_e = hstack([a_eq, csr_matrix((a_eq.shape[0], 1))]).tocsr()
    obj = np.zeros(n + 1)
    obj[n] = 1.0
    upper = [0.0 if j in fixed else None for j in range(n)] + [None]
    if reward:
        for j in range(n):
            if j not in fixed:
                obj[j] = -reward
    t0 = time.time()
    res = linprog(obj, A_ub=a_ub_e, b_ub=b_ub, A_eq=a_eq_e, b_eq=b_eq, bounds=[(0.0, u) for u in upper],
                  method=method, options={'time_limit': tlimit, 'presolve': True,
                                          'dual_feasibility_tolerance': 1e-9, 'primal_feasibility_tolerance': 1e-9})
    y, z = np.zeros(m_ub), np.zeros(m_eq)
    if res.status == 0:
        y[np.arange(m_ub) if keep_ub is None else keep_ub] = -res.ineqlin.marginals
        z[np.arange(m_eq) if keep_eq is None else keep_eq] = -res.eqlin.marginals
    return res, time.time() - t0, y, z


class Cert:
    """Multipliers with the combined coefficients R and the right side beta, all exact.  fixed: the unknowns on
    which R may be negative (default: the fixed unknowns of the program)."""

    def __init__(self, prog, fixed=None):
        self.prog, self.mult, self.R, self.beta = prog, {}, {}, Fraction(0)
        self.fixed = prog.fixed if fixed is None else fixed

    def add(self, store, idx, delta):
        if not delta:
            return
        rows = self.prog.ub if store == 'ub' else self.prog.eq
        self.mult[store, idx] = self.mult.get((store, idx), Fraction(0)) + delta
        if not self.mult[store, idx]:
            del self.mult[store, idx]
        R = self.R
        for col, val in rows[idx][1].items():
            R[col] = R.get(col, 0) + delta * val
        self.beta += delta * rows[idx][2]

    def negative(self):
        fixed = self.fixed
        return [j for j, v in self.R.items() if v < 0 and j not in fixed]

    def removable(self, store, idx):
        """Do (a), (b), (c) still hold without this row?"""
        rows = self.prog.ub if store == 'ub' else self.prog.eq
        m = self.mult[store, idx]
        if self.beta - m * rows[idx][2] >= 0:
            return False
        fixed, R = self.fixed, self.R
        return all(col in fixed or R[col] - m * val >= 0 for col, val in rows[idx][1].items())

    def lines(self):
        rows = {'ub': self.prog.ub, 'eq': self.prog.eq}
        return [(s, i, m, repr(rows[s][i][0])) for (s, i), m in sorted(self.mult.items())]


def rounded(prog, fp, y, z, fixed=None):
    """The multipliers of HiGHS as fractions: a Cert."""
    cert = Cert(prog, fixed)
    for r in np.nonzero(y > 1e-12)[0]:
        cert.add('ub', int(r), Fraction(int(round(float(y[r]) * GRID)), GRID) / fp[4][r])
    for e in np.nonzero(abs(z) > 1e-12)[0]:
        cert.add('eq', int(e), Fraction(int(round(float(z[e]) * GRID)), GRID) / fp[5][e])
    return cert


def repair(cert):
    """Make every combined coefficient of an unknown that is not fixed >= 0.  Returns the number of unknowns
    that it raised and the largest raise."""
    prog = cert.prog
    mass_row, norm_row = {}, {}
    for r, (tag, coefs, rhs) in enumerate(prog.ub):
        if tag[0] == 'mass':
            for col, val in coefs.items():
                if val == 1:
                    mass_row.setdefault(col, r)
    for e, (tag, coefs, rhs) in enumerate(prog.eq):
        if tag[0] == 'norm':
            for col, val in coefs.items():
                assert val == 1
                norm_row.setdefault(col, e)
    count, largest = 0, Fraction(0)
    for j in sorted(cert.negative()):
        if len(prog.keys[j]) == 2 and cert.R[j] < 0:
            delta = -cert.R[j]
            cert.add('ub', mass_row[j], delta)
            count, largest = count + 1, max(largest, delta)
    for j in sorted(cert.negative()):
        assert len(prog.keys[j]) == 1
        if cert.R[j] < 0:
            delta = -cert.R[j]
            cert.add('eq', norm_row[j], delta)
            count, largest = count + 1, max(largest, delta)
    assert not cert.negative()
    return count, largest


def prune(cert):
    removed = 0
    while True:
        before = removed
        for (store, idx), m in sorted(cert.mult.items(), key=lambda kv: abs(kv[1])):
            if (store, idx) in cert.mult and cert.removable(store, idx):
                cert.add(store, idx, -m)
                removed += 1
        if removed == before:
            return removed


def main():
    src, inputs, case, out = sys.argv[1], sys.argv[2], sys.argv[3], Path(sys.argv[4])
    tlimit = float(sys.argv[sys.argv.index('--time') + 1]) if '--time' in sys.argv else 900.0
    method = sys.argv[sys.argv.index('--method') + 1] if '--method' in sys.argv else 'highs'
    t0 = time.time()
    wp, table, wplp = rows344.setup(src, inputs)
    prog = rows344.program(case, wp, table, wplp)
    print('case %s (%s): length %d; %d unknowns, %d of them fixed to 0; %d rows <=, %d rows =; built in %.0f s'
          % (case, prog.note, prog.length, len(prog.keys), len(prog.fixed), len(prog.ub), len(prog.eq),
             time.time() - t0))
    fp = float_program(prog)
    res, secs, y, z = solve(prog, fp, tlimit, method)
    print('HiGHS (%s), least common violation: status %d (%s) in %.1f s' % (method, res.status, res.message[:60], secs))
    if res.status != 0:
        print('RESULT: NO ANSWER from HiGHS, no certificate written')
        sys.exit(2)
    n = len(prog.keys)
    t = res.x[n]
    print('   t = %.6e' % t)
    attempt = False
    if t < 1e-7:
        if '--attempt' not in sys.argv:
            print('RESULT: the program is FEASIBLE in floating point (t = 0 within 1e-7): no certificate')
            sys.exit(3)
        attempt = True
        print('the program is FEASIBLE in floating point (t = 0 within 1e-7); --attempt: the script goes on')
        res, secs, y, z = solve(prog, fp, tlimit, method, ATTEMPT_REWARD)
        print('HiGHS again with the reward %.0e for each unknown: status %d in %.1f s, t = %.3e, objective %.6e'
              % (ATTEMPT_REWARD, res.status, secs, res.x[n] if res.status == 0 else float('nan'),
                 res.fun if res.status == 0 else float('nan')))
        if res.status != 0:
            print('RESULT: NO ANSWER from HiGHS, no file written')
            sys.exit(2)
    elif '--margin' in sys.argv:
        free = n - len(prog.fixed)
        reward = t / (8.0 * free)
        res2, secs, y2, z2 = solve(prog, fp, tlimit, method, reward)
        print('HiGHS again with the reward %.3e for each unknown: status %d in %.1f s, objective %.6e'
              % (reward, res2.status, secs, res2.fun if res2.status == 0 else float('nan')))
        if res2.status == 0 and res2.fun > 0:
            res, y, z = res2, y2, z2
    print('   multipliers of HiGHS: sum %.9f over the rows <=, least %.2e; %d rows <= above 1e-12, %d rows = not 0'
          % (y.sum(), y.min(), int((y > 1e-12).sum()), int((abs(z) > 1e-12).sum())))
    cert = rounded(prog, fp, y, z)
    neg = cert.negative()
    print('exact, before the repair: %d rows; right side %.6e; %d unknowns that are not fixed have a negative '
          'combined coefficient, the least %.3e'
          % (len(cert.mult), float(cert.beta), len(neg), float(min((cert.R[j] for j in neg), default=0))))
    count, largest = repair(cert)
    print('exact repair: %d raises, the largest %.3e; right side now %.6e' % (count, float(largest), float(cert.beta)))
    header = ['made by cert_find.py from multipliers of HiGHS; the check is cert_check.py',
              'lines: ub|eq  row number  multiplier  tag of the row']
    if attempt:
        assert not cert.negative() and all(m >= 0 for (s, i), m in cert.mult.items() if s == 'ub')
        rows344.write_certificate(out, ['NOT a certificate: an attempt for case %s, which is feasible in floating '
                                        'point (ANALYSIS.md, section 8.4)' % case] + header, cert.lines())
        print('wrote %s: %d rows, %d bytes; %.0f s in all' % (out.name, len(cert.mult), out.stat().st_size,
                                                             time.time() - t0))
        print('RESULT: the program is FEASIBLE in floating point; the attempt has (a) and (b) and the right side '
              '%.6e, which is %s; cert_check.py must reject it'
              % (float(cert.beta), '>= 0' if cert.beta >= 0 else 'NEGATIVE: the rows or the gate are wrong'))
        sys.exit(3)
    if cert.beta >= 0:
        print('RESULT: the repair did not keep the right side negative: NO certificate written')
        sys.exit(4)
    if '--noprune' not in sys.argv:
        removed = prune(cert)
        print('pruning: %d rows removed, %d rows left; right side %.6e' % (removed, len(cert.mult), float(cert.beta)))
    assert not cert.negative() and cert.beta < 0 and all(m >= 0 for (s, i), m in cert.mult.items() if s == 'ub')
    rows344.write_certificate(out, ['certificate that the program of case %s has no feasible point (ANALYSIS.md, '
                                    'section 8.4)' % case] + header, cert.lines())
    print('wrote %s: %d rows, %d bytes; %.0f s in all' % (out.name, len(cert.mult), out.stat().st_size, time.time() - t0))
    print('RESULT: a certificate is written; cert_check.py decides whether it holds')


if __name__ == '__main__':
    main()
