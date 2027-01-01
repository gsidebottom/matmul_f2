#!/usr/bin/env python3
"""gate_exact.py : two programs that must be feasible, with feasible points in exact arithmetic.

  python3 -E gate_exact.py WP_SRC TOMAR_INPUTS

The two real decompositions of gate_real.py (the schoolbook decomposition of <3,4,4> with 48 terms, and the same
with Strassen's seven products for one 2x2x2 block, 47 terms) give histograms.  This script takes them as
fractions (a count divided by a count) and puts them into the rows of rows344.py for the cases real48 and real47,
every coefficient a fraction.  Every row must hold exactly.  Then the program has a feasible point, so NO
certificate of cert_check.py can exist for it: the proof in the header of cert_check.py would give 0 <= beta < 0.

Three more tests with these exact points:
1. The function `moment` of rows344.py, which makes the rows x1, x3 and x5 from the labels: the numbers of
   coefficients by rank and of pairs of coefficients by the rank of their sum, against a direct count.
2. 40 random sets of multipliers go to the function `check` of cert_check.py: each must be rejected.
3. For each of them the combined coefficients R and the right side beta that `check` returns must satisfy
       beta - (the sum of R[j] x[j]) = the sum over the rows <= of multiplier * (right side - left side at x),
   where this script computes the right part row by row.  This tests the arithmetic of `check` on a point.
cert_find.py on these two cases must end with "FEASIBLE ... no certificate"; run_cert.sh runs that.  (With
--attempt, which makes it write its best multipliers for the checker to reject, HiGHS did not end within its 10
minutes at these two lengths.  run_cert.sh uses --attempt for two feasible cases at length 32.)
The counting uses numpy, so the script runs with -E; the counts are integers and every check is in fractions.
"""
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

import importlib.util
HERE = Path(__file__).resolve().parent


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


gate_real = load(HERE / 'gate_real.py', 'gate_real')
cc = load(HERE / 'cert_check.py', 'cert_check')
rows344 = cc.rows344
lib = rows344.lib
SHAPES, PAR16 = gate_real.SHAPES, gate_real.PAR16


def histogram(terms, prog):
    """The entries of the histograms of one slot and of two slots of the decomposition, as fractions, in the
    unknowns of the program (the mean of the decomposition and its image under the exchange of the rectangular
    slots, as the program has one histogram for the two rectangular slots)."""
    var = {key: j for j, key in enumerate(prog.keys)}
    x = [Fraction(0)] * len(prog.keys)
    data = {}
    for slot, which in (('A', 0), ('B', 1), ('C', 2)):
        n, m = SHAPES[slot]
        tests = np.arange(1, 1 << (n * m), dtype=np.int64)
        mask = np.zeros(len(tests), dtype=np.uint64)
        for pos, t in enumerate(terms):
            mask |= PAR16[tests & t[which]] << np.uint64(pos)
        rank = np.array([lib.rank_of(int(v), n, m) for v in tests])
        weight = np.array([bin(int(v)).count('1') for v in mask])
        data[slot] = (mask, rank, weight)

    def st(shape, i, w):
        return (*sorted(shape), int(i), int(w))

    for slot, (n, m) in SHAPES.items():
        mask, rank, weight = data[slot]
        for i in range(1, min(n, m) + 1):
            sel = rank == i
            for w, cnt in zip(*np.unique(weight[sel], return_counts=True)):
                x[var[(st((n, m), i, w),)]] += Fraction(int(cnt), int(sel.sum()))
    for p, q in (('A', 'B'), ('B', 'C'), ('C', 'A')):
        sp, sq = SHAPES[p], SHAPES[q]
        mp, rp, wp_ = data[p]
        mq, rq, wq = data[q]
        code_q = rq * 64 + wq
        acc = {}
        for idx in range(len(mp)):
            disj = (mq & mp[idx]) == 0
            if disj.any():
                key = (int(rp[idx]), int(wp_[idx]))
                acc[key] = acc.get(key, 0) + np.bincount(code_q[disj], minlength=64 * 5)
        for (i, w), counts in acc.items():
            for code in np.nonzero(counts)[0]:
                jr, v = divmod(int(code), 64)
                j = var[tuple(sorted((st(sp, i, w), st(sq, jr, v))))]
                x[j] += Fraction(int(counts[code]), prog.scale[j])
    for key, j in var.items():
        if len(key) == 1:
            feeds = 2 if key[0][:2] == (3, 4) else 1
        else:
            kinds = sorted(k[:2] for k in key)
            feeds = 2 if kinds == [(3, 4), (4, 4)] or (kinds == [(3, 4), (3, 4)] and key[0] != key[1]) else 1
        x[j] /= feeds
    return x


def moments(terms, prog, wp, x):
    """The function moment of rows344.py at the exact point x against a direct count over the labels."""
    length = len(terms)
    lpvar = type('V', (), {'var': {key: j for j, key in enumerate(prog.keys)}})()
    lines = []
    for shape, c, slots in (((3, 4), 4, (0, 2)), ((4, 4), 3, (1,))):
        top = min(shape)
        direct = [[Fraction(0)] * (top + 1) for _ in range(2)]
        for which in slots:
            n, m = ((3, 4), (4, 4), (4, 3))[which]
            coef = [t[which] for t in terms]
            for u in range(length):
                direct[0][lib.rank_of(coef[u], n, m)] += Fraction(1, len(slots))
                for v in range(u):
                    direct[1][lib.rank_of(coef[u] ^ coef[v], n, m)] += Fraction(1, len(slots))
        for deg in (1, 2):
            for r in range(top + 1):
                co, const = rows344.moment(wp, lpvar, shape, c, r, deg, length)
                got = const + sum(val * x[j] for j, val in co.items())
                assert got == direct[deg - 1][r], (shape, deg, r, got, direct[deg - 1][r])
        lines.append('slot %dx%d: coefficients by rank %s, pairs by the rank of the sum %s'
                     % (shape[0], shape[1], ' '.join(str(v) for v in direct[0]), ' '.join(str(v) for v in direct[1])))
    return lines


def main():
    wp, table, wplp = rows344.setup(sys.argv[1], sys.argv[2])
    rng = random.Random(344)
    for case, name, terms in (('real48', 'the schoolbook decomposition', gate_real.schoolbook()),
                              ('real47', 'the schoolbook decomposition with one block by Strassen',
                               gate_real.with_strassen())):
        t0 = time.time()
        assert gate_real.is_decomposition(terms) and len(terms) == int(case[4:])
        prog = rows344.program(case, wp, table, wplp)
        x = histogram(terms, prog)
        assert all(v >= 0 for v in x) and not prog.fixed
        tight, slack = {}, []
        for tag, coefs, rhs in prog.ub:
            lhs = sum(val * x[col] for col, val in coefs.items())
            assert lhs <= rhs, (case, tag, float(lhs), float(rhs))
            slack.append(rhs - lhs)
            tight.setdefault(tag[0], [0, 0])
            tight[tag[0]][0] += 1
            tight[tag[0]][1] += lhs == rhs
        for tag, coefs, rhs in prog.eq:
            assert sum(val * x[col] for col, val in coefs.items()) == rhs, (case, tag)
        print('%s (%d terms): its histograms, as fractions, satisfy every row of the program %s exactly:'
              % (name, len(terms), case))
        print('   %d rows <=, %d rows =, %d unknowns (%d not 0); %.0f s'
              % (len(prog.ub), len(prog.eq), len(x), sum(1 for v in x if v), time.time() - t0))
        print('   rows <= by kind (number, of them with equality): %s' % {k: tuple(v) for k, v in tight.items()})
        for line in moments(terms, prog, wp, x):
            print('   moment equals the direct count, as fractions: %s' % line)
        rejected = 0
        for trial in range(40):
            cert = [('ub', r, Fraction(rng.randint(1, 1000), 1000), repr(prog.ub[r][0]))
                    for r in rng.sample(range(len(prog.ub)), 30)]
            cert += [('eq', e, Fraction(rng.randint(-1000, 1000), 1000), repr(prog.eq[e][0]))
                     for e in range(len(prog.eq))]
            ok, reason, combined, beta = cc.check(prog, cert)
            rejected += not ok
            gap = sum(m * slack[r] for store, r, m, tag in cert if store == 'ub')
            assert beta - sum(v * x[j] for j, v in combined.items()) == gap and gap >= 0
        print('   40 random sets of multipliers: the checker rejects %d; its combined coefficients and right side '
              'agree with the rows at the point for each' % rejected)
        assert rejected == 40
    print('GATE passed: both programs have a feasible point in exact arithmetic, so no certificate exists for them')


if __name__ == '__main__':
    main()
