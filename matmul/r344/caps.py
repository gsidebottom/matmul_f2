#!/usr/bin/env python3
"""caps.py : the caps of the 710 classes at the base 27 (Wu and Peng's proof of 32, length 31) and at the base 28
(length 32, our bounds), class by class.

  python3 -I caps.py WP_SRC TOMAR_INPUTS OUT_TSV

A decomposition of <3,4,4> of length n, restricted to the 3x4 matrices X with X p = 0, gives a decomposition of
<3,3,4> of length n - 4.  So at most cap(W) = (n - 4) - lb(W) of its terms have a projected first factor in the
subspace W, plus the number e of the pivots that cannot be chosen outside those terms (ANALYSIS.md, S5 and section 9).
The file OUT_TSV has one line a class.  The summary goes to the standard output.
"""
import sys
from pathlib import Path

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('lib344', str(HERE / 'lib344.py'))
lib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)


def main():
    src, inputs, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    wp = lib.load_module(src / 'verify_rectangular_bootstrap.py', 'wp')
    table = lib.Table(wp, inputs, lib.Group())
    survey = table.with_survey()
    tr = table.transposes()
    ub = lib.upper_bounds()

    lines = ['class\tdim\tbasis\tn1\tn2\tn3\tinvertible_in_annihilator\ttranspose\tlb_base\tlb_wp\tlb_cert\tlb_ours'
             '\tlb_survey\tupper\tupper_source\tcap27_base\tcap27_wp\tcap28_ours\tcap28_survey\tchange\tnote']
    by_dim = {}
    for c in range(710):
        u = ub.get(c)
        note = []
        if c in table.ours58:
            note.append('raised by the verified route')
        if c in table.survey40:
            note.append('raised by the survey (not verified)')
        if c in (594, 602):
            note.append('<2,3,4>: 20 exact')
        if c in (689, 690):
            note.append('22 in the reading of Wu and Peng, 23 printed')
        if u and u[0] == survey[c]:
            note.append('exact with the survey bounds' if u[0] != table.ours[c] else 'exact')
        if u:
            assert u[0] >= survey[c], (c, u, survey[c])
        cap27b, cap27 = 27 - table.base[c], 27 - table.wp[c]
        cap28, cap28s = 28 - table.ours[c], 28 - survey[c]
        change = cap28 - cap27
        lines.append('\t'.join(str(v) for v in (
            c, table.dim[c], ','.join(map(str, table.basis[c])) or '-', *table.wh[c][1:], table.zh[c][3], tr[c],
            table.base[c], table.wp[c], table.cert[c], table.ours[c], survey[c],
            u[0] if u else '-', u[1] if u else '-', cap27b, cap27, cap28, cap28s, '%+d' % change, '; '.join(note))))
        d = by_dim.setdefault(table.dim[c], {'n': 0, -1: 0, 0: 0, 1: 0, 's-1': 0, 's0': 0, 's1': 0, 'exact': 0,
                                               'exact_s': 0})
        d['n'] += 1
        d[change] += 1
        d['s%d' % (cap28s - cap27)] += 1
        if u and u[0] == table.ours[c]:
            d['exact'] += 1
        if u and u[0] == survey[c]:
            d['exact_s'] += 1
    out.write_text('\n'.join(lines) + '\n')
    print('wrote %s (%d classes)' % (out.name, 710))

    print()
    print('The caps at length 32 with our bounds (28 - lb) against the caps at length 31 with the bounds that Wu and')
    print('Peng read from Tomar\'s table (27 - lb), by the dimension of the class.  "exact": the lower bound equals a')
    print('known upper bound, so no raise of the class is possible.')
    print('dim classes | our bounds: cap -1, same, +1 | with the survey: -1, same, +1 | exact (ours) | exact (survey)')
    tot = {}
    for d in sorted(by_dim):
        v = by_dim[d]
        print('%3d %7d | %4d %4d %4d | %4d %4d %4d | %4d | %4d'
              % (d, v['n'], v[-1], v[0], v[1], v['s-1'], v['s0'], v['s1'], v['exact'], v['exact_s']))
        for k, x in v.items():
            tot[k] = tot.get(k, 0) + x
    print('all %7d | %4d %4d %4d | %4d %4d %4d | %4d | %4d'
          % (tot['n'], tot[-1], tot[0], tot[1], tot['s-1'], tot['s0'], tot['s1'], tot['exact'], tot['exact_s']))

    print()
    print('The classes of dimension 0, 1 and 2 (the whole tensor, the points, the lines):')
    print('class dim basis      (n1,n2,n3) | lb: base wp cert ours survey | upper | cap27 (wp) cap28 (ours)')
    for c in range(688, 710):
        if table.dim[c] <= 2:
            u = ub.get(c)
            print('%5d %3d %-10s %-10s | %4d %3d %4d %4d %6d | %5s | %5d %10d'
                  % (c, table.dim[c], ','.join(map(str, table.basis[c])) or '-', table.wh[c][1:], table.base[c],
                     table.wp[c], table.cert[c], table.ours[c], survey[c], u[0] if u else '-',
                     27 - table.wp[c], 28 - table.ours[c]))
    print()
    print('The planes (dimension 3) with a bound below 24 in our table, and the exact planes:')
    for c in range(710):
        if table.dim[c] == 3 and (table.ours[c] < 24 or (ub.get(c) and ub[c][0] == survey[c])):
            u = ub.get(c)
            print('%5d %-12s %-10s | wp %d ours %d survey %d | upper %s | cap27 %d cap28 %d (survey %d)'
                  % (c, ','.join(map(str, table.basis[c])), table.wh[c][1:], table.wp[c], table.ours[c], survey[c],
                     u[0] if u else '-', 27 - table.wp[c], 28 - table.ours[c], 28 - survey[c]))


if __name__ == '__main__':
    main()
