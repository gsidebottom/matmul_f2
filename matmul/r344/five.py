#!/usr/bin/env python3
"""five.py : the labels around a rank-one test of weight 5 of the square slot, and the two counts of Sun's proof
around it (ANALYSIS.md, sections 5.5 to 5.7).

  python3 -I five.py WP_SRC TOMAR_INPUTS

Setting.  Y0 = p q^T has weight 5 at length 32.  Its five third factors, projected along q, are one matrix D' of
rank one (here D' = E11).  V is the space of the tests Z of the 4x3 slot whose support avoids the five terms: the
3x3 matrices with <D', Z> = 0.  The third factor of a term outside the five, projected along q and taken modulo D',
is a "label": a nonzero coset M + <D'>.

1. For each of the 255 labels: the class of the line <D', M>, its bounds, how many of the 27 outer terms can have
   the label (24 - lb, see S24), and the numbers N3, N2 of the tests of rank 3 and of rank 2 of V on
   which the label is zero.
2. Gate: the same counts for Sun's setting (2x3 matrices, the rank-two tests in 14 pencils) give his numbers:
   a zero label is zero on 14 pencils, a label of rank one on 2, a label of rank two on 4; the sum over the pencils
   is 102 + 2k, and the bound D >= 4k - 6 follows (k = the number of labels of rank two among 23).
3. The first count (Sun's Proposition 12) with the tests of rank 3 of V, and with the tests of rank 2.
4. The second count (Sun's Proposition 14): the most tests of rank 3 of V that vanish on r independent labels.
"""
import sys
from itertools import combinations
from pathlib import Path

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('lib344', str(HERE / 'lib344.py'))
lib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)
PAR, RANK = lib.PAR, lib.RANK


def sun_gate():
    """2x3 matrices as 6-bit integers, the entry (i, j) is bit 3 i + j."""
    def rk(x):
        return lib.rank_of(x, 2, 3)
    par = [bin(x).count('1') & 1 for x in range(64)]
    tests = [x for x in range(1, 64) if rk(x) == 2]
    assert len(tests) == 42

    def tau(x):                                   # the rows (r, s) -> (s, r + s)
        r, s = x & 7, x >> 3
        return s | ((r ^ s) << 3)
    pencils = {frozenset((x, tau(x), tau(tau(x)))) for x in tests}
    assert len(pencils) == 14 and all(len(p) == 3 for p in pencils)
    counts = {}
    for label in range(64):
        zero_on = sum(1 for p in pencils if all(par[label & x] == 0 for x in p))
        counts.setdefault(rk(label), set()).add(zero_on)
    assert counts == {0: {14}, 1: {2}, 2: {4}}, counts
    print('GATE (Sun, Proposition 12): a label of rank 0, 1, 2 is zero on 14, 2, 4 of the 14 pencils')
    for k in (8, 9, 23):
        total = 4 * 14 + 2 * (23 - k) + 4 * k
        assert total == 102 + 2 * k and 2 * total - 14 * 15 == 4 * k - 6
    print('   the sum over the pencils is 102 + 2k, and 2 (102 + 2k) - 14 * 15 = 4k - 6')
    # the same with a general length n (4 zero labels, at most one dimension of B on a pencil):
    # per pencil sum (c_X - 1) >= 2 m - (2 n - 39), sum of m = 48 + 2 n + 2 k - ... as in the paper session's note
    for n in (27, 28):
        for k in (8, 14):
            total = 4 * 14 + 2 * (n - 4 - k) + 4 * k
            assert 2 * total - 14 * (2 * n - 39) == 4 * k + 642 - 24 * n
    print('   at length n: D >= 4k + 642 - 24 n (the paper session\'s formula; 4k - 6 at n = 27)')


def main():
    src, inputs = Path(sys.argv[1]), Path(sys.argv[2])
    wp = lib.load_module(src / 'verify_rectangular_bootstrap.py', 'wp')
    table = lib.Table(wp, inputs, lib.Group())
    sun_gate()
    print()

    d = 1                                                          # D' = E11
    v = [z for z in range(512) if PAR[z & d] == 0]                 # the tests of V
    t3 = [z for z in v if RANK[z] == 3]
    t2 = [z for z in v if RANK[z] == 2]
    t1 = [z for z in v if RANK[z] == 1]
    print('V = the annihilator of D\' = E11: %d tests of rank 3, %d of rank 2, %d of rank 1' % (len(t3), len(t2), len(t1)))
    assert (len(t3), len(t2), len(t1)) == (72, 150, 33)

    labels = [m for m in range(2, 512, 2)]                         # one matrix of each coset: bit 0 is 0
    assert len(labels) == 255
    info = {}
    by_class = {}
    for m in labels:
        c = table.class_of([d, m])
        n3 = sum(1 for z in t3 if PAR[z & m] == 0)
        n2 = sum(1 for z in t2 if PAR[z & m] == 0)
        info[m] = (c, n3, n2)
        by_class.setdefault(c, []).append(m)
    n = 32
    print()
    print('1. The 255 labels by the class of the line <D\', M>.  "cap": how many of the %d outer terms can have one' % (n - 5))
    print('   label, 24 - lb (five terms have D\' itself, and e = 1).')
    print('class (n1,n2,n3) | labels | lb: wp printed ours | cap: wp ours | N3 | N2')
    for c in sorted(by_class):
        ms = by_class[c]
        n3s = sorted(set(info[m][1] for m in ms))
        n2s = sorted(set(info[m][2] for m in ms))
        print('%5d %-9s | %6d | %6d %7d %4d | %7d %4d | %s | %s'
              % (c, table.wh[c][1:], len(ms), table.wp[c], table.cert[c], table.ours[c],
                 max(0, 24 - table.wp[c]), max(0, 24 - table.ours[c]), n3s, n2s))
    assert sum(len(ms) for ms in by_class.values()) == 255
    # the average over all 255 labels: each test is zero on 127 of them
    assert sum(info[m][1] for m in labels) == 72 * 127 and sum(info[m][2] for m in labels) == 150 * 127

    for name, lb in (('the bounds as Wu and Peng read them (689 and 690 at 22)', table.wp),
                     ('our bounds (689 and 690 at 23)', table.ours)):
        allowed = []
        for m in labels:
            allowed += [m] * max(0, 24 - lb[info[m][0]])
        print()
        print('3. The first count with %s:' % name)
        print('   labels that an outer term can have: %d different, %d with their multiplicities; %d outer terms'
              % (len(set(allowed)), len(allowed), n - 5))
        assert len(allowed) >= n - 5
        hi3 = sum(sorted((info[m][1] for m in allowed), reverse=True)[:n - 5])
        lo3 = sum(sorted(info[m][1] for m in allowed)[:n - 5])
        # a test Z of rank 3 of V: dim B[S_Z] >= |S_Z| - 16, and Y0 is in B[S_Z].  D3 = sum (dim B[S_Z] - 1).
        print('   tests of rank 3: D3 >= sum over the terms of N3 - 72 (n - 15) = 5 * 72 + (sum over the outer terms) - %d'
              % (72 * (n - 15)))
        print('      the sum over the outer terms is between %d and %d, so the bound is between %d and %d'
              % (lo3, hi3, 360 + lo3 - 72 * (n - 15), 360 + hi3 - 72 * (n - 15)))
        hi2 = sum(sorted((info[m][2] for m in allowed), reverse=True)[:n - 5])
        lo2 = sum(sorted(info[m][2] for m in allowed)[:n - 5])
        # a test Z of rank 2 of V: dim B[S_Z] + dim A[S_Z] >= |S_Z| - 12.  D2 = sum (dim B + dim A - 1).
        print('   tests of rank 2: D2 >= 5 * 150 + (sum over the outer terms of N2) - %d' % (150 * (n - 19)))
        print('      the sum over the outer terms is between %d and %d, so the bound is between %d and %d (%.2f to %.2f a test)'
              % (lo2, hi2, 750 + lo2 - 150 * (n - 19), 750 + hi2 - 150 * (n - 19),
                 (750 + lo2 - 150 * (n - 19)) / 150, (750 + hi2 - 150 * (n - 19)) / 150))
        # 4. the second count: r independent labels (modulo D') among the allowed ones
        types = sorted(set(allowed))
        print('4. The second count: the most tests of rank 3 of V that are zero on r independent allowed labels')
        best = {}
        for r in (1, 2, 3, 4):
            top = 0
            for combo in combinations(types, r):
                if lib.dimension([d] + list(combo)) != r + 1:
                    continue
                cnt = sum(1 for z in t3 if all(PAR[z & m] == 0 for m in combo))
                top = max(top, cnt)
            best[r] = top
        print('   r = 1, 2, 3, 4: %s' % [best[r] for r in (1, 2, 3, 4)])


if __name__ == '__main__':
    main()
