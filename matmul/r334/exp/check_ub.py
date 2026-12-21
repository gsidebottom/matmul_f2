#!/usr/bin/env python3
"""check_ub.py: an independent check of the decompositions that flipub writes.

For each file ub_c<C>_r<R>.txt (lines "a b c": a in the coset coordinates of leafq.py, b with bit 4j+k, c with bit
3k+i) it multiplies the terms out over F2 and compares the sum with T mod S, the target of leafq.py (the quotient of
<3,3,4> by the class C of Tomar's seeded table).  A file that passes proves rank(T mod S) <= R.
usage: check_ub.py SEEDED_TSV FILE...
"""
import csv
import re
import sys


def target(rows, c):
    sb = [int(x) for x in rows[c]['basis'].split(',') if x]
    basis = []                      # reduced echelon basis as (pivot, vector), as leafq.py
    for v0 in sb:
        v = v0
        for p, b in basis:
            if (v >> p) & 1:
                v ^= b
        if v:
            p = v.bit_length() - 1
            basis = [(pp, bb ^ v if (bb >> p) & 1 else bb) for pp, bb in basis]
            basis.append((p, v))
    piv = {p for p, _ in basis}
    comp = [x for x in range(9) if x not in piv]

    def lq(a):
        for p, b in basis:
            if (a >> p) & 1:
                a ^= b
        return sum(1 << i for i, x in enumerate(comp) if (a >> x) & 1)

    tp = set()
    for i in range(3):
        for j in range(3):
            for k in range(4):
                x, y, z = 3 * i + j, 4 * j + k, 3 * k + i
                lx = lq(1 << x)
                for xp in range(len(comp)):
                    if (lx >> xp) & 1:
                        tp ^= {(xp, y, z)}
    return tp, len(comp)


def main():
    rows = {int(r['idx']): r for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
    ok = True
    for f in sys.argv[2:]:
        c = int(re.search(r'ub_c(\d+)_r(\d+)', f).group(1))
        tp, d = target(rows, c)
        terms = [tuple(int(x) for x in l.split()) for l in open(f) if l.strip() and not l.startswith('#')]
        got = set()
        for a, b, cc in terms:
            assert 0 < a < (1 << d) and 0 < b < 4096 and 0 < cc < 4096
            for xp in range(d):
                if (a >> xp) & 1:
                    for y in range(12):
                        if (b >> y) & 1:
                            for z in range(12):
                                if (cc >> z) & 1:
                                    got ^= {(xp, y, z)}
        good = got == tp
        ok = ok and good
        print('class %d (dim %d): %d terms, their sum equals T mod S: %s' % (c, 9 - d, len(terms), good))
    sys.exit(0 if ok else 1)


main()
