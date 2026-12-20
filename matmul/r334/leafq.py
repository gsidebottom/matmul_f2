#!/usr/bin/env python3
"""leafq.py: the leaf questions of a class search of <3,3,4>, for Tomar's completion solver tsolve334.

The target T mod S and the instances of mkcompS9 (B334 archive, search/leaves/mkcompS9.cc), without its positive
control, which needs a rank-29 scheme:
  OUTDIR/qS_c<C>.t      T mod S in the reduced coordinates of the quotient map of S's basis, lines "x y z", sorted;
  OUTDIR/inst_c<C>.a    one line "leaf<k>: c1 .. cL" per leaf (the sorted 9-bit labels, mapped to coset coordinates).
usage: leafq.py SEEDED_TSV CLASS LEAVES_FILE OUTDIR [MAXLEAVES]
"""
import csv
import os
import sys


def main():
    tab, c, leaves, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    maxl = int(sys.argv[5]) if len(sys.argv) > 5 else None
    rows = {int(r['idx']): r for r in csv.DictReader(open(tab), delimiter='\t')}
    sb = [int(x) for x in rows[c]['basis'].split(',') if x]
    basis = []                      # reduced echelon basis as (pivot, vector), as mkcompS9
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

    tp = {}
    for i in range(3):
        for j in range(3):
            for k in range(4):
                x, y, z = 3 * i + j, 4 * j + k, 3 * k + i
                lx = lq(1 << x)
                for xp in range(len(comp)):
                    if (lx >> xp) & 1:
                        tp[(xp, y, z)] = tp.get((xp, y, z), 0) ^ 1
    os.makedirs(out, exist_ok=True)
    ent = sorted(k for k, v in tp.items() if v)
    with open(os.path.join(out, f'qS_c{c}.t'), 'w') as f:
        for x, y, z in ent:
            f.write(f'{x} {y} {z}\n')
    n = 0
    with open(os.path.join(out, f'inst_c{c}.a'), 'w') as f, open(leaves) as lf:
        for ln in lf:
            v = sorted(int(x) for x in ln.split())
            if not v:
                continue
            n += 1
            f.write(f'leaf{n}: ' + ' '.join(str(lq(a)) for a in v) + '\n')
            if maxl and n >= maxl:
                break
    print(f'class {c} (dim {len(sb)}, D={len(comp)}): target {len(ent)} entries; {n} leaf instances')


main()
