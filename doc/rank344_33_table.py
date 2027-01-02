#!/usr/bin/env python3
"""rank344_33_table.py : the facts about the class table that the note doc/rank344_33.tex uses, and the rows of its
tables (Section 3, Proposition 14 and Appendix A).

  python3 -E rank344_33_table.py TOMAR_INPUTS [--tex]

TOMAR_INPUTS is the folder with seeded334.tsv and table_v2.tsv of Tomar's search archive (github.com/tejasvi/
rank444-f2, folder search/inputs).  A 3x3 matrix over F2 is an integer below 512, entry (i, j) = bit 3 i + j.

The table B of the note: the column cert_lb of table_v2.tsv, 0 where it has no value, with six changed values:
  class 709 (the zero space): 28      class 707 (the matrix of rank two): 27     class 706 (rank one): 25
  class 689: 23    class 594: 20    class 602: 20          (class 690 keeps the 23 that cert_lb has)
The script prints
  1. the least bound by dimension and the classes that have it (the facts F1 to F4 of the note);
  2. that B is the same for a class and the class of its transposes (with a class lookup over the group G0);
  3. for each weight w of 9, 11, 13, ..., 20: the threshold t(w) = 28 - w + E(w), the least dimension kmin(w) of a
     class with a bound <= t(w), the admissible classes (bound <= t(w), dimension <= w - 3 - kmin(w)) and the cap
     c(w): the largest number of matrices of rank three in the annihilator of an admissible class.
It needs numpy for the class lookup of part 2 (so -E and not -I).
"""
import csv
import sys
from itertools import product
from pathlib import Path

import numpy as np

inputs = Path(sys.argv[1])
TEX = '--tex' in sys.argv


def rank3(x):
    rows = [(x >> (3 * i)) & 7 for i in range(3)]
    r = 0
    for bit in (4, 2, 1):
        piv = next((k for k in range(r, 3) if rows[k] & bit), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for k in range(3):
            if k != r and rows[k] & bit:
                rows[k] ^= rows[r]
        r += 1
    return r


RANK = [rank3(x) for x in range(512)]
PAR = [bin(x).count('1') & 1 for x in range(512)]


def span(basis):
    out = [0]
    for b in basis:
        out = out + [b ^ x for x in out]
    return out


def dim_of(vs):
    have, d = {0}, 0
    for v in vs:
        if v not in have:
            have |= {v ^ x for x in have}
            d += 1
    return d


def hist(el):
    h = [0, 0, 0, 0]
    for x in el:
        h[RANK[x]] += 1
    return tuple(h)


def tr(x):
    return sum(1 << (3 * j + i) for i in range(3) for j in range(3) if x >> (3 * i + j) & 1)


with open(inputs / 'seeded334.tsv', newline='') as f:
    seeded = list(csv.DictReader(f, delimiter='\t'))
with open(inputs / 'table_v2.tsv', newline='') as f:
    table = list(csv.DictReader(f, delimiter='\t'))
assert len(seeded) == len(table) == 710
BASIS = [[int(b) for b in s['basis'].split(',') if b] for s in seeded]
W = [span(b) for b in BASIS]
Z = [[x for x in range(512) if all(PAR[x & b] == 0 for b in bs)] for bs in BASIS]
DIM = [len(b) for b in BASIS]
R3 = [hist(z)[3] for z in Z]                       # matrices of rank three in the annihilator
cert = [int(t['cert_lb']) if t['cert_lb'].isdigit() else None for t in table]
lean = [int(t['lb_used']) if t['lb_used'].isdigit() else None for t in table]
CHANGED = {709: 28, 707: 27, 706: 25, 689: 23, 690: 23, 594: 20, 602: 20}
B = [c if c is not None else 0 for c in cert]
for c, v in CHANGED.items():
    B[c] = v
print('the table B: cert_lb of table_v2.tsv with the changes %s' % CHANGED)
print('   classes without a value in cert_lb: %s' % [c for c in range(710) if cert[c] is None])
print('   classes whose cert_lb is not the value of the Lean table (lb_used): %s'
      % [(c, cert[c], lean[c]) for c in range(710) if cert[c] is not None and cert[c] != lean[c]])
print('   classes of B that are not values of the Lean table: %s'
      % [(c, B[c]) for c in range(710) if B[c] != (lean[c] if lean[c] is not None else 0)])

print()
print('1. the least bound by dimension, and the classes that have it')
for d in range(1, 9):
    cl = [c for c in range(710) if DIM[c] == d]
    low = min(B[c] for c in cl)
    print('   dimension %d: %d classes, least bound %d at the classes %s'
          % (d, len(cl), low, [c for c in cl if B[c] == low][:12]))
print('   the three classes of dimension 1:', [(c, BASIS[c], B[c]) for c in range(710) if DIM[c] == 1])
print('   the classes of dimension 2 by bound:',
      {v: [c for c in range(710) if DIM[c] == 2 and B[c] == v] for v in sorted({B[c] for c in range(710) if DIM[c] == 2})})
print('   the classes of dimension 3 with a bound below 22:', [(c, B[c]) for c in range(710) if DIM[c] == 3 and B[c] < 22])
print('   the classes of dimension 4 with a bound below 20:', [(c, B[c]) for c in range(710) if DIM[c] == 4 and B[c] < 20])

# 2. the transposition of classes
G3 = [c for c in product(range(1, 8), repeat=3) if dim_of(c) == 3]
units = np.zeros((168 * 168, 9), dtype=np.uint16)
g = 0
for P in G3:
    for Q in G3:
        for i in range(3):
            for j in range(3):
                m = 0
                for r in range(3):
                    if P[i] >> r & 1:
                        m |= Q[j] << (3 * r)
                units[g, 3 * i + j] = m
        g += 1
IMG = np.zeros((168 * 168, 512), dtype=np.uint16)
for x in range(1, 512):
    low = x & -x
    IMG[:, x] = IMG[:, x ^ low] ^ units[:, low.bit_length() - 1]
MEMBER, KEY = [], {}
for c in range(710):
    mem = np.zeros(512, dtype=bool)
    mem[W[c]] = True
    MEMBER.append(mem)
    KEY.setdefault((DIM[c], hist(W[c]), hist(Z[c])), []).append(c)


def class_of(basis):
    if not basis:
        return 709
    w = span(basis)
    z = [x for x in range(512) if all(PAR[x & b] == 0 for b in basis)]
    found = []
    for c in KEY[(len(basis), hist(w), hist(z))]:
        ok = MEMBER[c][IMG[:, basis[0]]]
        for b in basis[1:]:
            ok = ok & MEMBER[c][IMG[:, b]]
        if ok.any():
            found.append(c)
    assert len(found) == 1
    return found[0]


TR = [class_of([tr(b) for b in BASIS[c]]) for c in range(710)]
assert all(TR[TR[c]] == c for c in range(710))
diff = [(c, TR[c], B[c], B[TR[c]]) for c in range(710) if c < TR[c] and B[c] != B[TR[c]]]
print()
print('2. the transposition: %d classes are their own transposes, %d are in pairs; pairs with different bounds in B: %s'
      % (sum(TR[c] == c for c in range(710)), sum(TR[c] != c for c in range(710)), diff))
assert not diff

# 3. the caps
E = {9: 1, 11: 1, 13: 1, 14: 1, 15: 1, 16: 1, 17: 1, 18: 2, 19: 1, 20: 2}
print()
print('3. the caps (E(w) as the note proves it)')
rows = []
for w in sorted(E):
    t = 28 - w + E[w]
    low = [c for c in range(710) if DIM[c] >= 1 and B[c] <= t]
    kmin = min(DIM[c] for c in low)
    adm = [c for c in low if DIM[c] <= w - 3 - kmin]
    cap = max((R3[c] for c in adm), default=None)
    top = [c for c in adm if R3[c] == cap]
    dims = sorted(set(DIM[c] for c in adm))
    print('   w = %2d: E = %d, t = %2d, kmin = %d, admissible classes %3d of the dimensions %s, cap %s at the classes %s'
          % (w, E[w], t, kmin, len(adm), dims, cap, top[:10]))
    print('           (class: dimension, bound, matrices of rank three in the annihilator): %s'
          % ' '.join('%d:%d,%d,%d' % (c, DIM[c], B[c], R3[c]) for c in adm))
    rows.append((w, E[w], t, kmin, len(adm), dims, cap, top))
if TEX:
    print()
    print('% rows of the table of caps: w, E, t, kmin, admissible classes, their dimensions, cap')
    for w, e, t, kmin, n, dims, cap, top in rows:
        print('%d & %d & %d & %d & %d & %s & %d \\\\' % (w, e, t, kmin, n, ', '.join(map(str, dims)), cap))
    # Appendix A: every class that is admissible for some weight
    used = {}
    for w in sorted(E):
        t = 28 - w + E[w]
        low = [c for c in range(710) if DIM[c] >= 1 and B[c] <= t]
        kmin = min(DIM[c] for c in low)
        for c in low:
            if DIM[c] <= w - 3 - kmin:
                used.setdefault(c, []).append(w)
    print()
    print('% rows of Appendix A: class, dimension, bound, matrices of rank three in the annihilator, weights')

    def runs(ws):
        out, i = [], 0
        while i < len(ws):
            j = i
            while j + 1 < len(ws) and ws[j + 1] == ws[j] + 1:
                j += 1
            out.append(str(ws[i]) if i == j else '%d--%d' % (ws[i], ws[j]))
            i = j + 1
        return ', '.join(out)

    for c in sorted(used, key=lambda c: (DIM[c], c)):
        print('%d & %d & %d & %d & %s \\\\' % (c, DIM[c], B[c], R3[c], runs(used[c])))
    print('%% %d classes' % len(used))
