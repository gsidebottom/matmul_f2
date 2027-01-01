#!/usr/bin/env python3
"""weights_check.py : an independent recomputation of the possible weights of a rank-one test of the square slot of
<3,4,4> at length 32 and of the caps (S22 of ../ANALYSIS.md, rows B and D), from the rules S18 to S21 as the
session that prepares the paper on <3,3,4> read them (2027-01-01).  It shares no code with the scripts of the folder
above.   python3 -E weights_check.py TOMAR_INPUTS ROUTE_TXT [C=V,...]
The weight 9 is taken out when only the classes 594 and 602 allow it (S21, proved on paper)."""
import csv, re, sys
from itertools import product
from pathlib import Path
import numpy as np

inputs, route = Path(sys.argv[1]), Path(sys.argv[2])
over = dict((int(a.split('=')[0]), int(a.split('=')[1])) for a in sys.argv[3].split(',')) if len(sys.argv) > 3 else {}
N = 32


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
BASIS = [[int(b) for b in s['basis'].split(',') if b] for s in seeded]
W = [span(b) for b in BASIS]
Z = [[x for x in range(512) if all(PAR[x & b] == 0 for b in bs)] for bs in BASIS]
DIM = [len(b) for b in BASIS]
WH = [hist(w) for w in W]
ZH = [hist(z) for z in Z]
lb = [int(t['cert_lb']) if t['cert_lb'].isdigit() else 0 for t in table]
for line in route.read_text().splitlines():
    f = line.split()
    if f and f[0] == 'raise':
        lb[int(f[1])] = int(re.search(r'_L(\d+)\.txt$', f[2]).group(1)) + 1
    elif f and f[0] == 'tr':
        lb[int(f[1])] = max(lb[int(f[1])], lb[int(f[2])])
lb[709] = 28
lb[706] = 24
lb[689] = 23            # the transpose of class 690 (cert_lb 23)
for c, v in over.items():
    lb[c] = v
print('bounds of 706 707 708 709 689 690 594 602 379:', [lb[c] for c in (706, 707, 708, 709, 689, 690, 594, 602, 379)])
print('least bound by dimension:', {d: min(lb[c] for c in range(710) if DIM[c] == d) for d in range(10)})
for d in (1, 2, 3, 4, 5):
    low = sorted((lb[c], c) for c in range(710) if DIM[c] == d)[:6]
    print('   dimension %d, the lowest bounds (bound, class):' % d, low)

# the transposition of classes, to see whether the bounds are the same on both sides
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
MEMBER = []
KEY = {}
for c in range(710):
    mem = np.zeros(512, dtype=bool)
    mem[W[c]] = True
    MEMBER.append(mem)
    KEY.setdefault((DIM[c], WH[c], ZH[c]), []).append(c)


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
diff = [(c, TR[c], lb[c], lb[TR[c]]) for c in range(710) if c < TR[c] and lb[c] != lb[TR[c]]]
print('classes that are their own transposes: %d; pairs of transposed classes with different bounds: %s'
      % (sum(TR[c] == c for c in range(710)), diff))
lbs = [max(lb[c], lb[TR[c]]) for c in range(710)]      # a bound of a class holds for its transposes too


def griesmer_len(k, d):
    return sum(-(-d // (1 << i)) for i in range(k))


def limits(minw):
    """m_r: the most terms of one projection of rank r (S14): |J| <= 28 - lb + e, e tests of weight >= minw in J."""
    out = {}
    for r, pc in ((1, 706), (2, 707), (3, 708)):
        best = 0
        for j in range(1, 40):
            emax = max(e for e in range(5) if griesmer_len(e, minw) <= j and 3 * e <= j)
            if j <= 28 - lbs[pc] + emax:
                best = j
        out[r] = best
    return out


def e_max(w, ws):
    e = 1
    if any(a in ws and (w - a) in ws and not (a == 5 and w - a == 5) for a in range(1, w // 2 + 1)) and 6 <= w:
        e = 2
        ok3 = False
        for m0 in range(w + 1):
            for m1 in range(w + 1 - m0):
                for m2 in range(w + 1 - m0 - m1):
                    m3 = w - m0 - m1 - m2
                    s = [m0 + m1, m2 + m3, m0 + m2, m1 + m3, m0 + m3, m1 + m2]
                    if all(v in ws for v in s) and s.count(5) <= 1:
                        ok3 = True
        if ok3 and 9 <= w:
            e = 3
            if 12 <= w:
                e = 4                      # no finer test for dimension 4
    return e


ws = set(range(5, N + 1))
while True:
    lim = limits(min(ws))
    adm = {}
    for w in sorted(ws):
        e = e_max(w, ws)
        side = [c for c in range(710) if 1 <= DIM[c] <= w - 3 and lbs[c] <= 28 - w + e
                and w <= sum(lim[r] * WH[c][r] for r in (1, 2, 3))]
        if not side:
            continue
        kmin = min(DIM[c] for c in side)
        keep = [c for c in side if DIM[c] + kmin <= w - 3]
        if keep:
            adm[w] = (e, keep)
    if 9 in adm and set(adm[9][1]) <= {594, 602} and 'keep9' not in sys.argv:
        del adm[9]                          # S21: the weight 9 with the classes 594 and 602 is excluded on paper
    if set(adm) == ws:
        break
    ws = set(adm)
print('limits on equal projections of rank 1, 2, 3:', lim)
print('possible weights:', sorted(adm))
print('caps:', {w: max(ZH[c][3] for c in adm[w][1]) for w in sorted(adm)})
for w in sorted(adm)[:6]:
    e, keep = adm[w]
    print('   weight %d: e <= %d, %d classes, dimensions %s, classes with the cap: %s'
          % (w, e, len(keep), sorted(set(DIM[c] for c in keep)),
             [c for c in keep if ZH[c][3] == max(ZH[x][3] for x in keep)][:8]))
