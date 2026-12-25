#!/usr/bin/env python3
"""tight_rows.py SEEDED_TSV CLASS IP_FILE LEAVES [DIMS]: for leaves of a raise of a class (lines of 9-bit labels), the
rows of the IP that are full (terms = cap), by dimension, each with the class of its space and the bound of Tomar's
table.  It shows which classes a costly leaf leans on: a raise of such a class lowers the cap and removes the leaf.
DIMS (e.g. "3" or "3,4"): only the rows of these dimensions.  Written for the leaves over the time limit of class 619
(2026-12-24: full rows of the classes 137, 150 of dimension 5 and 45, 52 of dimension 6).  Plain Python: the classes
of one dimension take about half a minute of CPU time (every class under the 28,224 maps of G0), so give DIMS for a
point IP (417,198 rows; 3 for its planes)."""
import csv, sys, collections
def mat(v): return [[(v >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
def mask(m): return sum((m[i][j] & 1) << (3 * i + j) for i in range(3) for j in range(3))
def mul(a, b): return [[(a[i][0] & b[0][j]) ^ (a[i][1] & b[1][j]) ^ (a[i][2] & b[2][j]) for j in range(3)] for i in range(3)]
def det(m): return (m[0][0] & (m[1][1] & m[2][2] ^ m[1][2] & m[2][1])) ^ (m[0][1] & (m[1][0] & m[2][2] ^ m[1][2] & m[2][0])) ^ (m[0][2] & (m[1][0] & m[2][1] ^ m[1][1] & m[2][0]))
tab, c, ipf, lf = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
dims = set(int(x) for x in sys.argv[5].split(',')) if len(sys.argv) > 5 else None
rows = {int(r['idx']): r for r in csv.DictReader(open(tab), delimiter='\t')}
gl = [mat(v) for v in range(512) if det(mat(v)) == 1]
bi = [[mask(mul(mul(p, mat(1 << k)), q)) for k in range(9)] for p in gl for q in gl]
def rref(rs):
    rs = list(rs); r = 0
    for bit in range(8, -1, -1):
        piv = -1
        for i in range(r, len(rs)):
            if (rs[i] >> bit) & 1: piv = i; break
        if piv < 0: continue
        rs[r], rs[piv] = rs[piv], rs[r]
        for i in range(len(rs)):
            if i != r and (rs[i] >> bit) & 1: rs[i] ^= rs[r]
        r += 1
    return rs[:r]
def canon(basis):
    best = None
    bits = [[k for k in range(9) if (v >> k) & 1] for v in basis]
    for b9 in bi:
        rs = []
        for bs in bits:
            w = 0
            for k in bs: w ^= b9[k]
            rs.append(w)
        rs = rref(rs)
        key = 0
        for i, v in enumerate(rs): key |= v << (9 * i)
        if best is None or key < best: best = key
    return best
sb = [int(x) for x in rows[c]['basis'].split(',')]
cls = {}
def class_of(vs):
    basis = rref(sb + list(vs)); d = len(basis)
    if d not in cls:
        cls[d] = {canon([int(x) for x in r['basis'].split(',')]): i for i, r in rows.items() if int(r['dim']) == d}
    return cls[d][canon(basis)], d
ip = open(ipf).read().split('\n')
labels = [int(x) for x in ip[1].split()]
prow = []
for l in ip:
    if l.startswith('C '):
        t = l.split()
        if dims is None or int(t[1]) in dims: prow.append((int(t[1]), int(t[2]), [int(x) for x in t[4:]]))
idx = {v: i for i, v in enumerate(labels)}
for n, l in enumerate(open(lf)):
    v = [int(x) for x in l.split()]
    if not v: continue
    cnt = collections.Counter(idx[x] for x in v)
    print('leaf %d: %s' % (n + 1, ' '.join(map(str, v))))
    full = collections.defaultdict(list)
    for d, cap, labs in prow:
        s = sum(cnt.get(k, 0) for k in labs)
        if s == cap: full[d].append((cap, labs))
        assert s <= cap
    for d in sorted(full):
        seen = collections.Counter()
        for cap, labs in full[d]:
            k, dd = class_of([labels[i] for i in labs])
            seen[(k, int(rows[k]['seeded']), cap)] += 1
        print('   dimension %d: %d full rows: %s' % (d, len(full[d]), ', '.join('class %d (table %d, cap %d) x%d' % (k[0], k[1], k[2], n) for k, n in sorted(seen.items(), key=lambda kv: -kv[1])[:10])))
