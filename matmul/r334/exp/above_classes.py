#!/usr/bin/env python3
"""above_classes.py SEEDED_TSV CLASS: the classes (of every higher dimension) that have a member which contains the
representative S of CLASS: for each, its dimension, its bound in the table and its transpose partner.  A class W is
above S when g(S) lies in W's representative for some g of G0 = {a -> P a Q}."""
import csv, sys
def mat(v): return [[(v >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
def mask(m): return sum((m[i][j] & 1) << (3 * i + j) for i in range(3) for j in range(3))
def mul(a, b): return [[(a[i][0] & b[0][j]) ^ (a[i][1] & b[1][j]) ^ (a[i][2] & b[2][j]) for j in range(3)] for i in range(3)]
def det(m): return (m[0][0] & (m[1][1] & m[2][2] ^ m[1][2] & m[2][1])) ^ (m[0][1] & (m[1][0] & m[2][2] ^ m[1][2] & m[2][0])) ^ (m[0][2] & (m[1][0] & m[2][1] ^ m[1][1] & m[2][0]))
tab, c = sys.argv[1], int(sys.argv[2])
rows = {int(r['idx']): r for r in csv.DictReader(open(tab), delimiter='\t')}
gl = [mat(v) for v in range(512) if det(mat(v)) == 1]
sb = [int(x) for x in rows[c]['basis'].split(',')]; d = len(sb)
imgs = set()
for p in gl:
    for q in gl:
        imgs.add(tuple(sorted(mask(mul(mul(p, mat(v)), q)) for v in sb)))
imgs = [list(t) for t in imgs]
print('# class %d (dim %d): %d different images of its basis under G0' % (c, d, len(imgs)))
by = {}
for i, r in rows.items(): by.setdefault((r['dim'], r['cls333']), []).append(i)
out = []
for i, r in sorted(rows.items()):
    dd = int(r['dim'])
    if dd <= d or dd >= 9: continue
    piv = []
    for v0 in (int(x) for x in r['basis'].split(',')):
        v = v0
        for p, b in piv:
            if (v >> p) & 1: v ^= b
        p = v.bit_length() - 1
        piv = [(pp, bb ^ v if (bb >> p) & 1 else bb) for pp, bb in piv] + [(p, v)]
    def inside(v):
        for p, b in piv:
            if (v >> p) & 1: v ^= b
        return v == 0
    if any(all(inside(v) for v in im) for im in imgs):
        partner = [x for x in by[(r['dim'], r['cls333'])] if x != i]
        out.append((dd, i, int(r['seeded']), r['kind'], partner[0] if partner else 0))
for dd in (8, 7, 6, 5, 4):
    cs = [o for o in out if o[0] == dd]
    print('dim %d: %d classes above: %s' % (dd, len(cs), ' '.join('%d:%d:%d' % (i, pr, b) for _, i, b, k, pr in cs)))
