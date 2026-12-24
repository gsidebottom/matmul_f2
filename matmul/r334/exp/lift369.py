#!/usr/bin/env python3
"""lift369.py IP619 IP369 COMPLETIONS369 OUT: the leaves of plane class 619 at L = 24 that have the label of class 369
four times and can have a completion.

Class 619 is S = span(1, 10, 272); its label v0 = 2 gives S + <v0> = span(1, 2, 8, 272), the representative of class
369, whose rank is 20 (Tomar's bound, and the 20-term decompositions that the search of class 369 at L = 20 finds).
In a decomposition of T mod S with 24 terms of which four have the first factor in v0 + S, the other 20 terms reduce
to a decomposition of T mod (S + <v0>) with 20 terms: their first factors modulo v0 are a profile of class 369 at
L = 20 with a completion, so an image under the group of the IP of class 369 of a SAT leaf of its search.  This script
lists, for every such profile, the leaves of class 619 that reduce to it (each of its labels lifts to two labels of
class 619) and keep every row of IP619, with four times the label v0.  Output: one leaf a line, 24 raw labels (the
representatives of IP619), sorted."""
import sys

def reducer(basis):
    piv = []
    for v0 in basis:
        v = v0
        for p, b in piv:
            if (v >> p) & 1: v ^= b
        assert v
        p = v.bit_length() - 1
        piv = [(pp, bb ^ v if (bb >> p) & 1 else bb) for pp, bb in piv] + [(p, v)]
    pset = {p for p, _ in piv}
    comp = [x for x in range(9) if x not in pset]
    def lq(a):
        for p, b in piv:
            if (a >> p) & 1: a ^= b
        return sum(1 << i for i, x in enumerate(comp) if (a >> x) & 1)
    return lq

lq619 = reducer([1, 10, 272]); lq369 = reducer([1, 2, 8, 272])
ip = open(sys.argv[1]).read().split('\n')
L = int(ip[0].split()[1]); raw = [int(x) for x in ip[1].split()]; n = len(raw)
assert L == 24 and n == 63 and sorted(lq619(r) for r in raw) == list(range(1, 64))
i0 = raw.index(2); assert lq369(2) == 0
rows = []
for ln in ip[2:]:
    f = ln.split()
    if f and f[0] == 'C': rows.append((int(f[2]), [int(v) for v in f[4:]])); assert len(f) == 4 + int(f[3])
of_label = [[] for _ in range(n)]
for k, (cap, mem) in enumerate(rows):
    for i in mem: of_label[i].append(k)
caps = [c for c, _ in rows]
lifts = {}                       # coset of class 369 -> the two labels of class 619 above it
for i, r in enumerate(raw):
    if i != i0: lifts.setdefault(lq369(r), []).append(i)
assert sorted(lifts) == list(range(1, 32)) and all(len(v) == 2 for v in lifts.values())
ip9 = open(sys.argv[2]).read().split('\n')
raw9 = [int(x) for x in ip9[1].split()]; y9 = [lq369(r) for r in raw9]
assert sorted(y9) == list(range(1, 32))
gi = next(i for i, l in enumerate(ip9) if l.startswith('G ')); ng = int(ip9[gi].split()[1])
perms = [[int(x) for x in ip9[gi + 1 + k].split()] for k in range(ng)]
idx9 = {y: i for i, y in enumerate(y9)}
sat = set(); nsat = 0
for ln in open(sys.argv[3]):
    if ln.startswith('SAT'):
        nsat += 1
        ii = [idx9[lq369(int(x))] for x in ln.split('|')[0].split()[1:]]
        assert len(ii) == 20
        for p in perms: sat.add(tuple(sorted(y9[p[i]] for i in ii)))
    else: assert not ln.strip() or ln.startswith('ABORT') is False, 'a leaf of class 369 without a verdict'
cnt = [0] * len(rows)
def add(i, d):
    ok = True
    for k in of_label[i]:
        cnt[k] += d
        if cnt[k] > caps[k]: ok = False
    return ok
out = set(); tried = 0
for prof in sorted(sat):
    ys = sorted(set(prof)); mult = [prof.count(y) for y in ys]
    for k in range(len(cnt)): cnt[k] = 0
    okb = True
    for _ in range(4): okb = add(i0, 1) and okb
    assert okb, 'four times the label of class 369 breaks a row'
    cur = [i0] * 4
    def rec(j):
        global tried
        if j == len(ys): out.add(tuple(sorted(raw[i] for i in cur))); return
        a, b = lifts[ys[j]]; m = mult[j]
        for ka in range(m + 1):          # ka copies of a, m - ka of b
            tried += 1
            seq = [a] * ka + [b] * (m - ka); ok = True; done = 0
            for i in seq:
                done += 1
                if not add(i, 1): ok = False; break
            if ok:
                cur.extend(seq); rec(j + 1); del cur[len(cur) - m:]
            for i in seq[:done]: add(i, -1)
    rec(0)
with open(sys.argv[4], 'w') as f:
    for lf in sorted(out): f.write(' '.join(map(str, lf)) + '\n')
print('class 369: %d SAT leaves, group of order %d, %d profiles; class 619: %d leaves with four times the label 2 that reduce to one of them and keep the %d rows (%d partial lifts tried)' % (nsat, ng, len(sat), len(out), len(rows), tried))
