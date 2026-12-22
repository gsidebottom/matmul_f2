#!/usr/bin/env python3
"""iptr.py IP SEEDED334 CLASS OUT : add the transposition to the symmetry group of a profile IP of <3,3,4>.

The map (a, b, c) -> (a^T, c^T, b^T) fixes the tensor of <3,3,4> (Tomar's paper states it and does not use it; his
classes of subspaces are the orbits of G0 = {a -> P a Q}, 710 of them, which fall into 282 classes equal to their
transposes and 214 pairs).  For a subspace S whose class is equal to its transpose there are P, Q with P S^T Q = S,
and t(a) = P a^T Q is a symmetry of T mod S that is not in the stabilizer of S in G0.  The IP of S (labels: the
nonzero cosets of S; rows: the subspaces above S with their caps) then has the group H = G + tG of twice the order,
if the caps of a class and of its transpose are equal.

This program does not trust that: it finds t, writes it as a permutation of the labels, and checks on the file itself
  - that t maps every row of the IP onto a row with the same cap (every row; the group of the file: a sample),
  - that t is not in the group of the file, that t t is, and that t g t^-1 is for every g (so H is a group),
and only then writes OUT with the group H.  If the class is not equal to its transpose, or t is already in the
group, it says so and writes nothing (exit 3).

IP format (mkipS9, ip334): "R L N n", the n coset representatives (9-bit vectors, bit 3i+j = entry (i, j)), rows
"C dim cap k l1 .. lk", "G m" and m permutations of the labels (line g, entry l: the image of label l).
"""
import sys


def gl3():
    out = []
    for r0 in range(1, 8):
        for r1 in range(1, 8):
            if r1 == r0: continue
            for r2 in range(1, 8):
                if r2 in (r0, r1, r0 ^ r1): continue
                out.append((r0, r1, r2))
    return out


def mat(v): return [(v >> (3 * i)) & 7 for i in range(3)]          # rows as 3-bit masks, bit j = column j


def vec(rows): return rows[0] | (rows[1] << 3) | (rows[2] << 6)


def transpose(v):
    w = 0
    for i in range(3):
        for j in range(3):
            if (v >> (3 * i + j)) & 1: w |= 1 << (3 * j + i)
    return w


def mul(a, b):                                                     # a, b: rows as masks; row i of a b = XOR of the rows j of b with a[i][j] = 1
    out = []
    for i in range(3):
        r = 0
        for j in range(3):
            if (a[i] >> j) & 1: r ^= b[j]
        out.append(r)
    return out


def span(basis):
    s = {0}
    for b in basis: s |= {x ^ b for x in s}
    return s


def main():
    ipf, seeded, cls, outf = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    basis = None
    with open(seeded) as f:
        head = f.readline().rstrip('\n').split('\t')
        for line in f:
            r = line.rstrip('\n').split('\t')
            if int(r[head.index('idx')]) == cls: basis = [int(x) for x in r[head.index('basis')].split(',')]
    if basis is None: sys.exit('class %d not in %s' % (cls, seeded))
    S = span(basis)
    with open(ipf) as f: lines = f.read().split('\n')
    h = lines[0].split(); assert h[0] == 'R' and h[2] == 'N', lines[0]
    n = int(h[3]); reps = [int(x) for x in lines[1].split()]; assert len(reps) == n
    lab = {}
    for a, r in enumerate(reps):
        for s in S:
            assert (r ^ s) not in lab and (r ^ s) not in S, 'the representatives are not distinct cosets of the class'
            lab[r ^ s] = a
    assert len(lab) + len(S) == 512, 'the labels are not all nonzero cosets of the class'
    rows = {}; nrows = 0; gi = None
    for i in range(2, len(lines)):
        p = lines[i].split()
        if not p: continue
        if p[0] == 'C':
            k = int(p[3]); ls = frozenset(int(x) for x in p[4:4 + k]); assert len(ls) == k and len(p) == 4 + k
            cap = int(p[2])
            assert rows.get(ls, cap) == cap, 'two rows with the same labels and different caps'
            rows[ls] = cap; nrows += 1
        elif p[0] == 'G': gi = i; break
    assert gi is not None, 'no group in the IP'
    m = int(lines[gi].split()[1]); G = [tuple(int(x) for x in lines[gi + 1 + g].split()) for g in range(m)]
    assert all(len(g) == n and sorted(g) == list(range(n)) for g in G), 'a line of the group is not a permutation'
    Gset = set(G); assert len(Gset) == m
    # t: a -> P a^T Q with P S^T Q = S
    ST = [transpose(b) for b in basis]
    found = None
    L = gl3()
    for P in L:
        PS = [mul(P, mat(b)) for b in ST]
        for Q in L:
            if all(vec(mul(x, Q)) in S for x in PS): found = (P, Q); break
        if found: break
    if not found:
        print('class %d: its transpose is in another class; no symmetry added' % cls); sys.exit(3)
    P, Q = found
    t = []
    for r in reps:
        w = vec(mul(mul(P, mat(transpose(r))), Q))
        assert w in lab, 't maps a label into the class'
        t.append(lab[w])
    t = tuple(t); assert sorted(t) == list(range(n)), 't is not a permutation of the labels'
    # checks on the file
    bad = 0
    for ls, cap in rows.items():
        im = frozenset(t[l] for l in ls)
        if rows.get(im) != cap: bad += 1
    if bad: sys.exit('class %d: t maps %d of %d rows onto no row with the same cap: no symmetry of this IP' % (cls, bad, len(rows)))
    step = max(1, m // 3)
    for g in G[::step]:
        for ls, cap in rows.items():
            assert rows.get(frozenset(g[l] for l in ls)) == cap, 'an element of the group of the file does not keep the rows'
    if t in Gset:
        print('class %d: the transposition acts as an element of the group of the IP; nothing to add' % cls); sys.exit(3)
    tinv = [0] * n
    for a, b in enumerate(t): tinv[b] = a
    assert tuple(t[t[a]] for a in range(n)) in Gset, 't t is not in the group'
    for g in G: assert tuple(t[g[tinv[a]]] for a in range(n)) in Gset, 't g t^-1 is not in the group'
    coset = [tuple(t[g[a]] for a in range(n)) for g in G]
    assert len(set(coset)) == m and not (set(coset) & Gset)
    with open(outf, 'w') as f:
        f.write('\n'.join(lines[:gi]) + '\n')
        f.write('G %d\n' % (2 * m))
        for g in G + coset: f.write(' '.join(map(str, g)) + '\n')
    print('class %d: t(a) = P a^T Q with P = %s, Q = %s (rows as bit masks); %d labels, %d rows (%d distinct), every row kept with its cap; group %d -> %d; wrote %s'
          % (cls, P, Q, n, nrows, len(rows), m, 2 * m, outf))


main()
