#!/usr/bin/env python3
"""gen_sat.py: leaf questions WITH a completion, to test a completion search (a pruning rule must never lose them).

For a class S of <3,3,4> (a subspace of the first-factor space A of 3 x 3 matrices), the schoolbook decomposition
  <3,3,4> = sum_{i,j<3, k<4} E_ij (x) F_jk (x) G_ki
is moved by the element g = (P, Q) of G0 that puts the most of its first factors into S, by the symmetry
(a, b, c) -> (P a Q, Q^-1 b, c P^-1) of Tomar's paper (Section 2); its terms with first factor outside S are a
decomposition of T mod S. Random flips (a (x) b1 (x) c1 + a (x) b2 (x) c2 = a (x) b1 (x) (c1 + c2) + a (x) (b1 + b2) (x) c2,
and the same with the shared factor in the second or third slot) give other decompositions; a term whose factor
becomes 0 is dropped. Every decomposition is checked against T mod S before it is written.

Output, in OUTDIR: qS_c<C>.t (the target, as leafq.py writes it) and sat_c<C>.a (lines "sat<k>: c1 .. cR", the
coset coordinates of the first factors, sorted as leafq.py sorts them: by the 9-bit value, then mapped).
usage: gen_sat.py SEEDED_TSV CLASS N OUTDIR [SEED] [MAXR]
"""
import csv
import os
import random
import sys


def mat_of(v, n, m):                 # bit m*i + j -> entry (i, j)
    return [[(v >> (m * i + j)) & 1 for j in range(m)] for i in range(n)]


def bits_of(M):
    n, m = len(M), len(M[0])
    return sum(M[i][j] << (m * i + j) for i in range(n) for j in range(m))


def mul(A, B):
    return [[sum(A[i][k] & B[k][j] for k in range(len(B))) & 1 for j in range(len(B[0]))] for i in range(len(A))]


def inv(M):
    n = len(M); a = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        pv = next(r for r in range(col, n) if a[r][col])
        a[col], a[pv] = a[pv], a[col]
        for r in range(n):
            if r != col and a[r][col]:
                a[r] = [x ^ y for x, y in zip(a[r], a[col])]
    return [row[n:] for row in a]


def gl3():
    out = []
    for bits in range(512):
        M = mat_of(bits, 3, 3)
        try:
            inv(M); out.append(M)
        except StopIteration:
            pass
    assert len(out) == 168
    return out


def main():
    tab, C, N, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    maxr = int(sys.argv[6]) if len(sys.argv) > 6 else 32
    rnd = random.Random(seed)
    rows = {int(r['idx']): r for r in csv.DictReader(open(tab), delimiter='\t')}
    sb = [int(x) for x in rows[C]['basis'].split(',') if x]
    span = {0}
    for v in sb:
        span |= {x ^ v for x in span}
    # the quotient map of leafq.py
    basis = []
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

    # T mod S as the set of (x, y, z) entries, x in the quotient coordinates
    tp = {}
    for i in range(3):
        for j in range(3):
            for k in range(4):
                lx = lq(1 << (3 * i + j))
                for xp in range(len(comp)):
                    if (lx >> xp) & 1:
                        key = (xp, 4 * j + k, 3 * k + i)
                        tp[key] = tp.get(key, 0) ^ 1
    target = {k for k, v in tp.items() if v}
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, 'qS_c%d.t' % C), 'w') as f:
        for x, y, z in sorted(target):
            f.write('%d %d %d\n' % (x, y, z))
    # the schoolbook terms as (a, b, c) bit masks: a 3x3 (bit 3i+j), b 3x4 (bit 4j+k), c 4x3 (bit 3k+i)
    school = [(1 << (3 * i + j), 1 << (4 * j + k), 1 << (3 * k + i)) for i in range(3) for j in range(3) for k in range(4)]
    G = gl3()
    best = None
    for P in G:
        for Q in G:
            n_in = sum(1 for a, _, _ in school if bits_of(mul(mul(P, mat_of(a, 3, 3)), Q)) in span)
            if best is None or n_in > best[0]:
                best = (n_in, P, Q)
    n_in, P, Q = best
    Qi, Pi = inv(Q), inv(P)
    moved = [(bits_of(mul(mul(P, mat_of(a, 3, 3)), Q)), bits_of(mul(Qi, mat_of(b, 3, 4))), bits_of(mul(mat_of(c, 4, 3), Pi)))
             for a, b, c in school]
    outside = [(a, b, c) for a, b, c in moved if a not in span]

    def check(terms):
        acc = {}
        for a, b, c in terms:
            la = lq(a)
            for xp in range(len(comp)):
                if not (la >> xp) & 1:
                    continue
                for y in range(12):
                    if not (b >> y) & 1:
                        continue
                    for z in range(12):
                        if (c >> z) & 1:
                            acc[(xp, y, z)] = acc.get((xp, y, z), 0) ^ 1
        return {k for k, v in acc.items() if v} == target

    assert check(outside), 'the moved schoolbook terms outside S do not decompose T mod S'
    print('class %d (dim %d): the schoolbook moved puts %d first factors into S; %d terms outside' % (C, len(sb), n_in, len(outside)))
    made = set(); lines = []
    terms = outside[:]
    tries = 0
    while len(lines) < N and tries < 200 * N:
        tries += 1
        for _ in range(rnd.randint(1, 30)):           # a few random flips
            i, j = rnd.sample(range(len(terms)), 2)
            (a1, b1, c1), (a2, b2, c2) = terms[i], terms[j]
            if a1 == a2:
                terms[i], terms[j] = (a1, b1, c1 ^ c2), (a2, b1 ^ b2, c2)
            elif b1 == b2:
                terms[i], terms[j] = (a1 ^ a2, b1, c1), (a2, b2, c1 ^ c2)
            elif c1 == c2:
                terms[i], terms[j] = (a1, b1 ^ b2, c1), (a1 ^ a2, b2, c2)
            terms = [t for t in terms if t[0] and t[1] and t[2]]
            # a first factor that falls into S: the term vanishes mod S, drop it
            terms = [t for t in terms if t[0] not in span]
        if len(terms) > maxr or not check(terms):
            terms = outside[:]
            continue
        prof = tuple(sorted(t[0] for t in terms))
        if prof in made:
            continue
        made.add(prof)
        lines.append('sat%d: ' % (len(lines) + 1) + ' '.join(str(lq(a)) for a in prof))
    with open(os.path.join(out, 'sat_c%d.a' % C), 'w') as f:
        for ln in lines:
            f.write(ln + '\n')
    sizes = sorted({len(ln.split(':')[1].split()) for ln in lines})
    print('wrote %d SAT leaves (term counts %s) after %d tries' % (len(lines), sizes, tries))


main()
