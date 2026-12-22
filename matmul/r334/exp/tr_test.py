#!/usr/bin/env python3
"""tr_test.py SEEDED_TSV [N] [SEED] : the transposition (a, b, c) -> (a^T, c^T, b^T) on explicit decompositions.

Tomar's paper names this map as a symmetry of the tensor T of <3,3,4> that his route does not use.  The profile
searches here use it (iptr.py), so this test checks it on the object itself, in the bit conventions of this folder
(a: 3 x 3, bit 3i+j; b: 3 x 4, bit 4j+k; c: 4 x 3, bit 3k+i; T = sum E_ij (x) F_jk (x) G_ki):

 1. N decompositions of T (the schoolbook moved by a random element of G0, then random flips as in gen_sat.py; each
    multiplied out and compared with T), each transposed term by term and multiplied out again: equal to T.
 2. For each class S of a list (planes in a pair, planes equal to their transpose, the two points, a line): P, Q with
    P S^T Q = S' where S' is the representative of the class of S^T (S' = S when the class is its own transpose);
    the terms with first factor outside S of each decomposition are a decomposition of T mod S (checked); mapped by
    (a, b, c) -> (P a^T Q, Q^-1 c^T, b^T P^-1) they are a decomposition of T mod S' of the same length (checked:
    the sum differs from T by an element of S' (x) B (x) C).
"""
import csv
import random
import sys


def mat_of(v, n, m): return [[(v >> (m * i + j)) & 1 for j in range(m)] for i in range(n)]


def bits_of(M):
    n, m = len(M), len(M[0])
    return sum(M[i][j] << (m * i + j) for i in range(n) for j in range(m))


def mul(A, B): return [[sum(A[i][k] & B[k][j] for k in range(len(B))) & 1 for j in range(len(B[0]))] for i in range(len(A))]


def tp(M): return [[M[i][j] for i in range(len(M))] for j in range(len(M[0]))]


def inv(M):
    n = len(M); a = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        pv = next(r for r in range(col, n) if a[r][col])
        a[col], a[pv] = a[pv], a[col]
        for r in range(n):
            if r != col and a[r][col]: a[r] = [x ^ y for x, y in zip(a[r], a[col])]
    return [row[n:] for row in a]


def gl3():
    out = []
    for v in range(512):
        M = mat_of(v, 3, 3)
        r = [M[i][0] | (M[i][1] << 1) | (M[i][2] << 2) for i in range(3)]
        if r[0] and r[1] and r[1] != r[0] and r[2] and r[2] not in (r[0], r[1], r[0] ^ r[1]): out.append(M)
    return out


def tensor(terms):                    # D[x][y] = mask over z, for a-bit x, b-bit y
    D = [[0] * 12 for _ in range(9)]
    for a, b, c in terms:
        for x in range(9):
            if (a >> x) & 1:
                for y in range(12):
                    if (b >> y) & 1: D[x][y] ^= c
    return D


def schoolbook():
    out = []
    for i in range(3):
        for j in range(3):
            for k in range(4):
                out.append((1 << (3 * i + j), 1 << (4 * j + k), 1 << (3 * k + i)))
    return out


def move(terms, P, Q):                # (a, b, c) -> (P a Q, Q^-1 b, c P^-1)
    Qi, Pi = inv(Q), inv(P)
    return [(bits_of(mul(mul(P, mat_of(a, 3, 3)), Q)), bits_of(mul(Qi, mat_of(b, 3, 4))), bits_of(mul(mat_of(c, 4, 3), Pi))) for a, b, c in terms]


def transposed(terms):                # (a, b, c) -> (a^T, c^T, b^T)
    return [(bits_of(tp(mat_of(a, 3, 3))), bits_of(tp(mat_of(c, 4, 3))), bits_of(tp(mat_of(b, 3, 4)))) for a, b, c in terms]


def flips(terms, rng, n):
    t = [list(x) for x in terms]
    for _ in range(n):
        s = rng.randrange(3); i, j = rng.sample(range(len(t)), 2)
        if t[i][s] != t[j][s]: continue
        u, v = [q for q in range(3) if q != s]
        # x (x) p1 (x) q1 + x (x) p2 (x) q2 = x (x) p1 (x) (q1 + q2) + x (x) (p1 + p2) (x) q2   (slots u, v)
        t[i][v] ^= t[j][v]; t[j][u] ^= t[i][u]
        t = [x for x in t if x[0] and x[1] and x[2]]
    return [tuple(x) for x in t]


def span(basis):
    s = {0}
    for b in basis: s |= {x ^ b for x in s}
    return s


def perp(S):                          # the functionals (9-bit masks) that vanish on S
    return [f for f in range(512) if all(bin(f & s).count('1') % 2 == 0 for s in S)]


def equal_mod(D, T, Sperp):           # D + T in S (x) B (x) C: every functional of S-perp kills the difference
    E = [[D[x][y] ^ T[x][y] for y in range(12)] for x in range(9)]
    for f in Sperp:
        for y in range(12):
            m = 0
            for x in range(9):
                if (f >> x) & 1: m ^= E[x][y]
            if m: return False
    return True


def main():
    seeded = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 200; rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    rows = list(csv.DictReader(open(seeded), delimiter='\t'))
    basis = {int(r['idx']): [int(x) for x in r['basis'].split(',') if x] for r in rows}
    c333 = {int(r['idx']): r['cls333'] for r in rows}
    T = tensor(schoolbook()); G = gl3(); assert len(G) == 168
    decs = []
    for n in range(N):
        d = flips(move(schoolbook(), rng.choice(G), rng.choice(G)), rng, rng.randrange(0, 400))
        assert tensor(d) == T, 'a test decomposition is not one of T'
        decs.append(d)
    bad = sum(1 for d in decs if tensor(transposed(d)) != T)
    lens = sorted(len(d) for d in decs)
    print('1. %d decompositions of T (%d to %d terms), each transposed term by term: %d are not decompositions of T%s'
          % (N, lens[0], lens[-1], bad, '' if bad == 0 else '  FAIL'))
    fail = bad > 0
    for c in (658, 672, 660, 686, 685, 659, 677, 683, 619, 610, 707, 708, 706, 690):
        S = span(basis[c]); ST = [bits_of(tp(mat_of(b, 3, 3))) for b in basis[c]]
        cands = [d for d in basis if c333[d] == c333[c]]
        found = None
        for P in G:
            PS = [mul(P, mat_of(b, 3, 3)) for b in ST]
            for Q in G:
                im = [bits_of(mul(x, Q)) for x in PS]
                for d in cands:
                    Sd = span(basis[d])
                    if all(v in Sd for v in im): found = (P, Q, d); break
                if found: break
            if found: break
        assert found, 'no class for the transpose of class %d' % c
        P, Q, d = found; S2 = span(basis[d]); Pi, Qi = inv(P), inv(Q)
        p1, p2 = perp(S), perp(S2)
        nb = 0; ln = []
        for dec in decs:
            part = [t for t in dec if t[0] not in S]
            assert equal_mod(tensor(part), T, p1), 'the terms outside S are not a decomposition of T mod S'
            img = [(bits_of(mul(mul(P, tp(mat_of(a, 3, 3))), Q)), bits_of(mul(Qi, tp(mat_of(cc, 4, 3)))), bits_of(mul(tp(mat_of(b, 3, 4)), Pi))) for a, b, cc in part]
            assert all(t[0] not in S2 for t in img)
            if not equal_mod(tensor(img), T, p2): nb += 1
            ln.append(len(part))
        # a control: the same terms WITHOUT the swap of the second and third factors must fail (else the check is blind)
        ctl = 0
        for dec in decs[:20]:
            part = [t for t in dec if t[0] not in S]
            img = [(bits_of(mul(mul(P, tp(mat_of(a, 3, 3))), Q)), b, cc) for a, b, cc in part]
            if equal_mod(tensor(img), T, p2): ctl += 1
        print('2. class %d (dim %d) -> class %d%s: %d decompositions of T mod S (%d to %d terms) mapped: %d fail%s; control without the swap of b and c: %d of 20 pass%s'
              % (c, len(basis[c]), d, ' (itself)' if d == c else '', N, min(ln), max(ln), nb, '' if nb == 0 else '  FAIL', ctl, '' if ctl == 0 else '  (control passes: check is weak)'))
        fail = fail or nb > 0 or ctl > 0
    print('FAIL' if fail else 'all ok')
    sys.exit(1 if fail else 0)


main()
