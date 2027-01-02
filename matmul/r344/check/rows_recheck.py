#!/usr/bin/env python3
"""rows_recheck.py : numeric tests of statements of ../ROWS.md, written on 2027-01-01 by the session that prepares
the papers, for its reading of that document.  It shares no code with the scripts of the folder above.

  python3 -I rows_recheck.py TOMAR_INPUTS [ROUTE_TXT]

T1  S35 (e): N_i(a,b) N_j(b-i,c) = N_j(b,c) N_i(a,b-j) for the three formats and all ranks, and the same for the
    pairs of the previous slot, N_j(c,a) N_i(a-j,b) = N_i(a,b) N_j(c,a-i).  Also by a direct count of the pairs
    (T, T') with T T' = 0 for the small format (2,3,2).
T3  S34, display (23), on random sets of labels (no decomposition is needed): the number of the sets of d labels
    whose sum has rank r, by a direct count and by the formula.
T4  S36, display (25), as a statement of linear algebra: for a random subspace D of M(p,q) and m random linear
    forms on it, the sum over y in D of K_s(rank y) P_d(weight y; m) equals |D| times the number of the pairs
    (M, S) with <M, y> = <lambda_S, y> on D.  The decomposition enters (25) only through "D is a subspace of the
    kernel" and "the labels are linear forms on it".
T5  S42 and S44: the rules (34) to (36) exactly as ROWS.md writes them (no clause on words of weight 5, no rule
    (kernels)), with my own code, on two tables: Tomar's cert_lb with the six values 709 = 28, 707 = 27,
    706 = 25, 689 = 23, 594 = 602 = 20, and (with ROUTE_TXT) cert_lb with the route of the verified run and the
    same values for 706, 689, 594, 602.  Expected: the table of S44 for the cases K and D.
"""
import csv
import random
import re
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path


def mat_rank(bits, n, m):
    rows = [(bits >> (m * r)) & ((1 << m) - 1) for r in range(n)]
    rank = 0
    for col in range(m):
        piv = next((r for r in range(rank, n) if rows[r] >> col & 1), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(n):
            if r != rank and rows[r] >> col & 1:
                rows[r] ^= rows[rank]
        rank += 1
    return rank


@lru_cache(maxsize=None)
def ranks(n, m):
    return [mat_rank(x, n, m) for x in range(1 << (n * m))]


@lru_cache(maxsize=None)
def count(n, m):
    """N_r(n,m) for r = 0..min(n,m)."""
    if n == 0 or m == 0:
        return (1,)
    out = [0] * (min(n, m) + 1)
    for r in ranks(n, m):
        out[r] += 1
    return tuple(out)


def N(r, n, m):
    c = count(n, m)
    return c[r] if 0 <= r < len(c) else 0


@lru_cache(maxsize=None)
def chars(n, m):
    """K[r][j] = the sum of (-1)^<M,T_j> over the M of rank r, T_j = j ones on the diagonal."""
    k = min(n, m)
    diag = [sum(1 << (m * t + t) for t in range(j)) for j in range(k + 1)]
    out = [[0] * (k + 1) for _ in range(k + 1)]
    rk = ranks(n, m)
    for bits in range(1 << (n * m)):
        for j in range(k + 1):
            out[rk[bits]][j] += -1 if bin(bits & diag[j]).count('1') & 1 else 1
    return out


def P(d, v, m):
    return sum((-1) ** t * comb(v, t) * comb(m - v, d - t) for t in range(max(0, d + v - m), min(v, d) + 1))


def par(x):
    return bin(x).count('1') & 1


def t1():
    bad = 0
    for a, b, c in ((3, 4, 4), (4, 4, 3), (4, 3, 4)):
        for i in range(1, min(a, b) + 1):
            for j in range(0, min(b, c) + 1):
                if N(i, a, b) * N(j, b - i, c) != N(j, b, c) * N(i, a, b - j):
                    bad += 1
            for j in range(0, min(c, a) + 1):
                if N(j, c, a) * N(i, a - j, b) != N(i, a, b) * N(j, c, a - i):
                    bad += 1
    # a direct count for the format (2,3,2): T in M(2,3), T' in M(3,2), T T' = 0
    a, b, c = 2, 3, 2
    direct = {}
    for T in range(1 << (a * b)):
        rows = [(T >> (b * r)) & ((1 << b) - 1) for r in range(a)]
        for Tp in range(1 << (b * c)):
            cols = [sum(((Tp >> (c * s + k)) & 1) << s for s in range(b)) for k in range(c)]
            if all(par(r & col) == 0 for r in rows for col in cols):
                key = (ranks(a, b)[T], ranks(b, c)[Tp])
                direct[key] = direct.get(key, 0) + 1
    for (i, j), n in direct.items():
        if n != N(i, a, b) * N(j, b - i, c) or n != N(j, b, c) * N(i, a, b - j):
            bad += 1
    print('T1 (S35 e): the two products are equal for the three formats and all ranks, and they are the direct '
          'count for the format (2,3,2) (%d pairs of ranks): %s' % (len(direct), 'ok' if bad == 0 else 'FAILED %d' % bad))
    return bad


def t3(rng):
    bad, cases = 0, 0
    for (a, b, n) in ((3, 4, 7), (3, 4, 8), (4, 3, 7), (4, 4, 6), (2, 3, 9)):
        size = a * b
        labels = [rng.randrange(1 << size) for _ in range(n)]
        if n > 2:
            labels[1] = labels[0]                       # two equal labels
            labels[2] = 0                               # a zero label
        rk, K = ranks(a, b), chars(a, b)
        k = min(a, b)
        direct = [[0] * (n + 1) for _ in range(k + 1)]
        for d in range(n + 1):
            for S in combinations(range(n), d):
                x = 0
                for s in S:
                    x ^= labels[s]
                direct[rk[x]][d] += 1
        hist = {}
        for T in range(1, 1 << size):
            w = sum(par(l & T) for l in labels)
            hist[(rk[T], w)] = hist.get((rk[T], w), 0) + 1
        for r in range(k + 1):
            for d in range(n + 1):
                right = N(r, a, b) * comb(n, d) + sum(t * K[r][i] * P(d, w, n) for (i, w), t in hist.items())
                cases += 1
                if right != (1 << size) * direct[r][d]:
                    bad += 1
    print('T3 (S34, display 23): %d pairs (r, d) on 5 random sets of labels, with equal labels and a zero label: %s'
          % (cases, 'ok' if bad == 0 else 'FAILED %d' % bad))
    return bad


def t4(rng):
    bad, cases, zero_sides = 0, 0, 0
    for (p, q) in ((3, 3), (2, 4), (3, 4), (4, 2), (1, 4), (4, 1), (3, 2)):
        size = p * q
        rk, K = ranks(p, q), chars(p, q)
        kk = min(p, q)
        for rep in range(3):
            dimD = rng.randrange(1, min(size, 6) + 1)
            basis = []
            while len(basis) < dimD:                    # a random subspace D of M(p,q)
                v = rng.randrange(1, 1 << size)
                span = {0}
                for bvec in basis:
                    span |= {x ^ bvec for x in span}
                if v not in span:
                    basis.append(v)
            D = [0]
            for bvec in basis:
                D += [x ^ bvec for x in D]
            m = rng.randrange(3, 8)
            forms = [rng.randrange(1 << size) for _ in range(m)]     # the labels, as linear forms <L, y>
            # left side of (25)
            for s in range(kk + 1):
                for d in range(m + 1):
                    left = sum(K[s][rk[y]] * P(d, sum(par(L & y) for L in forms), m) for y in D)
                    # the count: pairs (M, S) with <M + lambda_S, y> = 0 on a basis of D
                    sig_m = {}
                    for M in range(1 << size):
                        if rk[M] == s:
                            key = tuple(par(M & bvec) for bvec in basis)
                            sig_m[key] = sig_m.get(key, 0) + 1
                    pairs = 0
                    for S in combinations(range(m), d):
                        x = 0
                        for t in S:
                            x ^= forms[t]
                        pairs += sig_m.get(tuple(par(x & bvec) for bvec in basis), 0)
                    cases += 1
                    if left != len(D) * pairs or left < 0:
                        bad += 1
                    if left == 0:
                        zero_sides += 1
    print('T4 (S36, display 25): %d cases (s, d) on 21 random subspaces with random forms: the sum is |D| times '
          'the count, and it is >= 0 (%d of the sums are 0): %s' % (cases, zero_sides, 'ok' if bad == 0 else 'FAILED %d' % bad))
    return bad


# ---- T5: the rules (34) to (36) -------------------------------------------------------------------------------
def rank3(x):
    return mat_rank(x, 3, 3)


def span(basis):
    out = [0]
    for b in basis:
        out = out + [b ^ x for x in out]
    return out


def read_table(inputs):
    with open(inputs / 'seeded334.tsv', newline='') as f:
        seeded = list(csv.DictReader(f, delimiter='\t'))
    with open(inputs / 'table_v2.tsv', newline='') as f:
        table = list(csv.DictReader(f, delimiter='\t'))
    assert len(seeded) == len(table) == 710
    rk = ranks(3, 3)
    dim, wh, zh3, cert = [], [], [], []
    for s, t in zip(seeded, table):
        basis = [int(b) for b in s['basis'].split(',') if b]
        w = span(basis)
        z = [x for x in range(512) if all(par(x & b) == 0 for b in basis)]
        dim.append(len(basis))
        wh.append([sum(1 for x in w if rk[x] == r) for r in range(4)])
        zh3.append(sum(1 for x in z if rk[x] == 3))
        cert.append(int(t['cert_lb']) if t['cert_lb'].isdigit() else 0)
    return dim, wh, zh3, cert


def G(m, dmin, kmax):
    k, total = 0, 0
    while k < kmax:
        total += -(-dmin // (1 << k))
        if total > m:
            break
        k += 1
    return k


def rules(dim, wh, zh3, lb, start, n=32):
    def code(w, e, ws):
        if e == 1:
            return True
        if e == 2:
            return any(a in ws and (w - a) in ws for a in range(1, w))
        for m0 in range(w + 1):
            for m1 in range(w + 1 - m0):
                for m2 in range(w + 1 - m0 - m1):
                    m3 = w - m0 - m1 - m2
                    if all(x in ws for x in (m0 + m1, m0 + m2, m0 + m3, m1 + m2, m1 + m3, m2 + m3)):
                        return True
        return False

    def E(w, ws):
        e = 1
        while e < 4 and 3 * (e + 1) <= w and code(w, e + 1, ws):
            e += 1
        return e

    ws = set(start)
    steps = 0
    while True:
        steps += 1
        lim = {}
        for r, pc in ((1, 706), (2, 707), (3, 708)):
            j = 0
            while j + 1 <= n and j + 1 <= n - 4 - lb[pc] + G(j + 1, min(ws), 4):
                j += 1
            lim[r] = j
        adm = {}
        for w in sorted(ws):
            side = [c for c in range(710) if 1 <= dim[c] <= w - 3
                    and w <= sum(lim[r] * wh[c][r] for r in (1, 2, 3))
                    and lb[c] <= n - w - 4 + E(w, ws)]
            if not side:
                continue
            kmin = min(dim[c] for c in side)
            keep = [c for c in side if dim[c] + kmin <= w - 3]
            if keep:
                adm[w] = keep
        if set(adm) == ws:
            break
        ws = set(adm)
    caps = {w: max(zh3[c] for c in adm[w]) for w in sorted(adm)}
    return sorted(ws), (lim[1], lim[2], lim[3]), caps, steps


def t5(inputs, route):
    dim, wh, zh3, cert = read_table(inputs)
    expect = {
        'K': (set([9, 11] + list(range(13, 33))), (3, 1, 2),
              dict([(9, 0), (11, 6), (13, 4)] + [(w, 1) for w in range(14, 19)] + [(w, 0) for w in range(19, 33)])),
        'D': (set([11] + list(range(13, 33))), (3, 1, 2),
              dict([(11, 6), (13, 4)] + [(w, 1) for w in range(14, 18)] + [(w, 0) for w in range(18, 33)])),
    }
    tables = []
    lb = list(cert)
    for c, v in ((709, 28), (707, 27), (706, 25), (689, 23), (594, 20), (602, 20)):
        lb[c] = v
    tables.append(('cert_lb with six changed values', lb))
    if route:
        lb2 = list(cert)
        for line in Path(route).read_text().splitlines():
            f = line.split()
            if f and f[0] == 'raise':
                lb2[int(f[1])] = int(re.search(r'_L(\d+)\.txt$', f[2]).group(1)) + 1
            elif f and f[0] == 'tr':
                lb2[int(f[1])] = max(lb2[int(f[1])], lb2[int(f[2])])
        for c, v in ((709, 28), (706, 25), (689, 23), (594, 20), (602, 20)):
            lb2[c] = v
        tables.append(('cert_lb with the route of the verified run', lb2))
    bad = 0
    for name, table in tables:
        for case, start in (('K', range(5, 33)), ('D', [w for w in range(5, 33) if w != 9])):
            ws, lim, caps, steps = rules(dim, wh, zh3, table, start)
            ok = (set(ws), lim, caps) == expect[case]
            bad += not ok
            print('T5 (S42, S44) %s, case %s: %d steps; weights %s.., limits %s, caps %s: %s'
                  % (name, case, steps, ws[:4], lim, {w: caps[w] for w in sorted(caps) if w <= 20},
                     'the table of S44' if ok else 'NOT the table of S44'))
    # a control: with the class 706 at 24 the weight 5 must stay
    lb3 = list(tables[0][1])
    lb3[706] = 24
    ws, lim, caps, steps = rules(dim, wh, zh3, lb3, range(5, 33))
    ok = 5 in ws and lim[0] == 5
    bad += not ok
    print('T5 control, class 706 at 24: the weight 5 stays and the limit m_1 is %d: %s' % (lim[0], 'ok' if ok else 'FAILED'))
    return bad


def main():
    inputs = Path(sys.argv[1])
    route = sys.argv[2] if len(sys.argv) > 2 else None
    rng = random.Random(344)
    bad = t1() + t3(rng) + t4(rng) + t5(inputs, route)
    print('RESULT: %s' % ('every test passed' if bad == 0 else '%d tests FAILED' % bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
