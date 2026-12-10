#!/usr/bin/env python3
"""Inspect an occupation IP of Tomar's lineenum (R, N, rows C, group G): label caps, orbits, row statistics."""
import sys
from collections import Counter


def rank3(a):
    rows = [(a >> (3 * i)) & 7 for i in range(3)]
    r = 0
    for bit in (4, 2, 1):
        piv = None
        for i in range(r, 3):
            if rows[i] & bit:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(3):
            if i != r and rows[i] & bit:
                rows[i] ^= rows[r]
        r += 1
    return r


def main():
    path = sys.argv[1]
    order_file = sys.argv[2] if len(sys.argv) > 2 else None
    f = open(path)
    h = f.readline().split()
    R, N = int(h[1]), int(h[3])
    vecs = [int(x) for x in f.readline().split()]
    assert len(vecs) == N
    ub = [R] * N
    nrows = Counter()
    G = []
    for line in f:
        if line[0] == 'C':
            t = line.split()
            k, cap, n = int(t[1]), int(t[2]), int(t[3])
            if n == 1:
                ub[int(t[4])] = min(ub[int(t[4])], max(0, cap))
            else:
                nrows[(k, cap)] += 1
        elif line[0] == 'G':
            ng = int(line.split()[1])
            for _ in range(ng):
                G.append([int(x) for x in f.readline().split()])
            break
    print(f"R {R} N {N} rows {sum(nrows.values())} group {len(G)}")
    # orbits of labels
    seen = [-1] * N
    orbits = []
    for l in range(N):
        if seen[l] < 0:
            orb = sorted(set(P[l] for P in G))
            for x in orb:
                seen[x] = len(orbits)
            orbits.append(orb)
    span = None
    # the quotient: which element of A spans E?  the xor of the two members of a coset is not visible here;
    # print rank of the representative and of the representative + 1 (E = <e11> for the point)
    for i, orb in enumerate(orbits):
        l = orb[0]
        caps = Counter(ub[x] for x in orb)
        rk = Counter((rank3(vecs[x]), rank3(vecs[x] ^ 1)) for x in orb)
        print(f"orbit {i}: size {len(orb)}, labels {orb[0]}..{orb[-1]}{'' if orb[-1]-orb[0]+1==len(orb) else ' (not contiguous)'}, "
              f"cap {dict(caps)}, ranks of (rep, rep+e11) {dict(rk)}, first reps {[vecs[x] for x in orb[:4]]}")
    if order_file:
        order = [int(x) for x in open(order_file).read().split()]
        print("order by orbit:", [seen[l] for l in order][:N:1].__repr__()[:0], end='')
        runs = []
        for l in order:
            o = seen[l]
            if runs and runs[-1][0] == o:
                runs[-1][1] += 1
            else:
                runs.append([o, 1])
        print("order as runs of (orbit, count):", runs)


main()
