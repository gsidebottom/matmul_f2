#!/usr/bin/env python3
"""trcheck.py IP_G IP_H LEAVES_G LEAVES_H : the leaves of a complete profile search under the group G of an IP and
under the group H = G + tG that iptr.py writes (the transposition added) are the same set of profiles.

Checks: every leaf of the G run is the least sequence of its G-orbit and no two are in one G-orbit; the same for the
H run and H; and the G-orbits inside the H-orbits of the H leaves (for a leaf y: the orbits of y and of t y) are
exactly the G leaves.  Leaves are lines of coset representatives (the searches' --out format)."""
import sys


def read_ip(p):
    lines = open(p).read().split('\n')
    n = int(lines[0].split()[3]); reps = [int(x) for x in lines[1].split()]
    gi = next(i for i, l in enumerate(lines) if l.startswith('G '))
    m = int(lines[gi].split()[1])
    return n, reps, [tuple(int(x) for x in lines[gi + 1 + g].split()) for g in range(m)]


def read_leaves(p, idx):
    out = []
    for l in open(p):
        if l.startswith('#') or not l.strip(): continue
        out.append(tuple(sorted(idx[int(x)] for x in l.split())))
    return out


def canon(x, grp): return min(tuple(sorted(g[l] for l in x)) for g in grp)


def main():
    n, reps, G = read_ip(sys.argv[1]); n2, reps2, H = read_ip(sys.argv[2])
    assert n == n2 and reps == reps2 and len(H) == 2 * len(G) and H[:len(G)] == G
    idx = {r: i for i, r in enumerate(reps)}
    LG = read_leaves(sys.argv[3], idx); LH = read_leaves(sys.argv[4], idx)
    ok = True
    cg = [canon(x, G) for x in LG]
    if cg != LG: print('FAIL: %d leaves of the G run are not the least of their G-orbit' % sum(1 for a, b in zip(cg, LG) if a != b)); ok = False
    if len(set(cg)) != len(cg): print('FAIL: two leaves of the G run in one G-orbit'); ok = False
    ch = [canon(y, H) for y in LH]
    if ch != LH: print('FAIL: %d leaves of the H run are not the least of their H-orbit' % sum(1 for a, b in zip(ch, LH) if a != b)); ok = False
    if len(set(ch)) != len(ch): print('FAIL: two leaves of the H run in one H-orbit'); ok = False
    t = H[len(G)]
    inside = set(); fixed = 0
    for y in LH:
        a = canon(y, G); b = canon(tuple(sorted(t[l] for l in y)), G)
        fixed += (a == b); inside.add(a); inside.add(b)
    if inside != set(cg):
        print('FAIL: the G-orbits inside the H leaves (%d) are not the G leaves (%d): %d only in H, %d only in G'
              % (len(inside), len(cg), len(inside - set(cg)), len(set(cg) - inside))); ok = False
    print('%s: group %d -> %d; leaves %d under G, %d under H (%d of them equal to their transpose up to G; 2 x %d - %d = %d)'
          % ('ok' if ok else 'FAIL', len(G), len(H), len(LG), len(LH), fixed, len(LH), fixed, 2 * len(LH) - fixed))
    sys.exit(0 if ok else 1)


main()
