#!/usr/bin/env python3
"""planted_gauge.py CSOLVE N SEED WORKDIR [ABITS RLO RHI KMAX] : the rule --gauge on targets with a planted decomposition.

Each instance: R terms (RLO to RHI, default 9 to 16) in groups of 1 to KMAX (4) equal first factors (distinct nonzero
a of ABITS (6) bits per group; fewer bits and more terms give looser instances with larger searches), random
second and third factors (12 bits) that are independent inside every group, so the planted completion has every group
of full rank.  The target is the sum of the terms (not invariant under GL4: the root rule and --pairsym are off, and
the test is of the rule --gauge with Tomar's candidate rules alone).  csolve runs on the first factors without and
with --gauge.  With generic factors the completion is unique up to the changes of basis inside the groups, so the run
with --gauge must find exactly the one in reduced echelon form: any UNSAT with --gauge is an error of the rule.
"""
import os, random, subprocess, sys, collections

def rank(vs):
    bas = {}; r = 0
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h not in bas: bas[h] = v; r += 1; break
            v ^= bas[h]
    return r

def main():
    cs, n, seed, wd = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    bits, rlo, rhi, kmax = (int(x) for x in (sys.argv[5:9] if len(sys.argv) >= 9 else ['6', '9', '16', '4']))
    rng = random.Random(seed)
    os.makedirs(wd, exist_ok=True)
    res = collections.Counter(); nodes = [0, 0]; pats = collections.Counter(); bad = []
    for i in range(n):
        R = rng.randint(rlo, rhi)
        sizes = []
        while sum(sizes) < R:
            k = rng.choice([1, 1, 2, 2, 3, 3, 4, 4, 4] + list(range(5, kmax + 1)) * 2); k = min(k, R - sum(sizes)); sizes.append(k)
            if len(sizes) > (1 << bits) - 1: sizes = []
        avals = rng.sample(range(1, 1 << bits), len(sizes))
        terms = []
        for a, k in zip(avals, sizes):
            while True:
                B = [rng.randrange(1, 4096) for _ in range(k)]; C = [rng.randrange(1, 4096) for _ in range(k)]
                if rank(B) == k and rank(C) == k: break
            terms += [(a, b, c) for b, c in zip(B, C)]
        T = set()
        for a, b, c in terms:
            for x in range(bits):
                if (a >> x) & 1:
                    for y in range(12):
                        if (b >> y) & 1:
                            for z in range(12):
                                if (c >> z) & 1: T ^= {(x, y, z)}
        tf = os.path.join(wd, 't.t'); af = os.path.join(wd, 'i.a')
        open(tf, 'w').write(''.join('%d %d %d\n' % t for t in sorted(T)))
        open(af, 'w').write('p%d: %s\n' % (i, ' '.join(str(t[0]) for t in sorted(terms))))
        out = []
        for g in (0, 1):
            cmd = [cs, tf, af, '--maxnodes', '3000000'] + (['--gauge'] if g else [])
            o = subprocess.run(cmd, capture_output=True, text=True).stdout.strip()
            v = o.split(' ', 1)[0] if o else 'NONE'; nd = int(o.split('| nodes ')[1].split()[0]) if '| nodes ' in o else 0
            ver = ('verified 1' in o) if v == 'SAT' else True
            out.append((v, nd, ver)); nodes[g] += nd
        res[(out[0][0], out[1][0])] += 1
        pats[tuple(sorted(sizes, reverse=True))] += 1
        if out[1][0] not in ('SAT', 'ABORT') or not out[1][2] or not out[0][2]:
            bad.append((i, sizes, out)); open(os.path.join(wd, 'bad_%d.t' % i), 'w').write(open(tf).read()); open(os.path.join(wd, 'bad_%d.a' % i), 'w').write(open(af).read())
        if (i + 1) % 100 == 0: print('after %d: verdicts (without, with) %s; nodes %d and %d; errors %d' % (i + 1, dict(res), nodes[0], nodes[1], len(bad)), flush=True)
    print('instances %d: verdicts (without --gauge, with --gauge): %s' % (n, dict(res)))
    print('nodes without %d, with %d; group patterns %d different, the commonest %s' % (nodes[0], nodes[1], len(pats), pats.most_common(4)))
    print('errors (with --gauge neither SAT nor over the limit, or a completion that fails its check): %d %s' % (len(bad), bad[:3]))
    print('planted done')

main()
