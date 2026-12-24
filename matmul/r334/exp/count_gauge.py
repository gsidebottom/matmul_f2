#!/usr/bin/env python3
"""count_gauge.py CSOLVE_COUNT N SEED WORKDIR : the number of all completions with and without --gauge.

Planted targets as planted_gauge.py (6-bit first factors, 8 to 13 terms, groups of 1 to 4 equal first factors, at most
one group of 4, and a product of the factors below of at most 3,000).  The test build of csolve counts every completion (CSOLVE_COUNTALL=1).  Without the rule a group of
k terms with matrix M of rank k appears once for every basis of its column space up to the order of the terms:
|GL_k(F2)| / k! times (1, 3, 28, 840 for k = 1..4).  With the rule it appears once.  So for every instance
  completions without --gauge = completions with --gauge x product over the groups of |GL_k| / k!
(when every completion has groups of full rank, which holds for generic factors).  A rule that lost a completion, or
kept two of one class, breaks the equation.

CSOLVE_COUNT is a test build of csolve.rs with a counter (not in the committed sources, so that they are the sources
of the programs of the queue).  In ccore.rs: a field `pub countall: bool, pub nsol: u64` of Solver, set in new() to
`std::env::var("CSOLVE_COUNTALL").is_ok()` and 0; `self.nsol = 0;` in begin(); and in dfs_from, where all terms are
assigned and the residuals are zero, `if self.countall { self.nsol += 1; return; }` before `self.found = true`.  In
csolve.rs: `if s.countall { line.push_str(&format!(" | completions {}", s.nsol)); }` after the result line is made.
"""
import os, random, subprocess, sys, collections
F = {1: 1, 2: 3, 3: 28, 4: 840}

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
    rng = random.Random(seed); os.makedirs(wd, exist_ok=True)
    ok = bad = skipped = 0; multi = 0; facs = collections.Counter(); badl = []; tn = [0, 0]
    env = dict(os.environ, CSOLVE_COUNTALL='1')
    for i in range(n):
        R = rng.randint(8, 13); sizes = []
        while sum(sizes) < R:
            k = rng.choice([1, 1, 2, 2, 2, 3, 3] + ([4] if 4 not in sizes else [])); k = min(k, R - sum(sizes)); sizes.append(k)
        fac0 = 1
        for k in sizes: fac0 *= F[k]
        if fac0 > 3000: continue          # the count without the rule must stay small enough to enumerate
        avals = rng.sample(range(1, 64), len(sizes)); terms = []
        for a, k in zip(avals, sizes):
            while True:
                B = [rng.randrange(1, 4096) for _ in range(k)]; C = [rng.randrange(1, 4096) for _ in range(k)]
                if rank(B) == k and rank(C) == k: break
            terms += [(a, b, c) for b, c in zip(B, C)]
        T = set()
        for a, b, c in terms:
            for x in range(6):
                if (a >> x) & 1:
                    for y in range(12):
                        if (b >> y) & 1:
                            for z in range(12):
                                if (c >> z) & 1: T ^= {(x, y, z)}
        tf = os.path.join(wd, 't.t'); af = os.path.join(wd, 'i.a')
        open(tf, 'w').write(''.join('%d %d %d\n' % t for t in sorted(T)))
        open(af, 'w').write('p%d: %s\n' % (i, ' '.join(str(t[0]) for t in sorted(terms))))
        fac = 1
        for k in sizes: fac *= F[k]
        res = []
        for g in (0, 1):
            o = subprocess.run([cs, tf, af, '--maxnodes', '8000000'] + (['--gauge'] if g else []), capture_output=True, text=True, env=env).stdout.strip()
            v = o.split(' ', 1)[0] if o else 'NONE'
            ns = int(o.split('| completions ')[1].split()[0]) if '| completions ' in o else -1
            nd = int(o.split('| nodes ')[1].split()[0]) if '| nodes ' in o else 0
            res.append((v, ns, nd)); tn[g] += nd
        if res[0][0] == 'ABORT' or res[1][0] == 'ABORT': skipped += 1; continue
        facs[fac] += 1
        if res[1][1] > 1: multi += 1
        if res[1][1] >= 1 and res[0][1] == res[1][1] * fac: ok += 1
        else:
            bad += 1; badl.append((i, sizes, fac, res))
            open(os.path.join(wd, 'bad_%d.t' % i), 'w').write(open(tf).read()); open(os.path.join(wd, 'bad_%d.a' % i), 'w').write(open(af).read())
        if (i + 1) % 100 == 0: print('after %d: equation holds %d, fails %d, over the node limit %d' % (i + 1, ok, bad, skipped), flush=True)
    print('instances %d: the equation holds in %d, fails in %d; over the node limit (not counted) %d' % (n, ok, bad, skipped))
    print('instances with more than one completion with --gauge: %d; factors from %d to %d (%d different); nodes without %d, with %d' % (multi, min(facs), max(facs), len(facs), tn[0], tn[1]))
    print('failures: %s' % badl[:4])
    print('count done')

main()
