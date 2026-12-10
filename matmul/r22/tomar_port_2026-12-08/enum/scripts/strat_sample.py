# strat_sample.py STATEFILE PER_STRATUM_NODES MIN_JOBS SEED OUT
# Strata by reference job size (decades of nodes).  In each stratum, jobs are drawn uniformly without replacement
# until both MIN_JOBS jobs and PER_STRATUM_NODES nodes are reached (or the stratum is used up).
# Writes OUT (job indices), OUT.ref (ix nodes leaves stratum) and prints the strata.
import sys, random, math
st, per, minj, seed, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
strata = {}
for l in open(st):
    a = l.split()
    if len(a) < 3: continue
    ix, n, lf = int(a[0]), int(a[1]), int(a[2])
    k = 0 if n < 1000 else min(5, int(math.log10(n)) - 2)
    strata.setdefault(k, []).append((ix, n, lf))
rng = random.Random(seed); picks = []
names = ['<1e3', '1e3-1e4', '1e4-1e5', '1e5-1e6', '1e6-1e7', '>=1e7']
for k in sorted(strata):
    js = strata[k][:]; rng.shuffle(js); tot = 0; sel = []
    for j in js:
        if len(sel) >= minj and tot >= per: break
        sel.append(j); tot += j[1]
    N = sum(j[1] for j in strata[k]); L = sum(j[2] for j in strata[k])
    print('stratum %d %-8s population jobs %7d nodes %12d leaves %11d | sample jobs %5d nodes %10d' % (k, names[k], len(strata[k]), N, L, len(sel), tot))
    picks += [(j[0], j[1], j[2], k) for j in sel]
with open(out, 'w') as f:
    for p in sorted(picks): f.write('%d\n' % p[0])
with open(out + '.ref', 'w') as f:
    for p in sorted(picks): f.write('%d %d %d %d\n' % p)
print('sample total: %d jobs, %d nodes, %d leaves' % (len(picks), sum(p[1] for p in picks), sum(p[2] for p in picks)))
