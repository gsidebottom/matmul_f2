# est_rem.py DIR: the leaves of the jobs of class 619 not yet started, estimated from the finished sub-jobs of the
# same parent (the first three entries of the prefix), with a bootstrap inside each parent; and the leaf rate of the
# checker in windows of its first run
import sys, random, collections
D = sys.argv[1]
fr = {}
for l in open(D + '/frontier3.txt'):
    a = l.split()
    fr[int(a[0])] = a[1]
st = {}
for l in open(D + '/state.txt'):
    a = l.split()
    st[int(a[0])] = (int(a[1]), int(a[2]), float(a[3]))
sub = {j: p for j, p in fr.items() if j >= 1378}
par = lambda p: ','.join(p.split(',')[:3])
done = collections.defaultdict(list); rem = collections.Counter()
for j, p in sub.items():
    if j in st: done[par(p)].append(st[j][1])
    else: rem[par(p)] += 1
nd = sum(len(v) for v in done.values()); nr = sum(rem.values())
alld = [x for v in done.values() for x in v]
print('sub-jobs: %d done (%.3e leaves), %d not started; old jobs done %d (%.3e leaves)' % (
    nd, sum(alld), nr, sum(1 for j in st if j < 1378), sum(st[j][1] for j in st if j < 1378)))
gm = sum(alld) / len(alld)
def est(rs):
    tot = 0.0
    for p, r in rem.items():
        v = done.get(p)
        if v and len(v) >= 3:
            if rs is None: m = sum(v) / len(v)
            else:
                s = [v[rs.randrange(len(v))] for _ in range(len(v))]; m = sum(s) / len(s)
        else: m = gm
        tot += r * m
    return tot
e0 = est(None)
rs = random.Random(1)
bs = sorted(est(rs) for _ in range(400))
q = lambda f: bs[int(f * (len(bs) - 1))]
print('remaining leaves: point %.3e; bootstrap 5%% %.3e, 50%% %.3e, 95%% %.3e; global ratio %.3e' % (
    e0, q(0.05), q(0.5), q(0.95), nr * gm))
top = sorted(rem, key=lambda p: -rem[p] * (sum(done[p]) / len(done[p]) if done.get(p) else gm))[:8]
for p in top:
    v = done.get(p, [])
    print('  parent %-10s done %5d (%.3e leaves, largest %.3e), not started %5d, est %.3e' % (
        p, len(v), sum(v), max(v) if v else 0, rem[p], rem[p] * (sum(v) / len(v) if v else gm)))
# the leaf rate of the checker: t= lines of the first run (the last run of the log ends at its 'end t=' line)
runs = []; cur = []
for l in open(D + '/leafcheck.log'):
    if l.startswith('t='):
        a = l.split(); t = float(a[0][2:-1]); lv = int(a[2])
        if cur and t < cur[-1][0]: runs.append(cur); cur = []
        cur.append((t, lv))
if cur: runs.append(cur)
r1 = runs[-2] if len(runs) >= 2 else runs[-1]
print('checker runs in the log: %d; the first run of q7: %.1f h, %.3e leaves, %.1f M leaves/h on average' % (
    len(runs), r1[-1][0] / 3600, r1[-1][1], r1[-1][1] / r1[-1][0] * 3.6e-3))
w = 6 * 3600; k = 0; out = []
while k < len(r1):
    t0, l0 = r1[k]; m = k
    while m + 1 < len(r1) and r1[m + 1][0] - t0 < w: m += 1
    t1, l1 = r1[m]
    if t1 > t0: out.append('%.0f-%.0f h: %.0f M/h' % (t0 / 3600, t1 / 3600, (l1 - l0) / (t1 - t0) * 3.6e-3))
    k = m + 1
print('  by 6 h windows: ' + '; '.join(out))
