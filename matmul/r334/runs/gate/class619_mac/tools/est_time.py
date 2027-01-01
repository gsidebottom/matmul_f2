# est_time.py DIR ORDER: the search time of the sub-jobs of class 619 not yet done, estimated from the wall seconds of
# the finished sub-jobs of the same parent (state.txt: ix nodes leaves sec); and the jobs that run now (started, not done)
import sys, random, collections
D, O = sys.argv[1], sys.argv[2]
fr = {}
for l in open(D + '/frontier3.txt'):
    a = l.split(); fr[int(a[0])] = a[1]
st = {}
for l in open(D + '/state.txt'):
    a = l.split(); st[int(a[0])] = (int(a[1]), int(a[2]), float(a[3]))
order = [int(x) for x in open(O).read().split()]
pos = {j: i for i, j in enumerate(order)}
par = lambda p: ','.join(p.split(',')[:3])
sub = {j: p for j, p in fr.items() if j >= 1378}
done = collections.defaultdict(list); rem = collections.defaultdict(list)
for j, p in sub.items():
    (done if j in st else rem)[par(p)].append(j)
lastdone = max(pos[j] for j in st if j >= 1378)
running = sorted((pos[j], j) for js in rem.values() for j in js if pos[j] < lastdone)
print('last position of a finished sub-job: %d of %d; not done before it (running): %d' % (lastdone, len(order), len(running)))
for p_, j in running: print('  running: job %5d at position %5d, prefix %s' % (j, p_, sub[j]))
allsec = [st[j][2] for js in done.values() for j in js]
gm = sum(allsec) / len(allsec)
def est(rs, skip_running):
    tot = 0.0
    for p, js in rem.items():
        n = len([j for j in js if not (skip_running and pos[j] < lastdone)])
        v = [st[j][2] for j in done.get(p, [])]
        if len(v) >= 3:
            if rs is not None: v = [v[rs.randrange(len(v))] for _ in range(len(v))]
            m = sum(v) / len(v)
        else: m = gm
        tot += n * m
    return tot
for skip in (False, True):
    e0 = est(None, skip); rs = random.Random(1); bs = sorted(est(rs, skip) for _ in range(400))
    q = lambda f: bs[int(f * (len(bs) - 1))]
    print('%s: sum of job seconds point %.3e (%.1f h on 12 threads); bootstrap 5%% %.1f h, 50%% %.1f h, 95%% %.1f h' % (
        'not started only' if skip else 'not done (running ones at the parent mean)', e0, e0 / 12 / 3600,
        q(0.05) / 12 / 3600, q(0.5) / 12 / 3600, q(0.95) / 12 / 3600))
print('finished sub-jobs: %d, sum of seconds %.3e (%.1f h on 12 threads), mean %.0f s, largest %.0f s' % (
    len(allsec), sum(allsec), sum(allsec) / 12 / 3600, gm, max(allsec)))
top = sorted(rem, key=lambda p: -len(rem[p]) * (sum(st[j][2] for j in done[p]) / len(done[p]) if done.get(p) else gm))[:8]
for p in top:
    v = [st[j][2] for j in done.get(p, [])]
    print('  parent %-8s done %4d (mean %7.0f s, largest %7.0f s), not done %4d, est %.1f h on 12 threads' % (
        p, len(v), sum(v) / len(v) if v else 0, max(v) if v else 0, len(rem[p]), len(rem[p]) * (sum(v) / len(v) if v else gm) / 12 / 3600))
