# strat_report.py REFSTATE SAMPLE.ref RUN/st.txt RUN/run.log
# Per stratum: the sample's nodes and leaves here against the reference, seconds here (the job's wall time on its
# thread) and in the reference state file, and the estimate for the whole population of the reference file:
# population nodes x (sample seconds / sample nodes).
import sys, math, re
refstate, sref, st, log = sys.argv[1:5]
names = ['<1e3', '1e3-1e4', '1e4-1e5', '1e5-1e6', '1e6-1e7', '>=1e7']
def strat(n): return 0 if n < 1000 else min(5, int(math.log10(n)) - 2)
pop = {}; refsec = {}
for l in open(refstate):
    a = l.split()
    if len(a) < 4: continue
    ix, n, lf, sec = int(a[0]), int(a[1]), int(a[2]), float(a[3]); k = strat(n)
    p = pop.setdefault(k, [0, 0, 0, 0.0]); p[0] += 1; p[1] += n; p[2] += lf; p[3] += sec
    refsec[ix] = sec
samp = {}
for l in open(sref):
    a = l.split(); samp[int(a[0])] = (int(a[1]), int(a[2]), int(a[3]))
got = {}
for l in open(st):
    a = l.split()
    if len(a) == 4: got[int(a[0])] = (int(a[1]), int(a[2]), float(a[3]))
missing = [ix for ix in samp if ix not in got]
agg = {}
leafbad = 0; nodebad = 0
for ix, (n, lf, k) in samp.items():
    if ix not in got: continue
    g = got[ix]; a = agg.setdefault(k, [0, 0, 0, 0, 0, 0.0, 0.0])
    a[0] += 1; a[1] += n; a[2] += lf; a[3] += g[0]; a[4] += g[1]; a[5] += g[2]; a[6] += refsec[ix]
    if g[1] != lf: leafbad += 1
    if g[0] != n: nodebad += 1
print('sample jobs %d, finished %d, missing %d; jobs with different leaves %d, with different nodes %d' % (len(samp), len(got), len(missing), leafbad, nodebad))
print('%-8s %6s %12s %12s %11s %11s %9s %9s %8s %8s | %13s %10s' % ('stratum', 'jobs', 'ref nodes', 'nodes here', 'ref leaves', 'leaves here', 's here', 's ref', 'us/n', 'us/n ref', 'pop nodes', 'est CPU-h'))
tot_est = 0; tot_pop = 0; tot_ref = 0
for k in sorted(pop):
    p = pop[k]; a = agg.get(k)
    if not a or a[3] == 0: print('%-8s no sample' % names[k]); continue
    us = 1e6 * a[5] / a[3]; usr = 1e6 * a[6] / a[1]; est = p[1] * us / 1e6 / 3600
    tot_est += est; tot_pop += p[1]; tot_ref += p[3] / 3600
    print('%-8s %6d %12d %12d %11d %11d %9.1f %9.1f %8.2f %8.2f | %13d %10.2f' % (names[k], a[0], a[1], a[3], a[2], a[4], a[5], a[6], us, usr, p[1], est))
print('population of the reference file: %d nodes; estimate here %.1f CPU-h (%.2f us/node); reference seconds sum %.1f h (%.2f us/node)' % (tot_pop, tot_est, 3.6e9 * tot_est / tot_pop, tot_ref, 3.6e9 * tot_ref / tot_pop))
txt = open(log).read()
m = re.search(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys', txt)
tn = sum(g[0] for g in got.values())
if m: print('process: %.1f s real, %.1f s user, %.1f s sys; %d nodes in finished jobs -> %.2f us/node of user CPU' % (float(m.group(1)), float(m.group(2)), float(m.group(3)), tn, 1e6 * float(m.group(2)) / max(1, tn)))
for pat in ('PACKLP', 'EXIT', 'DONE frontier'):
    for l in txt.splitlines():
        if pat in l: print(l[:200])
