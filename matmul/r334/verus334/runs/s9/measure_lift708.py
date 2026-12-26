#!/usr/bin/env python3
"""The summary of runs/s9/measure_lift708.sh: python3 -I measure_lift708.py WORK  (prints the summary)."""
import os
import re
import sys

W = sys.argv[1]
MAXNODES = 2000000       # the default --maxnodes of rank334 and raise_v
C8 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'runs', 'raise4', 'c708_L26')


def tm(path):
    """user + system seconds, cycles, wall seconds of one /usr/bin/time -l file (None if missing)."""
    if not os.path.exists(path):
        return None
    t = open(path).read()
    m = re.search(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys', t)
    if not m:
        return None
    c = re.search(r'(\d+)\s+cycles elapsed', t)
    return dict(real=float(m.group(1)), cpu=float(m.group(2)) + float(m.group(3)), cyc=int(c.group(1)) if c else 0)


def rd(path, default=None):
    return open(path).read().strip() if os.path.exists(path) else default


def lines(path):
    return [l for l in open(path) if l.strip() and l.endswith('\n')] if os.path.exists(path) else []


def norm(ls):
    return sorted(' '.join(sorted(l.split(), key=int)) for l in ls)


def q(xs, f):
    return xs[min(len(xs) - 1, int(f * len(xs)))] if xs else 0


p = print
state = {}
for l in open(os.path.join(C8, 'state.txt')):
    a = l.split()
    if len(a) == 4:
        state[a[0]] = (int(a[1]), int(a[2]), float(a[3]))
log = open(os.path.join(W, 'measure.log')).read().splitlines()
p('Measurement of lift mode on class 708 at L = 26 (runs/s9/measure_lift708.sh; work folder %s)' % os.path.basename(os.path.normpath(W)))
p('run: %s to %s; %s' % (log[0][:8], log[-1][:8], log[0][9:]))
units = []
for l in open(os.path.join(W, 'units.txt')):
    uid, kind, job, pre, wt = l.split()
    rc = rd(os.path.join(W, 'units', uid + '.rc'), '?')
    units.append(dict(uid=uid, kind=kind, job=job, pre=pre, w=float(wt), rc=rc,
                      t=tm(os.path.join(W, 'units', uid + '.time')), lv=len(lines(os.path.join(W, 'units', uid + '.lv')))))
U = {u['uid']: u for u in units}
strata = [('job ' + l.split()[0], l.split()[0]) for l in open(os.path.join(W, 'big.txt'))] + [('small jobs', None)]
p('')
p('1. the units and the unverified profile search (one thread each; a unit over the time limit ends with rc 124 and')
p('   only some of its leaves):')
for name, job in strata:
    us = [u for u in units if (u['job'] == job if job else u['kind'] == 'small')]
    fin = [u for u in us if u['rc'] == '0']
    s = 'sub-jobs' if job else 'jobs'
    line = '   %s: %d %s, %d ended, %d over the time limit; %d leaves (%d in the ended ones); CPU %.0f s' % (
        name, len(us), s, len(fin), sum(1 for u in us if u['rc'] == '124'), sum(u['lv'] for u in us),
        sum(u['lv'] for u in fin), sum(u['t']['cpu'] for u in us if u['t']))
    if job:
        nsub = sum(1 for l in open(os.path.join(W, 'sub_%s.txt' % job)) if l.strip())
        jn, jl, js = state[job]
        el = sum(u['w'] * u['lv'] for u in fin)
        line += '\n     of %d sub-jobs; the job in state.txt: %d leaves, %.0f s; the ended sub-jobs scaled up: %.0f leaves, %.0f s' % (
            nsub, jl, js, el, sum(u['w'] * u['t']['cpu'] for u in fin if u['t']))
    p(line)
p('')
# the completion searches
idx = [l.strip() for l in open(os.path.join(W, 'lv_index.txt'))]
n = len(idx)
rows = {m: [None] * n for m in 'nlg'}
tms = {}
for m in 'nlg':
    tl = []
    for s in range(4):
        ii = [i for i in range(n) if (i + 1) % 4 == s]
        out = [l for l in open(os.path.join(W, 'ks_%s%d.out' % (m, s))) if not l.startswith('TOTAL')]
        for i, l in zip(ii, out):
            v = l.split()[0]
            nm = re.search(r'\| nodes (\d+)', l)
            rows[m][i] = (v, int(nm.group(1)) if nm else -1)
        tl.append(tm(os.path.join(W, 'ks_%s%d.time' % (m, s))))
    tms[m] = dict(cpu=sum(t['cpu'] for t in tl if t), cyc=sum(t['cyc'] for t in tl if t))
lc = tm(os.path.join(W, 'lc.time'))
missing = sum(1 for m in 'nlg' for r in rows[m] if r is None)
p('2. the completion searches on %d leaves (at most %s of a unit, at random); lines missing in the outputs: %d' % (
    n, log[0].split('CAP ')[-1], missing))
p('   the unverified leaf checker (the run\'s settings): %s; CPU %.0f s' % (rd(os.path.join(W, 'lc.out'), '').splitlines()[0][:200] if rd(os.path.join(W, 'lc.out')) else '?', lc['cpu'] if lc else 0))
names = {'n': 'normal, without the rule', 'l': 'lift mode', 'g': 'normal, with the rule'}
for m in 'nlg':
    vs = {}
    for r in rows[m]:
        if r:
            vs[r[0]] = vs.get(r[0], 0) + 1
    p('   verified, %s: %s; nodes %d; CPU %.0f s, %.3g cycles' % (
        names[m], ', '.join('%s %d' % kv for kv in sorted(vs.items())), sum(r[1] for r in rows[m] if r), tms[m]['cpu'], tms[m]['cyc']))
p('   lift mode / normal without the rule: CPU %.3f, cycles %.3f; with the rule / without: CPU %.3f, cycles %.3f' % (
    tms['l']['cpu'] / tms['n']['cpu'], tms['l']['cyc'] / tms['n']['cyc'], tms['g']['cpu'] / tms['n']['cpu'], tms['g']['cyc'] / tms['n']['cyc']))
if lc:
    p('   verified lift mode / the unverified leaf checker: CPU %.2f' % (tms['l']['cpu'] / lc['cpu']))
diff = [i for i in range(n) if rows['n'][i] and rows['l'][i] and rows['n'][i][1] != rows['l'][i][1]]
p('   leaves with another node count in lift mode than in the normal mode without the rule: %d%s' % (
    len(diff), (' (the largest ratio %.2f)' % max(rows['l'][i][1] / max(1, rows['n'][i][1]) for i in diff)) if diff else ''))
p('')
p('3. the node counts in lift mode by stratum (weight of a leaf: the leaves its unit stands for / the leaves of the')
p('   unit taken; estimates count only the units that ended):')
for name, job in strata:
    ii = [i for i in range(n) if (U[idx[i]]['job'] == job if job else U[idx[i]]['kind'] == 'small')]
    nodes = sorted(rows['l'][i][1] for i in ii if rows['l'][i])
    over = [i for i in ii if rows['l'][i] and rows['l'][i][1] > MAXNODES]
    taken = {}
    for i in ii:
        taken[idx[i]] = taken.get(idx[i], 0) + 1

    def wt(i):
        u = U[idx[i]]
        return u['w'] * u['lv'] / taken[idx[i]] if u['rc'] == '0' else 0.0
    p('   %s: %d leaves; nodes median %d, 99%% %d, 99.9%% %d, largest %d; over %d nodes: %d (estimated in the whole %s: %.0f)' % (
        name, len(nodes), q(nodes, 0.5), q(nodes, 0.99), q(nodes, 0.999), nodes[-1] if nodes else 0, MAXNODES, len(over),
        'job' if job else 'sample', sum(wt(i) for i in over)))
p('')
# the profile searches
pairs = []
for l in open(os.path.join(W, 'ver.txt')):
    uid = l.split()[0]
    u = U[uid]
    vrc = rd(os.path.join(W, 'units', uid + '.vrc'), '?')
    vt = tm(os.path.join(W, 'units', uid + '.vtime'))
    same = None
    if u['rc'] == '0' and vrc == '0':
        same = norm(lines(os.path.join(W, 'units', uid + '.lv'))) == norm(lines(os.path.join(W, 'units', uid + '.vlv')))
    pairs.append((uid, u['rc'], vrc, u['t'], vt, same, u['lv']))
both = [x for x in pairs if x[1] == '0' and x[2] == '0']
p('4. the profile searches on %d sub-jobs (one thread each): both ended on %d; the same leaves on %d of them' % (
    len(pairs), len(both), sum(1 for x in both if x[5])))
if both:
    cu = sum(x[3]['cpu'] for x in both); cv = sum(x[4]['cpu'] for x in both)
    yu = sum(x[3]['cyc'] for x in both); yv = sum(x[4]['cyc'] for x in both)
    p('   on those: unverified CPU %.0f s, verified %.0f s: verified / unverified %.2f (cycles %.2f)' % (cu, cv, cv / cu, yv / yu))
    p('   by sub-job (unverified s, verified s, leaves): %s' % ', '.join('%.0f/%.0f/%d' % (x[3]['cpu'], x[4]['cpu'], x[6]) for x in both))
p('   ended in one search only: %s' % (', '.join('%s (unverified rc %s, verified rc %s)' % (x[0], x[1], x[2]) for x in pairs if x not in both) or 'none'))
