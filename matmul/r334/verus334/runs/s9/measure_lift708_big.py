#!/usr/bin/env python3
"""The summary of runs/s9/measure_lift708_big.sh: python3 -I measure_lift708_big.py WORK  (prints the summary)."""
import os
import re
import sys

W = sys.argv[1]
MAXNODES = 2000000
C8 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'runs', 'raise4', 'c708_L26')


def tm(path):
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


def q(xs, f):
    return xs[min(len(xs) - 1, int(f * len(xs)))] if xs else 0


p = print
state = {}
for l in open(os.path.join(C8, 'state.txt')):
    a = l.split()
    if len(a) == 4:
        state[a[0]] = (int(a[1]), int(a[2]), float(a[3]))
log = open(os.path.join(W, 'measure.log')).read().splitlines()
p('Measurement of lift mode on class 708 at L = 26, the three largest leaf jobs (runs/s9/measure_lift708_big.sh;')
p('work folder %s)' % os.path.basename(os.path.normpath(W)))
p('run: %s to %s; %s' % (log[0][:8], log[-1][:8], log[0][9:]))
units = []
for l in open(os.path.join(W, 'units.txt')):
    uid, job, bs, wt = l.split()
    units.append(dict(uid=uid, job=job, bs=int(bs), w=float(wt), rc=rd(os.path.join(W, 'batches', uid + '.rc'), '?'),
                      t=tm(os.path.join(W, 'batches', uid + '.time')), lv=len(lines(os.path.join(W, 'batches', uid + '.lv')))))
U = {u['uid']: u for u in units}
jobs = [l.split()[0] for l in open(os.path.join(W, 'big.txt'))]
p('')
p('1. the batches (unverified profile search, one thread each; rc 124: over the time limit, some leaves only):')
for job in jobs:
    us = [u for u in units if u['job'] == job]
    fin = [u for u in us if u['rc'] == '0']
    jn, jl, js = state[job]
    p('   job %s: %d batches of %d sub-jobs, %d ended, %d over the limit; leaves %d (in the ended ones %d); CPU %.0f s' % (
        job, len(us), us[0]['bs'], len(fin), sum(1 for u in us if u['rc'] == '124'), sum(u['lv'] for u in us),
        sum(u['lv'] for u in fin), sum(u['t']['cpu'] for u in us if u['t'])))
    p('     the job in state.txt: %d leaves, %.0f s; the ended batches scaled up: %.0f leaves, %.0f s' % (
        jl, js, sum(u['w'] * u['lv'] for u in fin), sum(u['w'] * u['t']['cpu'] for u in fin if u['t'])))
p('')
idx = [l.strip() for l in open(os.path.join(W, 'lv_index.txt'))]
n = len(idx)
rows = {m: [None] * n for m in 'nl'}
tms = {}
for m in 'nl':
    tl = []
    for s in range(4):
        ii = [i for i in range(n) if (i + 1) % 4 == s]
        out = [l for l in open(os.path.join(W, 'ks_%s%d.out' % (m, s))) if not l.startswith('TOTAL')]
        for i, l in zip(ii, out):
            nm = re.search(r'\| nodes (\d+)', l)
            rows[m][i] = (l.split()[0], int(nm.group(1)) if nm else -1)
        tl.append(tm(os.path.join(W, 'ks_%s%d.time' % (m, s))))
    tms[m] = dict(cpu=sum(t['cpu'] for t in tl if t), cyc=sum(t['cyc'] for t in tl if t))
lc = tm(os.path.join(W, 'lc.time'))
p('2. the completion searches on %d leaves (at most %s of a batch, at random); lines missing: %d' % (
    n, log[0].split('CAP ')[-1], sum(1 for m in 'nl' for r in rows[m] if r is None)))
p('   the unverified leaf checker: %s; CPU %.0f s' % ((rd(os.path.join(W, 'lc.out'), '') or '?').splitlines()[0][:200], lc['cpu'] if lc else 0))
for m, name in (('n', 'normal, without the rule'), ('l', 'lift mode')):
    vs = {}
    for r in rows[m]:
        if r:
            vs[r[0]] = vs.get(r[0], 0) + 1
    p('   verified, %s: %s; nodes %d; CPU %.0f s, %.3g cycles' % (name, ', '.join('%s %d' % kv for kv in sorted(vs.items())),
                                                               sum(r[1] for r in rows[m] if r), tms[m]['cpu'], tms[m]['cyc']))
if tms['n']['cpu'] > 0:
    p('   lift mode / normal: CPU %.3f, cycles %.3f%s' % (tms['l']['cpu'] / tms['n']['cpu'], tms['l']['cyc'] / max(1, tms['n']['cyc']),
                                                      ('; lift mode / the unverified leaf checker: CPU %.2f' % (tms['l']['cpu'] / lc['cpu'])) if lc and lc['cpu'] > 0 else ''))
diff = [i for i in range(n) if rows['n'][i] and rows['l'][i] and rows['n'][i][1] != rows['l'][i][1]]
p('   leaves with another node count in lift mode than in the normal mode: %d' % len(diff))
p('')
p('3. the node counts in lift mode by job:')
for job in jobs:
    ii = [i for i in range(n) if U[idx[i]]['job'] == job]
    nodes = sorted(rows['l'][i][1] for i in ii if rows['l'][i])
    over = [i for i in ii if rows['l'][i] and rows['l'][i][1] > MAXNODES]
    taken = {}
    for i in ii:
        taken[idx[i]] = taken.get(idx[i], 0) + 1
    est = sum(U[idx[i]]['w'] * U[idx[i]]['lv'] / taken[idx[i]] for i in over if U[idx[i]]['rc'] == '0')
    p('   job %s: %d leaves from %d batches; nodes median %d, 99%% %d, 99.9%% %d, largest %d; over %d nodes: %d (estimated in the job: %.0f)' % (
        job, len(nodes), len(taken), q(nodes, 0.5), q(nodes, 0.99), q(nodes, 0.999), nodes[-1] if nodes else 0, MAXNODES, len(over), est))
