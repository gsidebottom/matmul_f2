#!/usr/bin/env python3
"""est_strat.py IP L BIN WORKDIR [options] : the size of a profile search by stratified sampling.

The jobs of a profile search differ in size by many orders of magnitude (plane 658: 10 of 8,768 jobs hold 53% of the
nodes), so the mean of finished jobs and random dives both miss the size.  This script uses three options of the
search (lp/lineenum9vrf.cc and its builds): --budget B --heavy F (a job that visits more than B nodes is abandoned
and its prefix goes to F), --roots F K (the jobs are the nodes K levels below the prefixes of F), and --jobs.

Level 0: the jobs at depth D0, all run with the budget.  Level i: the nodes K levels below the heavy jobs of level
i-1 that were run (all of them, or a random sample of at most --roots), of which a random sample of at most --sample
is run with the budget.  A finished job counts with the weight (jobs of its level / jobs run) x (heavy roots / roots
used) of every level above it.  The estimate is the weighted sum of the finished jobs; the heavy jobs of the last
level are not in it (the output gives their number, their weight and the bound weight x B that they add at least).
The nodes between a root and its sub-jobs are not counted (few).  The estimate is unbiased for the part that it
covers, but the sizes have a heavy tail at every level: a level that meets only a few heavy jobs passes a large
relative error down (with 150 jobs a level and 20 of 294 heavy roots the test on plane 658 gave 1.5e9 nodes for the
true 3.7e10).  So the defaults run every heavy root and 2,000 jobs a level, and the output lists the heavy jobs that
each level met: an estimate that rests on one or two of them is a rough number.

options: --threads T (12)  --d0 D0 (3)  --k K (2)  --budget B (200000)  --sample N (2000)  --roots R (500)
         --levels M (6)  --seed S (1)  --keep0 1 (use the level 0 that an earlier run left in WORKDIR)  --lpopts "..." (default "--inherit 1 --lpadd 10")  --env "A=1 B=2" (added to
         the search modes INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2)
Output: WORKDIR/est.txt (also printed), and the files of every level.
"""
import os
import random
import subprocess
import sys


def main():
    a = sys.argv[1:]
    if len(a) < 4: sys.exit(__doc__)
    ip, L, binp, W = a[0], int(a[1]), os.path.abspath(a[2]), a[3]
    opt = {'--threads': '12', '--d0': '3', '--k': '2', '--budget': '200000', '--sample': '2000', '--roots': '500', '--levels': '6', '--seed': '1',
           '--lpopts': '--inherit 1 --lpadd 10', '--env': '', '--keep0': '0'}
    i = 4
    while i < len(a):
        if a[i] not in opt: sys.exit('unknown option ' + a[i])
        opt[a[i]] = a[i + 1]; i += 2
    T, D0, K, B, NS, NR, M = (int(opt[k]) for k in ('--threads', '--d0', '--k', '--budget', '--sample', '--roots', '--levels'))
    rng = random.Random(int(opt['--seed']))
    ip = os.path.abspath(ip); os.makedirs(W, exist_ok=True); os.chdir(W)
    env = dict(os.environ, INHTAU='0.5', WARMX='1', WXI='1e-8', FREEX='1', SKIPX='2')
    for kv in opt['--env'].split():
        k, v = kv.split('='); env[k] = v
    base = [binp, ip, '--lp', '1', str(L - 1), '--sepmode', '1'] + opt['--lpopts'].split() + ['--sibk', '4', '--seed', '1']
    out = []

    def say(s):
        print(s, flush=True); out.append(s)

    def run(args, log, extra_env=None):
        e = dict(env); e.update(extra_env or {})
        with open(log, 'a') as f:
            return subprocess.run(base + args, stdout=f, stderr=f, env=e).returncode

    def read_frontier(p):
        return [l.split()[1] for l in open(p) if l.strip()]

    say('# est_strat.py: IP %s, L = %d, program %s' % (os.path.basename(ip), L, os.path.basename(binp)))
    say('# budget %d nodes a job, at most %d jobs a level below level 0, at most %d heavy roots a level, %d levels below each, seed %s, %d threads; options %s %s'
        % (B, NS, NR, K, opt['--seed'], T, opt['--lpopts'], opt['--env']))
    weight = 1.0; est_nodes = 0.0; est_leaves = 0.0; fr = 'fr0.txt'
    if not os.path.exists(fr):
        run(['--threads', str(T), '--frontier', str(D0)], 'lvl0_dump.log', {'DUMPFRONTIER': fr, 'DUMPONLY': '1'})
    for lv in range(M + 1):
        F = read_frontier(fr)
        if not F: say('level %d: no jobs' % lv); break
        idx = list(range(len(F)))
        if lv > 0 and len(F) > NS: idx = sorted(rng.sample(idx, NS))
        w = weight * len(F) / len(idx)
        jf, st, hv = 'jobs%d.txt' % lv, 'st%d.txt' % lv, 'heavy%d.txt' % lv
        open(jf, 'w').write(''.join('%d\n' % j for j in idx))
        if lv == 0 and opt['--keep0'] == '1' and os.path.exists(st):
            pass                      # level 0 of an earlier run in this folder (same IP, program, options and budget)
        else:
            for p in (st, hv):
                if os.path.exists(p): os.remove(p)
            run(['--threads', str(T), '--frontierfile', fr, '--jobs', jf, '--budget', str(B), '--heavy', hv, '--state', st, '--out', '/dev/null'], 'lvl%d_run.log' % lv)
        done = [l.split() for l in open(st)] if os.path.exists(st) else []
        heavy = [l.strip() for l in open(hv)] if os.path.exists(hv) else []
        dn = sum(int(x[1]) for x in done); dl = sum(int(x[2]) for x in done); ds = sum(float(x[3]) for x in done)
        if len(done) + len(heavy) != len(idx): say('level %d: %d jobs run, but %d finished and %d heavy: stop' % (lv, len(idx), len(done), len(heavy))); break
        est_nodes += w * dn; est_leaves += w * dl
        big = sorted((int(x[1]) for x in done), reverse=True)[:3]
        say('level %d (depth %d): %d jobs, %d run (weight %.4g each): %d finished with %d nodes, %d leaves, %.0f s (largest %s), %d heavy'
            % (lv, D0 + lv * K, len(F), len(idx), w, len(done), dn, dl, ds, big, len(heavy)))
        say('   estimate so far: %.4g nodes, %.4g leaves; not covered: %.4g heavy jobs of this level, at least %.4g nodes'
            % (est_nodes, est_leaves, w * len(heavy), w * len(heavy) * B))
        if not heavy or lv == M: break
        roots = heavy if len(heavy) <= NR else rng.sample(heavy, NR)
        weight = w * len(heavy) / len(roots)
        rf = 'roots%d.txt' % (lv + 1); open(rf, 'w').write(''.join(r + '\n' for r in roots))
        fr = 'fr%d.txt' % (lv + 1)
        if os.path.exists(fr): os.remove(fr)
        run(['--threads', str(T), '--roots', rf, str(K)], 'lvl%d_dump.log' % (lv + 1), {'DUMPFRONTIER': fr, 'DUMPONLY': '1'})
        if not os.path.exists(fr): say('level %d: no sub-jobs written (see lvl%d_dump.log): stop' % (lv + 1, lv + 1)); break
    say('ESTIMATE: %.4g nodes, %.4g leaves in the part covered' % (est_nodes, est_leaves))
    open('est.txt', 'w').write('\n'.join(out) + '\n')


main()
