# compare_jobs.py: compares the job logs of regate_ab.sh with the job logs of the full runs.  A job line is
# "index name nodes solutions check seconds done refuted satisfiable over-the-limit completion-nodes"; every field
# but the seconds must be equal, and every job of the run must be finished.  The hard files (the solutions over the
# node limit) of new and old must hold the same lines, each a line of the hard file of the full run.  Last, the CPU
# time of each run from the lines of /usr/bin/time -l.  The job logs of the full class runs are read from their
# .zst copies when these exist, as git keeps only those (classes/runs/full/c*.jobs.zst).
import os
import subprocess
import sys

R = os.path.dirname(os.path.abspath(__file__))
P = os.path.dirname(os.path.dirname(os.path.dirname(R)))
REF = {
    'c460': (P + '/classes/runs/full/c460.jobs', P + '/classes/runs/full/c460.hard'),
    'c420': (P + '/classes/runs/full/c420.jobs', P + '/classes/runs/full/c420.hard'),
    'e159': (P + '/classes/runs/small/e159.jobs', P + '/classes/runs/small/e159.hard'),
    'point': (P + '/point/runs/full/point.jobs', P + '/point/runs/full/point.hard'),
}
RUNS = ['c460_new1', 'c460_old1', 'c460_new2', 'c460_old2', 'c420_new', 'c420_old', 'e159_new', 'e159_old',
        'point_new', 'point_old']


def text(path):
    if os.path.exists(path + '.zst'):
        return subprocess.run(['zstd', '-dc', path + '.zst'], check=True, capture_output=True,
                              text=True).stdout.splitlines(True)
    return open(path).readlines()


def jobs(path):
    d = {}
    for line in text(path):
        w = line.split()
        if len(w) >= 11 and w[6] == '1':
            d[int(w[0])] = w[:5] + w[6:]
    return d


def lines(path):
    return set(open(path).read().split()) if os.path.exists(path) else set()


refs = {k: (jobs(j), lines(h)) for k, (j, h) in REF.items()}
bad = 0
for run in RUNS:
    key = run.split('_')[0]
    ref, ref_hard = refs[key]
    got = jobs(os.path.join(R, run + '.jobs'))
    n_all = sum(1 for _ in open(os.path.join(R, run + '.jobs')))
    diff = [j for j in got if got[j] != ref.get(j)]
    sols = sum(int(v[3]) for v in got.values())
    hard = lines(os.path.join(R, run + '.hard'))
    hard_ok = hard <= ref_hard
    nsat = sum(int(v[7]) for v in got.values())
    nover = sum(int(v[8]) for v in got.values())
    ok = not diff and n_all == len(got) and hard_ok and nsat == 0 and len(hard) == nover
    bad += not ok
    print('%-10s jobs %6d (all finished: %s), solutions %9d, completed %d, over the node limit %d, hard lines %d '
          '(in the full run\'s file: %s); lines unlike the full run: %d  %s'
          % (run, len(got), n_all == len(got), sols, nsat, nover, len(hard), hard_ok, len(diff), 'ok' if ok else 'FAILED'))
for key in ['c420', 'e159']:
    a, b = lines(os.path.join(R, key + '_new.hard')), lines(os.path.join(R, key + '_old.hard'))
    print('hard files of %s: new and old %s' % (key, 'equal' if a == b else 'DIFFERENT'))
    bad += a != b
print('runs unlike the full run or with a completion:', bad)
print()
print('From /usr/bin/time -l: CPU seconds (user + sys), wall seconds, instructions retired, cycles elapsed')
for run in RUNS:
    u = s = real = ins = cyc = None
    for line in open(os.path.join(R, run + '.log')):
        w = line.split()
        if len(w) >= 6 and w[1] == 'real' and w[3] == 'user' and w[5] == 'sys':
            real, u, s = float(w[0]), float(w[2]), float(w[4])
        elif line.rstrip().endswith('instructions retired'):
            ins = int(w[0])
        elif line.rstrip().endswith('cycles elapsed'):
            cyc = int(w[0])
    print('  %-10s %8.2f  wall %7.2f  instructions %.6e  cycles %.6e' % (run, u + s, real, ins, cyc))
