#!/bin/bash
# The check value of each large class: ipenum's against the entry point's, with the job logs of the route as a third
# source.
#
# ipenum's check value of a class is the TOTAL line of its route log (classes/runs/full/cC.*.log).  The log of class
# 487 has no TOTAL line, because the route stopped that run to split its last job by hand (classes/runs/full/j639).
# The job log of a class (classes/runs/full/cC.jobs, from cC.jobs.zst with zstd -d -k) has the check value of each
# job in its fifth field.  This script adds these values modulo 2^64.  In the 20 classes with a TOTAL line, the sum
# must equal the TOTAL line's check value; that supports the use of the sum as ipenum's check value of class 487
# (../ipenum_stage8/theorem_large.sh uses it).  The third column is the check value in the log of the class from the
# run through the entry point.
#   WORK=<the logs of theorem_large.sh> bash check_values.sh
# Output: one line a class, then the counts.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
F=$P/classes/runs/full
python3 - "$F" "$WORK" <<'PY'
import glob, os, re, sys
full, work = sys.argv[1], sys.argv[2]
n = eqt = nt = eqv = 0
for log in sorted(glob.glob(os.path.join(work, 'c*.log'))):
    c = os.path.basename(log)[1:-4]
    v = None
    for l in open(log):
        m = re.search(r'check value ([0-9a-f]{16})', l)
        if l.startswith('verified search on') and m:
            v = m.group(1)
    if v is None:
        continue
    s = 0
    for l in open(os.path.join(full, 'c%s.jobs' % c)):
        s = (s + int(l.split()[4], 16)) & (2 ** 64 - 1)
    s = '%016x' % s
    tot = None
    for f in sorted(glob.glob(os.path.join(full, 'c%s.*.log' % c))):
        for l in open(f, errors='replace'):
            if l.startswith('TOTAL'):
                tot = l.replace(',', '').split()[10]
    n += 1
    if tot is None:
        a = 'no TOTAL line'
    else:
        nt += 1
        eqt += tot == s
        a = "ipenum's TOTAL %s (%s)" % (tot, 'equal to the sum' if tot == s else 'DIFFERENT from the sum')
    eqv += v == s
    print('c%s: sum over the jobs %s, %s, entry point %s (%s)' % (c, s, a, v, 'equal to the sum' if v == s else 'DIFFERENT from the sum'))
print('%d of %d classes with a TOTAL line: the TOTAL equals the sum over the jobs' % (eqt, nt))
print('%d of %d classes: the check value of the entry point equals the sum over the jobs' % (eqv, n))
PY
