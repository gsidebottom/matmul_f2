#!/bin/bash
# bench/runB.sh NAME BINARY THREADS "OPTIONS" : the jobs of bench/jobsB.txt (leaf-rich jobs of the raise of plane 658 in
# runs/raise2/c658_L24, by index in its frontier3.txt); the leaves of each job must equal the count that the raise
# recorded for it (bench/jobsB_ref.txt, from its state.txt: index, nodes, leaves, seconds).
cd "$(dirname "$0")/.."
R=${R2:-$(cd .. && pwd)/runs/raise2/c658_L24}
N=$1; BIN=$2; TH=$3; OPTS=$4
rm -f bench/st_$N.txt bench/lv_$N.txt
{ time $BIN $R/ip.txt $OPTS --threads $TH --seed 1 --frontierfile $R/frontier3.txt --jobs bench/jobsB.txt --state bench/st_$N.txt --out bench/lv_$N.txt ; } > bench/$N.log 2>&1
python3 - "$N" <<'PY'
import sys
N = sys.argv[1]
ref = {int(a): (int(b), int(c), float(d)) for a, b, c, d in (l.split() for l in open('bench/jobsB_ref.txt'))}
st = {int(a): (int(b), int(c), float(d)) for a, b, c, d in (l.split() for l in open('bench/st_%s.txt' % N))}
bad = [i for i in ref if i not in st or st[i][1] != ref[i][1]]
nl = sum(1 for _ in open('bench/lv_%s.txt' % N))
lines = set(); dup = 0
for l in open('bench/lv_%s.txt' % N):
    k = l.strip()
    if k in lines: dup += 1
    lines.add(k)
log = open('bench/%s.log' % N).read()
real = [l for l in log.splitlines() if l.startswith('real')]
print('%-10s jobs %d of %d, leaves %d (recorded by the raise %d; jobs with another count %d; lines in the file %d, twice %d), nodes %d (raise %d), thread-seconds %.1f (raise %.1f), %s' % (
      N, len(st), len(ref), sum(v[1] for v in st.values()), sum(v[1] for v in ref.values()), len(bad), nl, dup,
      sum(v[0] for v in st.values()), sum(v[0] for v in ref.values()), sum(v[2] for v in st.values()), sum(v[2] for v in ref.values()), real[0] if real else ''))
PY
