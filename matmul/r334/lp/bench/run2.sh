#!/bin/bash
# bench/run2.sh NAME BINARY THREADS "OPTIONS" : the 60 benchmark jobs of class 658 (L = 24), the given search options
cd "$(dirname "$0")/.."
# R: the folder with ip.txt (run_plane.sh 658 24 writes it) and frontier3.txt (its jobs; DUMPFRONTIER=frontier3.txt
# DUMPONLY=1 with the options of bench/run.sh), default ../runs/raise/c658_L24
R=${R:-$(cd .. && pwd)/runs/raise/c658_L24}
N=$1; BIN=$2; TH=$3; OPTS=$4
rm -f bench/st_$N.txt bench/lv_$N.txt
{ time $BIN $R/ip.txt $OPTS --threads $TH --seed 1 --frontierfile $R/frontier3.txt --jobs bench/jobs60.txt --state bench/st_$N.txt --out bench/lv_$N.txt ; } > bench/$N.log 2>&1
python3 - "$N" <<'PY'
import sys
N = sys.argv[1]
def leaves(f): return sorted(' '.join(sorted(l.split(), key=int)) for l in open(f) if l.strip())
import os
same = leaves('bench/lv_his.txt') == leaves('bench/lv_%s.txt' % N) if os.path.exists('bench/lv_his.txt') else 'no reference (bash bench/run.sh his HIS_LINEENUM9VR 2 writes bench/lv_his.txt)'
st = [l.split() for l in open('bench/st_%s.txt' % N)]
log = open('bench/%s.log' % N).read()
user = [l for l in log.splitlines() if l.startswith('user')]
print('%-12s jobs %d, nodes %9d, leaves %6d (the same as his: %s), thread-seconds %7.1f, %s' % (N, len(st), sum(int(x[1]) for x in st),
      sum(int(x[2]) for x in st), same, sum(float(x[3]) for x in st), user[0] if user else ''))
PY
