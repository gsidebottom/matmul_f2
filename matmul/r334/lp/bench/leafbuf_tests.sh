#!/bin/bash
# bench/leafbuf_tests.sh BINARY : the checks of the leaf buffer per thread (LEAFBUF, see the header of lineenum9vrf.cc)
# with the search modes of run_plane3.sh.  Its output is the record bench/leafbuf_tests.txt.
# OLDB (optional): a file with the leaf lines of the 14 jobs of bench/jobsB.txt from a search without the buffer.
cd "$(dirname "$0")/.."
BIN=$1; O="--lp 1 23 --inherit 1 --sepmode 1 --lpadd 10 --sibk 4"
export INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2
echo "== 60 jobs, 2 threads"; bash bench/run2.sh lb $BIN 2 "$O"
echo "== 60 jobs, 6 threads, work sharing"; bash bench/run2.sh lbd $BIN 6 "$O --donate 12"
echo "== 60 jobs, 2 threads, LEAFBUF=0 (each leaf written at once, as in his search)"; LEAFBUF=0 bash bench/run2.sh lbz $BIN 2 "$O"
echo "== 60 jobs, 2 threads, LEAFBUF=100 (a write after every leaf or two)"; LEAFBUF=100 bash bench/run2.sh lbs $BIN 2 "$O"
echo "== clean stop and resume"; STOPAFTER=4 bash bench/drain_test.sh $BIN
echo "== 14 jobs with many leaves, 4 threads, work sharing"; bash bench/runB.sh lbB $BIN 4 "$O --donate 12"
if [ -n "$OLDB" ] && [ -s "$OLDB" ]; then
  python3 - "$OLDB" bench/lv_lbB.txt <<'PY'
import sys
def leaves(f): return sorted(' '.join(sorted(l.split(), key=int)) for l in open(f) if l.strip())
a = leaves(sys.argv[1]); b = leaves(sys.argv[2])
print('leaf lines of the 14 jobs: %d, equal to the lines of the search without the buffer as sorted lists: %s' % (len(b), a == b))
PY
fi
echo "== hard stops (kill -9)"; REF=lb bash bench/kill_test.sh $BIN
