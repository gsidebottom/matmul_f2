#!/bin/bash
# bench/drain_test.sh BINARY: the 60 benchmark jobs on 2 threads, stopped cleanly by a stop file after STOPAFTER seconds
# (default 15; less for a fast build, so that the stop comes before the end) and resumed;
# the leaves (as sorted lines) must equal his, with no line twice, and every job must be recorded once.
cd "$(dirname "$0")/.."
# R: the folder with ip.txt (run_plane.sh 658 24 writes it) and frontier3.txt (its jobs; DUMPFRONTIER=frontier3.txt
# DUMPONLY=1 with the options of bench/run.sh), default ../runs/raise/c658_L24
R=${R:-$(cd .. && pwd)/runs/raise/c658_L24}
BIN=$1; O="--lp 1 23 --inherit 1 --sepmode 1 --lpadd 10 --sibk 4"
rm -f bench/st_drain.txt bench/lv_drain.txt bench/drain.stop
( sleep ${STOPAFTER:-15}; touch bench/drain.stop ) &
INHTAU=${INHTAU:-0.5} DRAINFILE=bench/drain.stop $BIN $R/ip.txt $O --threads 2 --seed 1 --frontierfile $R/frontier3.txt --jobs bench/jobs60.txt --state bench/st_drain.txt --out bench/lv_drain.txt > bench/drain1.log 2>&1
echo "first run: exit $?, $(grep -E 'DRAINED|DONE frontier' bench/drain1.log), jobs recorded $(wc -l < bench/st_drain.txt), leaves so far $(wc -l < bench/lv_drain.txt)"
rm -f bench/drain.stop
INHTAU=${INHTAU:-0.5} DRAINFILE=bench/drain.stop $BIN $R/ip.txt $O --threads 2 --seed 1 --frontierfile $R/frontier3.txt --jobs bench/jobs60.txt --state bench/st_drain.txt --out bench/lv_drain.txt > bench/drain2.log 2>&1
echo "second run: exit $?, $(grep -E 'resumed|DRAINED|DONE frontier' bench/drain2.log | tr '\n' ' ')"
python3 - <<'PY'
def leaves(f): return [' '.join(sorted(l.split(), key=int)) for l in open(f) if l.strip()]
his = sorted(leaves('bench/lv_his.txt')); got = leaves('bench/lv_drain.txt')
st = [l.split()[0] for l in open('bench/st_drain.txt')]
print('leaves %d (his %d), distinct %d, equal to his: %s; jobs recorded %d, distinct %d' % (len(got), len(his), len(set(got)), sorted(got) == his, len(st), len(set(st))))
PY
