#!/bin/bash
# bench_pt/run.sh NAME BINARY THREADS SECS "OPTIONS" : 30 jobs of the what-if point search 707 at L = 26 (planes raised)
cd "$(dirname "$0")/.."
IP=../ips/whatif/ip_P707_L26_plhi.txt
N=$1; BIN=$2; TH=$3; SECS=$4; OPTS=$5
rm -f bench_pt/st_$N.txt bench_pt/lv_$N.txt
{ time timeout $SECS $BIN $IP $OPTS --threads $TH --seed 1 --frontierfile bench_pt/front3.txt --jobs bench_pt/jobs30.txt --state bench_pt/st_$N.txt --out bench_pt/lv_$N.txt ; } > bench_pt/$N.log 2>&1
st=$( [ -s bench_pt/st_$N.txt ] && awk '{n++; s+=$2; l+=$3; t+=$4} END{printf "jobs done %d, nodes %d, leaves %d, thread-seconds %.1f", n, s, l, t}' bench_pt/st_$N.txt || echo "no job done")
echo "$N: $st | $(grep -E '^user' bench_pt/$N.log)"
