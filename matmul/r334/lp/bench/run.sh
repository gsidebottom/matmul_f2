#!/bin/bash
# bench/run.sh NAME BINARY THREADS : the 60 benchmark jobs of class 658 (L = 24) with one search binary
cd "$(dirname "$0")/.."
# R: the folder with ip.txt (run_plane.sh 658 24 writes it) and frontier3.txt (its jobs; DUMPFRONTIER=frontier3.txt
# DUMPONLY=1 with the options of bench/run.sh), default ../runs/raise/c658_L24
R=${R:-$(cd .. && pwd)/runs/raise/c658_L24}
N=$1; BIN=$2; TH=${3:-2}
rm -f bench/st_$N.txt bench/lv_$N.txt
OPTS="--lp 1 23 --sepmode 1 --inherit 0 --lpadd 50 --sibk 4 --threads $TH --seed 1 --frontierfile $R/frontier3.txt --jobs bench/jobs60.txt"
{ time $BIN $R/ip.txt $OPTS --state bench/st_$N.txt --out bench/lv_$N.txt ; } > bench/$N.log 2>&1
echo "== $N: $(grep -E 'FINAL' bench/$N.log | cut -c1-110) | $(grep -E '^real|^user' bench/$N.log | tr '\n' ' ')"
grep -E 'PACKLP' bench/$N.log | cut -c1-200
