#!/bin/bash
# bench/sub683.sh NAME BINARY [D] : the benchmark of 2026-12-23 for the deep part of a plane raise.  The 1,636 nodes at
# depth 13 of class 683 (L = 24) that the sampled size estimate of the class reached at its level 5 (bench/sub683_d13.txt;
# exp/est_strat.py, seed 1, runs/est/est_strat_planes_2026-12-22.txt): 592,101 leaves below them, and 4,588,906 nodes
# with the LP bound to depth 23 (4,588,476 when every job has a budget of nodes, as in the runs of the record: a job
# then starts without the duals that the thread kept from its jobs before).  One thread, the modes of run_plane4.sh,
# the LP bound to depth D (default 20, as run_plane4.sh takes it for a plane IP).  Prints the nodes, the leaves, the LP
# counts and the CPU counters of the process; the cycles are the measure (runs/gate/search_speed_2026-12-23.txt).
# 2026-12-23: the build of commit a052dc0 with D = 23: 1.019e11 cycles; this build with D = 20: 5.829e10, the same
# leaves of every job.
# IP: the folder of the raise of class 683 (run_plane4.sh 683 24 writes ip.txt there), default ../runs/raise4/c683_L24.
cd "$(dirname "$0")/.."
N=${1:?name}; BIN=${2:?binary}; D=${3:-20}; IP=${IP:-$(cd .. && pwd)/runs/raise4/c683_L24/ip.txt}
rm -f bench/st_$N.txt
env INHTAU=${INHTAU:-0.5} WARMX=${WARMX:-1} WXI=${WXI:-1e-8} FREEX=${FREEX:-1} SKIPX=${SKIPX:-2} /usr/bin/time -l "$BIN" "$IP" --lp 1 $D --sepmode 1 \
  --inherit 1 --lpadd 10 --sibk 4 --seed 1 --threads 1 --frontierfile bench/sub683_d13.txt --state bench/st_$N.txt --out /dev/null > bench/$N.log 2>&1
printf "%-12s LP to depth %s: jobs %s, nodes %s, leaves %s | %s | user %s s, instructions %.3e, cycles %.3e\n" "$N" "$D" "$(grep -c . bench/st_$N.txt)" \
  "$(awk '{n+=$2} END{print n}' bench/st_$N.txt)" "$(awk '{n+=$3} END{print n}' bench/st_$N.txt)" "$(grep -E '^warm LPs' bench/$N.log | cut -c1-48)" \
  "$(awk '/ user /{print $3}' bench/$N.log)" "$(awk '/instructions retired/{print $1}' bench/$N.log)" "$(awk '/cycles elapsed/{print $1}' bench/$N.log)"
