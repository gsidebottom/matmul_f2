#!/bin/bash
# bench/kill_test.sh BINARY : hard stops (kill -9) of a search that keeps its leaves in a buffer per thread (LEAFBUF).
# After each stop the leaves of every job that has a line in the state file must all be in the leaf file:
# ../exp/keep_done_leaves keeps the leaves of exactly those jobs, their number must equal the sum of the state file, and
# each job's count must equal its count in a complete run (bench/st_$REF.txt of "bash bench/run2.sh $REF BINARY 2 ..."
# for the 60 jobs, made here if it is missing; bench/jobsB_ref.txt for the 14 leaf-rich jobs).
cd "$(dirname "$0")/.."
# R, R2: as in bench/run2.sh and bench/runB.sh
R1=${R:-$(cd .. && pwd)/runs/raise/c658_L24}; R2=${R2:-$(cd .. && pwd)/runs/raise2/c658_L24}
BIN=$1; REF=${REF:-ref}
O="--lp 1 23 --inherit 1 --sepmode 1 --lpadd 10 --sibk 4"
export INHTAU=${INHTAU:-0.5} WARMX=${WARMX:-1} WXI=${WXI:-1e-8} FREEX=${FREEX:-1} SKIPX=${SKIPX:-2}
[ -s bench/st_$REF.txt ] || R=$R1 bash bench/run2.sh $REF $BIN 2 "$O" > /dev/null
one(){ # name, folder of ip.txt and frontier3.txt, jobs file, threads, seconds before the kill, state file of a complete run
  local N=$1 RR=$2 J=$3 TH=$4 SEC=$5 REFST=$6
  rm -f bench/k_st.txt bench/k_lv.txt bench/k_keep.txt
  $BIN $RR/ip.txt $O --donate 12 --threads $TH --seed 1 --frontierfile $RR/frontier3.txt --jobs $J --state bench/k_st.txt --out bench/k_lv.txt > bench/k.log 2>&1 &
  local P=$!; sleep $SEC; kill -9 $P; wait $P 2> /dev/null
  echo "$N: killed after $SEC s: state lines $(wc -l < bench/k_st.txt | tr -d ' '), leaf lines $(wc -l < bench/k_lv.txt | tr -d ' '), last byte $(tail -c 1 bench/k_lv.txt | od -An -c | tr -d ' ')"
  ../exp/keep_done_leaves $RR/frontier3.txt bench/k_st.txt bench/k_lv.txt bench/k_keep.txt
  python3 - bench/k_st.txt bench/k_keep.txt $REFST <<'PY'
import sys
st = {int(a): int(c) for a, b, c, d in (l.split() for l in open(sys.argv[1]))}
ref = {int(a): int(c) for a, b, c, d in (l.split() for l in open(sys.argv[3]))}
n = sum(1 for _ in open(sys.argv[2]))
print('   finished jobs %d, their leaves by the state file %d, lines kept %d, equal: %s; counts equal to the complete run: %s' % (len(st), sum(st.values()), n, n == sum(st.values()), all(ref.get(i) == st[i] for i in st)))
PY
  rm -f bench/k_lv.txt bench/k_keep.txt
}
one "60 jobs, 2 threads" $R1 bench/jobs60.txt 2 ${K1:-5} bench/st_$REF.txt
one "60 jobs, 2 threads" $R1 bench/jobs60.txt 2 ${K2:-9} bench/st_$REF.txt
one "60 jobs, 6 threads" $R1 bench/jobs60.txt 6 ${K3:-3} bench/st_$REF.txt
[ -n "$SKIPB" ] || one "14 leaf-rich jobs, 4 threads" $R2 bench/jobsB.txt 4 ${K4:-150} bench/jobsB_ref.txt
echo "== done"
