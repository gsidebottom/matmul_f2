#!/bin/bash
# A second gate of stage S9c: the threads of a raise in lift mode on the four leaves of class 708 at L = 26 that have
# a completion (../runs/raise4/c708_L26/completions.txt and ../runs/raise4/c708_L26/ip.txt of the main session,
# read only), each as a job of full length (oracle/src/bin/liftjobs_v.rs calls the verified run_threads):
#  1. lift mode: every job ran, 4 leaves, all 4 refuted (every completion passes the lift test): ALL REFUTED (the
#     node count is printed; the instance is in the order of the elements of the model, so it need not be that of
#     runs/s9/gate_search.txt);
#  2. the normal mode (no rule for equal first factors): the 4 leaves have a completion: NOT ALL REFUTED, with an
#     open leaf of answer 1 (a completion was found).
# The jobs cover only these leaves: this proves nothing about the IP; it runs the lift mode of the threads, the leaf
# sink and the key of the shared data where a completion passes the lift test.
# usage: [TH=4] bash runs/s9/gate_liftjobs.sh [WORK]      (a few minutes on 4 threads)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
TH=${TH:-4}
OUT=$HERE/runs/s9/gate_liftjobs.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
ok() { say "ok   $*"; }
bad() { say "FAIL $*"; fails=$((fails+1)); }
: > "$OUT"
say "S9c gate of the threads in lift mode on the four leaves of class 708 at L = 26 with a completion, $(date '+%Y-%m-%d %H:%M'), $TH threads"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
cp "$HERE/oracle/target/release/liftjobs_v" "$W/" || exit 2
LJ=$W/liftjobs_v
IP=$R/runs/raise4/c708_L26/ip.txt
C=$R/runs/raise4/c708_L26/completions.txt
nice -n 10 "$LJ" "$IP" "$C" 84 --lift --threads "$TH" > l1.log 2>&1; rc=$?
if [ $rc = 0 ] && grep -q "^ALL REFUTED" l1.log && grep -q "lift mode: every job ran true; leaves 4 refuted 4 with a completion 0 over the limit 0 not instances 0;" l1.log; then
  ok "1 lift mode: $(grep '^lift mode' l1.log | cut -c1-200)"
else bad "1 lift mode: status $rc, $(grep -v '^open' l1.log | tail -2 | tr '\n' ' ' | cut -c1-300)"; fi
nice -n 10 "$LJ" "$IP" "$C" 84 --threads "$TH" > l2.log 2>&1; rc=$?
if [ $rc = 0 ] && grep -q "^NOT ALL REFUTED" l2.log && grep -q "^open leaf (answer 1)" l2.log; then
  ok "2 normal mode: $(grep '^normal mode' l2.log | cut -c1-200); $(grep -c '^open leaf' l2.log) open leaf with a completion"
else bad "2 normal mode: status $rc, $(grep -v '^open' l2.log | tail -2 | tr '\n' ' ' | cut -c1-300)"; fi
[ $fails = 0 ] && say "S9c LEAF GATE PASSED" || say "S9c LEAF GATE: $fails FAILED"
