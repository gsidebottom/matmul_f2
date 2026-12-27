#!/bin/bash
# The gate of the second pass over the hard leaves (src/ip_par.rs, run_pass and run_threads; 2026-12-27).  The hard
# leaves of the first pass run again as jobs, each on one thread, all threads at once, with the node limit
# --secondmax; the leaves that are left go to the pieces (src/ip_hard.rs) as before.  The leaf counts must not change.
#
#   1. raise_v, the raises of the S4 gate (class 132 from 18 to 19, class 221 from 21 to 22, class 640 from 22 to 23
#      and from 23 to 24) with --maxnodes 40 --secondmax 300000000: the leaf counts 1, 6, 0 and 247,623; class 640
#      at L = 23 has hard leaves, all refuted by the second pass: no leaf left for the pieces, no piece;
#   2. the same with --secondmax 2000 --hardmax 50: the leaves over 2,000 nodes go to the pieces; the same leaf counts
#      and hard leaves; refuted and over the limit in the second pass add up to the hard leaves;
#   3. the same with --secondmax 0 --hardmax 50 (no second pass): every hard leaf in pieces, the path of the record of
#      2026-12-25 11:35 (10,713 hard leaves then); the same leaf counts and hard leaves;
#   4. raise_v, class 221 with --maxnodes 1 --secondmax 1 (not greater than --maxnodes: no second pass): RAISED, 6
#      leaves, all in pieces;
#   5. rank334 on the route `raise 132; raise 221` with --maxnodes 1 --secondmax 1000000: both steps RAISED, every
#      leaf hard and refuted by the second pass, no piece;
#   6. liftjobs_v, the four leaves of class 708 at L = 26 with a completion, lift mode, --maxnodes 10 --secondmax
#      1000000: 4 hard leaves in the first pass, all refuted by the second; ALL REFUTED;
#   7. the same in the normal mode: the first or the second pass finds the completions, and the run ends there; NOT
#      ALL REFUTED, 4 open leaves of answer 1;
#   8. the same as 6 with --secondmax 100 (each leaf needs more than 200 nodes): 4 leaves over the limit of the second
#      pass, then each refuted on one thread (lift mode); ALL REFUTED.
# Tests 6 to 8 need the files of the main session's run of class 708 at L = 26 (../runs/raise4/c708_L26); where they
# are missing (the AWS machine) the gate ends after test 5.
# usage: [TH=4] bash runs/second/gate_second.sh [WORK]      (about 12 minutes on 4 threads of the Mac)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
TH=${TH:-4}
OUT=$HERE/runs/second/gate_second.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
ok() { say "ok   $*"; }
bad() { say "FAIL $*"; fails=$((fails+1)); }
: > "$OUT"
rm -f g*.log l*.log r5.txt ip*.txt
say "gate of the second pass over the hard leaves, $(date '+%Y-%m-%d %H:%M'), $TH threads"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
for b in liftjobs_v rank334 raise_v; do cp "$HERE/oracle/target/release/$b" "$W/" || exit 2; done
T=$I/table_v2.tsv
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
for cl in "132 18" "221 21" "640 22" "640 23"; do set -- $cl
  "$B/mkipS9" "$I/seeded334.tsv" "$1" "$2" "ip$1_$2.txt" --raise "$RAISE" --maxgroup 2048 > "mkip$1_$2.log" 2>&1 || { say "FAIL mkipS9 class $1 at L = $2"; exit 1; }
done
STEPS="ip132_18.txt:132 ip221_21.txt:221 ip640_22.txt:640 ip640_23.txt:640"
WANT=("RAISED class 132 from 18 to 19: 1 leaves, all refuted" "RAISED class 221 from 21 to 22: 6 leaves, all refuted" \
      "RAISED class 640 from 22 to 23: 0 leaves, all refuted" "RAISED class 640 from 23 to 24: 247623 leaves, all refuted")
# the fields of the raise of class 640 at L = 23 (the fourth raise of the call)
f4() { # LOG -> "H H2 P L2 U2 A2"
  local st sp
  st=$(grep '^stage ' "$1" | sed -n 4p); sp=$(grep '^second pass: ' "$1" | sed -n 4p)
  echo "$(echo "$st" | sed -nE 's/.*hard leaves ([0-9]+) \(after the second pass ([0-9]+), pieces ([0-9]+)\).*/\1 \2 \3/p') $(echo "$sp" | sed -nE 's/^second pass: leaves ([0-9]+) refuted ([0-9]+) with a completion [0-9]+ over the limit ([0-9]+) .*/\1 \2 \3/p')"
}
allwant() { local x; for x in "${WANT[@]}"; do grep -qF "$x" "$1" || return 1; done; return 0; }
secs() { grep '^search: ' "$1" | sed -n 4p | sed -nE 's/.* ([0-9.]+) s on .*/\1/p'; }
# 1, 2, 3
nice -n 10 ./raise_v "$T" $STEPS --threads "$TH" --maxnodes 40 --secondmax 300000000 > g1.log 2>&1; rc=$?
read H H2 P L2 U2 A2 <<< "$(f4 g1.log)"
if [ $rc = 0 ] && allwant g1.log && [ "${H:-0}" -gt 0 ] && [ "$H2" = 0 ] && [ "$P" = 0 ] && [ "$L2" = "$H" ] && [ "$U2" = "$H" ] && [ "$A2" = 0 ]; then
  ok "1 --maxnodes 40 --secondmax 300000000: the four leaf counts; class 640 at 23: $H hard leaves, all refuted by the second pass, none left, no piece; $(secs g1.log) s"
else bad "1 --secondmax 300000000: status $rc, fields [$H $H2 $P $L2 $U2 $A2], $(grep -E '^(RAISED|NOT)' g1.log | tail -2 | tr '\n' ' ' | cut -c1-200)"; fi
H1=$H
nice -n 10 ./raise_v "$T" $STEPS --threads "$TH" --maxnodes 40 --secondmax 2000 --hardmax 50 > g2.log 2>&1; rc=$?
read H H2 P L2 U2 A2 <<< "$(f4 g2.log)"
if [ $rc = 0 ] && allwant g2.log && [ "$H" = "$H1" ] && [ "${H2:-0}" -gt 0 ] && [ "${P:-0}" -gt 0 ] && [ "$L2" = "$H" ] && [ $((U2 + A2)) = "$H" ] && [ "$A2" = "$H2" ]; then
  ok "2 --maxnodes 40 --secondmax 2000 --hardmax 50: the four leaf counts; class 640 at 23: $H hard leaves, $U2 refuted by the second pass, $H2 left for the pieces, $P pieces; $(secs g2.log) s"
else bad "2 --secondmax 2000: status $rc, fields [$H $H2 $P $L2 $U2 $A2], $(grep -E '^(RAISED|NOT)' g2.log | tail -2 | tr '\n' ' ' | cut -c1-200)"; fi
nice -n 10 ./raise_v "$T" $STEPS --threads "$TH" --maxnodes 40 --secondmax 0 --hardmax 50 > g3.log 2>&1; rc=$?
read H H2 P L2 U2 A2 <<< "$(f4 g3.log)"
if [ $rc = 0 ] && allwant g3.log && [ "$H" = "$H1" ] && [ "$H2" = "$H" ] && [ "${P:-0}" -gt 0 ] && [ "$L2" = 0 ]; then
  ok "3 --maxnodes 40 --secondmax 0 --hardmax 50: the four leaf counts; class 640 at 23: $H hard leaves, no second pass, all in $P pieces; $(secs g3.log) s"
else bad "3 --secondmax 0: status $rc, fields [$H $H2 $P $L2 $U2 $A2], $(grep -E '^(RAISED|NOT)' g3.log | tail -2 | tr '\n' ' ' | cut -c1-200)"; fi
# 4
nice -n 10 ./raise_v "$T" ip221_21.txt:221 --threads "$TH" --maxnodes 1 --secondmax 1 > g4.log 2>&1; rc=$?
if [ $rc = 0 ] && grep -qF "RAISED class 221 from 21 to 22: 6 leaves, all refuted" g4.log && grep -qE "hard leaves 6 \(after the second pass 6, pieces [1-9][0-9]*\)" g4.log && grep -q "^second pass: leaves 0 " g4.log; then
  ok "4 class 221 with --maxnodes 1 --secondmax 1: no second pass, 6 leaves, all in pieces: $(grep -oE 'hard leaves 6 \(after the second pass 6, pieces [0-9]+\)' g4.log)"
else bad "4 --secondmax 1: status $rc, $(grep -E '^(stage|second|RAISED|NOT)' g4.log | tr '\n' ' ' | cut -c1-300)"; fi
# 5
printf 'raise 132 ip132_18.txt\nraise 221 ip221_21.txt\n' > r5.txt
nice -n 10 ./rank334 "$T" r5.txt --threads "$TH" --maxnodes 1 --secondmax 1000000 > g5.log 2>&1; rc=$?
if [ $rc = 1 ] && grep -qE "^step 0: RAISED class 132 \(bound 19 now\);.*hard leaves 1, after the second pass 0, pieces 0\);.*second pass: leaves 1 refuted 1 with a completion 0 over the limit 0 " g5.log \
   && grep -qE "^step 1: RAISED class 221 \(bound 22 now\);.*hard leaves 6, after the second pass 0, pieces 0\);.*second pass: leaves 6 refuted 6 with a completion 0 over the limit 0 " g5.log \
   && grep -q "^NOT PROVED: the call returned false" g5.log; then
  ok "5 rank334, raise 132 and 221 with --maxnodes 1 --secondmax 1000000: RAISED both, every leaf refuted by the second pass, no piece"
else bad "5 rank334: status $rc, $(grep '^step' g5.log | cut -c1-200 | tr '\n' ' ')"; fi
# 6, 7, 8: the four leaves of class 708 at L = 26 with a completion
IP8=$R/runs/raise4/c708_L26/ip.txt
C8=$R/runs/raise4/c708_L26/completions.txt
if [ ! -f "$IP8" ] || [ ! -f "$C8" ]; then
  say "skip 6 to 8: no files of the main session's run of class 708 at L = 26 here ($IP8)"
  [ $fails = 0 ] && say "SECOND PASS GATE PASSED (tests 1 to 5)" || say "SECOND PASS GATE: $fails FAILED"
  exit $fails
fi
nice -n 10 ./liftjobs_v "$IP8" "$C8" 84 --lift --threads "$TH" --maxnodes 10 --secondmax 1000000 > l6.log 2>&1; rc=$?
if [ $rc = 0 ] && grep -q "^ALL REFUTED" l6.log && grep -qE "^lift mode: every job ran true; leaves 4 .*; hard leaves 4;" l6.log && grep -qE "^second pass: leaves 4 refuted 4 with a completion 0 over the limit 0 not instances 0; .*; hard leaves left for the pieces 0;" l6.log; then
  ok "6 liftjobs_v, lift mode, --maxnodes 10 --secondmax 1000000: ALL REFUTED; $(grep '^second pass' l6.log | cut -c1-200)"
else bad "6 liftjobs_v lift mode: status $rc, $(grep -v '^open' l6.log | tail -3 | tr '\n' ' ' | cut -c1-300)"; fi
nice -n 10 ./liftjobs_v "$IP8" "$C8" 84 --threads "$TH" --maxnodes 10 --secondmax 1000000 > l7.log 2>&1; rc=$?
if [ $rc = 0 ] && grep -q "^NOT ALL REFUTED" l7.log && [ "$(grep -c '^open leaf (answer 1)' l7.log)" = 4 ] && [ "$(grep -c '^open leaf' l7.log)" = 4 ]; then
  ok "7 liftjobs_v, normal mode, --maxnodes 10 --secondmax 1000000: NOT ALL REFUTED, 4 open leaves with a completion (answer 1); $(grep '^second pass' l7.log | cut -c1-120)"
else bad "7 liftjobs_v normal mode: status $rc, $(grep -v '^open' l7.log | tail -3 | tr '\n' ' ' | cut -c1-300); open: $(grep -c '^open leaf' l7.log)"; fi
nice -n 10 ./liftjobs_v "$IP8" "$C8" 84 --lift --threads "$TH" --maxnodes 10 --secondmax 100 > l8.log 2>&1; rc=$?
if [ $rc = 0 ] && grep -q "^ALL REFUTED" l8.log && grep -qE "^second pass: leaves 4 refuted 0 with a completion 0 over the limit 4 .*; hard leaves left for the pieces 4;" l8.log; then
  ok "8 liftjobs_v, lift mode, --secondmax 100: 4 leaves over the limit of the second pass, each refuted on one thread; ALL REFUTED"
else bad "8 liftjobs_v --secondmax 100: status $rc, $(grep -v '^open' l8.log | tail -3 | tr '\n' ' ' | cut -c1-300)"; fi
[ $fails = 0 ] && say "SECOND PASS GATE PASSED" || say "SECOND PASS GATE: $fails FAILED"
