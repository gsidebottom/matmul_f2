#!/bin/bash
# The gates of the stages S4 and S5 (PLAN_334.md): raises through the verified ladder (oracle/src/bin/raise_v.rs)
# and the one call (oracle/src/bin/rank334.rs), against the leaf counts of the unverified route.
#
#   1. one ladder, seven steps:
#      class 132 from 18 to 19 and class 221 from 21 to 22 (two classes of step A): 1 and 6 leaves;
#      class 640 from 22 to 23 (no leaf), then from 23 to 24: 247,623 leaves.  Gate 7 of ../gate/run_gates.sh has
#      that count for its raise at L = 23, which starts from the bound 22 of the table (a decomposition with fewer
#      terms is padded); the verified raise needs the bound 23 first, as the premise of the rule for equal first
#      factors;
#      three steps by the transposition: the classes 660, 686 and 684 get the bounds of 673, 687 and 685.
#      No cut of the oracle may fail its check.
#   2. steps that the ladder must refuse: class 640 at L = 23 from the bound 22; the IP of class 132 for class 221;
#      a step by the transposition for a class whose transpose is in another class.
#   3. the one call on a short route (the two small raises, a step by the transposition, the last step) with the
#      bound 27 planted for the two points: PROVED (a statement about the changed table); without one of the two
#      planted bounds: NOT PROVED.
#   4. with FULL=1: point 707 at L = 25 from a table with 25 for it (the IP of ../ip334, 417,198 rows): RAISED to
#      26, one leaf.
#
# usage: [TH=4] [FULL=1] bash runs/s4/gate.sh [WORK]      (about 8 minutes on 4 threads; FULL adds about 10)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
TH=${TH:-4}
OUT=$HERE/runs/s4/gate.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
ok() { say "ok   $*"; }
bad() { say "FAIL $*"; fails=$((fails+1)); }
: > "$OUT"
say "S4 and S5 gates, $(date '+%Y-%m-%d %H:%M'), $TH threads"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
# the programs of this run, frozen
cp "$HERE/oracle/target/release/raise_v" "$HERE/oracle/target/release/rank334" "$W/" || exit 2
RV=$W/raise_v; RK=$W/rank334; T=$I/table_v2.tsv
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

# 1. one ladder, seven steps
rm -f g1.log
nice -n 10 "$RV" "$T" ip132_18.txt:132 ip221_21.txt:221 ip640_22.txt:640 ip640_23.txt:640 tr:660:673 tr:686:687 tr:684:685 --threads "$TH" > g1.log 2>&1; rc=$?
[ $rc = 0 ] && ok "1 the seven steps ran to the end" || bad "1 raise_v ended with status $rc: $(tail -1 g1.log | cut -c1-200)"
for want in "RAISED class 132 from 18 to 19: 1 leaves, all refuted" "RAISED class 221 from 21 to 22: 6 leaves, all refuted" \
            "RAISED class 640 from 22 to 23: 0 leaves, all refuted" "RAISED class 640 from 23 to 24: 247623 leaves, all refuted" \
            "BOUND class 660 has the bound 24 of class 673 by the transposition" "BOUND class 686 has the bound 24 of class 687 by the transposition" \
            "BOUND class 684 has the bound 24 of class 685 by the transposition"; do
  grep -qF "$want" g1.log && ok "1 $want" || bad "1 no line: $want"
done
nf=$(grep -c "^search: " g1.log); n0=$(grep "^search: " g1.log | grep -c "cuts that failed their check 0;")
[ "$nf" = 4 ] && [ "$n0" = 4 ] && ok "1 no cut of the oracle failed its check in the 4 searches" || bad "1 $n0 of $nf searches without a failed cut (expected 4 of 4)"
grep "^search: " g1.log | tail -1 | cut -c1-330 >> "$OUT"

# 2. steps that the ladder must refuse
nice -n 10 "$RV" "$T" ip640_23.txt:640 --threads "$TH" > g2a.log 2>&1; rc=$?
[ $rc = 1 ] && grep -q "^NOT RAISED class 640 at R = 23 (stage 0)" g2a.log && ok "2 class 640 at L = 23 from the bound 22: refused before the search" || bad "2 class 640 at L = 23 from the bound 22: status $rc, $(tail -1 g2a.log | cut -c1-160)"
nice -n 10 "$RV" "$T" ip132_18.txt:221 --threads "$TH" --set 221=18 > g2b.log 2>&1; rc=$?
[ $rc = 1 ] && grep -q "^NOT RAISED class 221" g2b.log && ok "2 the IP of class 132 for class 221: refused" || bad "2 the IP of class 132 for class 221: status $rc, $(tail -1 g2b.log | cut -c1-160)"
nice -n 10 "$RV" "$T" tr:640:640 > g2c.log 2>&1; rc=$?
[ $rc = 1 ] && grep -q "^NOT RAISED class 640 by the transposition" g2c.log && ok "2 a step by the transposition for class 640, whose transpose is in another class: refused" || bad "2 tr:640:640: status $rc, $(tail -1 g2c.log | cut -c1-160)"

# 3. the one call on a short route
printf 'raise 132 ip132_18.txt\nraise 221 ip221_21.txt\ntr 660 673\nlast 707 708\n' > route.txt
rm -f rec3a.txt
nice -n 10 "$RK" "$T" route.txt --threads "$TH" --set 707=27,708=27 --record rec3a.txt > g3a.log 2>&1; rc=$?
[ $rc = 0 ] && grep -q "^PROVED by the verified call rank334_prove" g3a.log && ok "3 the one call with the bound 27 planted for the points 707 and 708: PROVED (a statement about the changed table)" || bad "3 the one call with planted bounds: status $rc, $(tail -1 g3a.log | cut -c1-200)"
nice -n 10 "$RK" "$T" route.txt --threads "$TH" --set 707=27 > g3b.log 2>&1; rc=$?
[ $rc = 1 ] && grep -q "^NOT PROVED" g3b.log && ok "3 the one call without the planted bound of point 708: NOT PROVED" || bad "3 the one call without the bound of 708: status $rc, $(tail -1 g3b.log | cut -c1-200)"
printf 'raise 132 ip132_18.txt\nlast 707 707\n' > route2.txt
nice -n 10 "$RK" "$T" route2.txt --threads "$TH" --set 707=27,708=27 > g3c.log 2>&1; rc=$?
[ $rc = 1 ] && grep -q "^NOT PROVED" g3c.log && ok "3 the one call with the point of rank two given twice: NOT PROVED" || bad "3 the one call with the point 707 twice: status $rc, $(tail -1 g3c.log | cut -c1-200)"

# 4. the point search of class 707 at L = 25
if [ "${FULL:-0}" = 1 ]; then
  "$R/ip334" "$I/seeded334.tsv" "$I/table_v2.tsv" 707 25 ip707_25.txt > mkip707.log 2>&1 || { say "FAIL ip334"; exit 1; }
  nice -n 10 "$RV" "$T" ip707_25.txt:707 --set 707=25 --threads "$TH" > g4.log 2>&1; rc=$?
  [ $rc = 0 ] && grep -q "^RAISED class 707 from 25 to 26: 1 leaves, all refuted" g4.log && ok "4 point 707 at L = 25: $(grep '^RAISED' g4.log | cut -c1-60); $(grep '^search: ' g4.log | cut -c1-200)" || bad "4 point 707 at L = 25: status $rc, $(tail -1 g4.log | cut -c1-200)"
fi
[ $fails = 0 ] && say "S4 AND S5 GATES PASSED" || say "S4 AND S5 GATES: $fails FAILED"
