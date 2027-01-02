#!/bin/bash
# runs/mono/gate.sh [WORK] : the gate of the route step `mono C C2` of the driver rank334 (2027-01-01): class C gets
# the bound of class C2 when a map a -> P a Q, or a -> P a^T Q, sends the representative of C into the
# representative of C2.  The driver only finds the map; the verified Ladder::mono checks it and gives the bound.
#  1. the three containments of ../caps: with the bound of class 690 taken out of the table (--set 690=0), the
#     classes 689, 690 and 706 get 22, 22 and 24 from the classes 596, 601 and 691;
#  2. a containment that needs the transposition: the line class 689 (basis 1,2) lies in no plane of class 601, and
#     its transpose does: class 689 gets the bound 22 of class 601;
#  3. a containment that gives nothing new: the point class 707 lies in a line of class 691 (24), and the table has
#     26 for it: the step passes and no bound is above the table at the end;
#  4. containments that do not hold: a plane class in a line class (596 in 689), a line class in another line class
#     (691 in 689), a point of rank two in a line of matrices of rank one (707 in 689): each route stops at the
#     step with the line "no map", and no bound is above the table at the end;
#  5. a step by the transposition keeps its words (tr 660 673: class 660 gets the 24 of class 673);
#  6. a class that is not in the table (mono 710 0): the program stops before the call.
# Every call ends with "NOT PROVED" and the exit code 1 (101 in case 6): no route here has a last step.
# usage: bash runs/mono/gate.sh [WORK]      (about a minute; one thread a call)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
OUT=$HERE/runs/mono/gate.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
ok() { say "ok   $*"; }
bad() { say "FAIL $*"; fails=$((fails+1)); }
: > "$OUT"
say "the gate of the route step mono, $(date '+%Y-%m-%d %H:%M')"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
cp "$HERE/oracle/target/release/rank334" "$W/" || exit 2
RK=$W/rank334; T=$I/table_v2.tsv
say "rank334 sha256 $(shasum -a 256 "$RK" | cut -c1-64)"
run() {  # run NAME SET ROUTE-LINES... : the driver on a route of these lines; the log is NAME.log, the code in rc
  local name=$1 set=$2; shift 2
  printf '%s\n' "$@" > "$name.route"
  rm -f "$name.log"
  if [ -n "$set" ]; then nice -n 10 "$RK" "$T" "$name.route" --set "$set" > "$name.log" 2>&1; else nice -n 10 "$RK" "$T" "$name.route" > "$name.log" 2>&1; fi
  rc=$?
}
has() { grep -qF "$2" "$1.log"; }
above() { grep "^bounds above the table at the end" "$1.log" | sed 's/.*has its bound): //'; }

# 1. the three containments of ../caps
run g1 690=0 "mono 689 596" "mono 690 601" "mono 706 691"
[ $rc = 1 ] && has g1 "step 0: BOUND class 689 by a containment in class 596 (bound 22 now)" && has g1 "step 1: BOUND class 690 by a containment in class 601 (bound 22 now)" \
  && has g1 "step 2: BOUND class 706 by a containment in class 691 (bound 24 now)" && [ "$(above g1)" = "689=22,690=22,706=24" ] \
  && ok "1 the classes 689, 690 and 706 get 22, 22 and 24 from the classes 596, 601 and 691; above the table at the end: $(above g1)" \
  || bad "1 status $rc; above the table: $(above g1); $(grep -c BOUND g1.log) BOUND lines"
# 2. a containment that needs the transposition
run g2a "" "mono 689 601"
[ $rc = 1 ] && has g2a "step 0: BOUND class 689 by a containment in class 601 (bound 22 now)" && [ "$(above g2a)" = "689=22" ] \
  && ok "2 class 689 gets the 22 of class 601, in which only its transpose lies" || bad "2 status $rc; above the table: $(above g2a)"
# 3. a containment that gives nothing new
run g3 "" "mono 707 691"
[ $rc = 1 ] && has g3 "step 0: BOUND class 707 by a containment in class 691 (bound 26 now)" && [ "$(above g3)" = "none" ] \
  && ok "3 class 707 in class 691: the step passes, the bound stays 26, nothing is above the table" || bad "3 status $rc; above the table: $(above g3)"
# 4. containments that do not hold
for p in "596 689" "691 689" "707 689"; do set -- $p
  run "g4_$1" "" "mono $1 $2" "mono 689 596"
  [ $rc = 1 ] && has "g4_$1" "step 0: no map a -> P a Q or a -> P a^T Q sends the representative of class $1 into the representative of class $2" \
    && ! grep -q "BOUND" "g4_$1.log" && [ "$(above "g4_$1")" = "none" ] \
    && ok "4 class $1 in class $2: no map, the route stops, nothing is above the table" || bad "4 class $1 in class $2: status $rc; above the table: $(above "g4_$1"); $(grep -c BOUND "g4_$1.log") BOUND lines"
done
# 5. a step by the transposition keeps its words
run g5 "" "tr 660 673"
[ $rc = 1 ] && has g5 "step 0: BOUND class 660 by the transposition (bound 24 now)" && [ "$(above g5)" = "none" ] \
  && ok "5 tr 660 673: BOUND class 660 by the transposition (bound 24 now)" || bad "5 status $rc; $(grep 'step 0' g5.log | cut -c1-120)"
# 6. a class that is not in the table
run g6 "" "mono 710 0"
[ $rc = 101 ] && has g6 "a class of the route that is not in the table: mono 710 0" && ! grep -q "BOUND\|bounds above" g6.log \
  && ok "6 mono 710 0: the program stops before the call" || bad "6 status $rc; $(tail -1 g6.log | cut -c1-160)"
[ $fails = 0 ] && say "MONO GATE PASSED" || say "MONO GATE: $fails FAILED"
