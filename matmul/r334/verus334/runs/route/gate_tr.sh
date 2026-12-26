#!/bin/bash
# The gate of the transposition in the group of an IP (2026-12-26).  runs/route/make_route.sh gives the IPs of steps
# B, C and D of the whole run to ../iptr.py, which adds the transposition t(a) = P a^T Q to the group of a class that
# is equal to its transpose (its witness swaps the second and third factors); the group doubles.  In the route that
# is 12 IPs: 9 of the 13 planes of step B (four of them with P, Q not the identity, e.g. class 680: P = (1, 6, 4),
# Q = (1, 2, 6)), class 619 and both points.  No earlier gate ran a verified raise on such an IP: runs/s4/gate.sh
# and the gates of runs/s9 made their IPs with mkipS9 and ../ip334 alone.  Here, on IPs made as make_route.sh makes
# them (mkipS9 with its raise list, or ../ip334, then ../iptr.py, whose log must show the group doubled), each
# through raise_v (the verified ladder; the group check of stage 3 checks the witness of every group element):
#  1. point 707 at L = 25 (P = Q = 1): the raise from 25 to 26 (the table set to 25 for it, as runs/s4/gate.sh):
#     RAISED;
#  2. point 707 at L = 25 in lift mode: NO LIFT class 707 at R = 25 (the group check of lift mode: every element, the
#     transposition too, fixes the point and maps each label's vector into the coset of its image's);
#  3. plane 688 at L = 22 (P = (1, 3, 7), Q = (1, 2, 5)) and 4. plane 621 at L = 22 (P = Q = (2, 1, 4)): the raise
#     from 22 (its bound in Tomar's table) passes the checks before the search: it ends RAISED, or NOT RAISED at
#     stage 5 (a completion: the class has no higher bound), never at stages 0 to 4;
#  5. point 708 at L = 25 in lift mode: NO LIFT class 708 at R = 25 (about 30 minutes on 4 threads).
# A point IP at L = 24 has no element, so it checks no group element: not used.
# usage: [TH=4] bash runs/route/gate_tr.sh [WORK]      (about an hour on 4 threads)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
TH=${TH:-4}
OUT=$HERE/runs/route/gate_tr.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
ok() { say "ok   $*"; }
bad() { say "FAIL $*"; fails=$((fails+1)); }
: > "$OUT"
rm -f ip*.txt *.log
say "gate of the transposition in the group of an IP, $(date '+%Y-%m-%d %H:%M'), $TH threads"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
cp "$HERE/oracle/target/release/raise_v" "$W/" || exit 2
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
# addtr IN CLASS OUT: iptr.py; status 0 only when the group doubled
addtr() {
  python3 -I "$R/iptr.py" "$1" "$I/seeded334.tsv" "$2" "$3" > "iptr_$2.log" 2>&1; local rc=$?
  [ $rc = 0 ] && grep -qE 'group [0-9]+ -> [0-9]+' "iptr_$2.log" && [ -s "$3" ]
}
pq() { echo "$(grep -oE 'P = \([0-9, ]+\), Q = \([0-9, ]+\)' "iptr_$1.log"), $(grep -oE 'group [0-9]+ -> [0-9]+' "iptr_$1.log")"; }
stage() { sed -nE 's/^stage ([0-9]+);.*group elements with witnesses ([0-9]+) checked ([0-9]+);.*/stage \1, group elements checked \3 of \2/p' "$1"; }
# the points
"$R/ip334" "$I/seeded334.tsv" "$T" 707 25 ip707_25.txt > mkip707.log 2>&1 || { say "FAIL ip334 707"; exit 1; }
"$R/ip334" "$I/seeded334.tsv" "$T" 708 25 ip708_25.txt > mkip708.log 2>&1 || { say "FAIL ip334 708"; exit 1; }
if addtr ip707_25.txt 707 ip707_25tr.txt; then
  nice -n 10 ./raise_v "$T" ip707_25tr.txt:707 --set 707=25 --threads "$TH" > g1.log 2>&1; rc=$?
  if [ $rc = 0 ] && grep -q "^RAISED class 707 from 25 to 26" g1.log; then
    ok "1 point 707 at L = 25 ($(pq 707)): $(stage g1.log); $(grep '^RAISED' g1.log | cut -c1-70)"
  else bad "1 point 707 at L = 25: status $rc, $(grep -E '^(RAISED|NOT|stage)' g1.log | tail -2 | tr '\n' ' ' | cut -c1-300)"; fi
  nice -n 10 ./raise_v "$T" lift:ip707_25tr.txt:707 --threads "$TH" > g2.log 2>&1; rc=$?
  if [ $rc = 0 ] && grep -q "^NO LIFT class 707 at R = 25" g2.log; then
    ok "2 point 707 at L = 25 in lift mode: $(stage g2.log); $(grep '^NO LIFT' g2.log | cut -c1-80)"
  else bad "2 point 707 at L = 25 in lift mode: status $rc, $(grep -E '^(NO LIFT|NOT|stage)' g2.log | tail -2 | tr '\n' ' ' | cut -c1-300)"; fi
else bad "1, 2: iptr.py gave point 707 no transposition: $(tail -1 iptr_707.log | cut -c1-200)"; fi
# the planes
n=3
for c in 688 621; do
  "$B/mkipS9" "$I/seeded334.tsv" "$c" 22 "ip${c}_22.txt" --raise "$RAISE" --maxgroup 2048 > "mkip$c.log" 2>&1 || { bad "$n mkipS9 failed for class $c: $(tail -1 mkip$c.log | cut -c1-120)"; n=$((n+1)); continue; }
  if addtr "ip${c}_22.txt" "$c" "ip${c}_22tr.txt"; then
    nice -n 10 timeout 2400 ./raise_v "$T" "ip${c}_22tr.txt:$c" --threads "$TH" > g$n.log 2>&1; rc=$?
    if grep -q "^RAISED class $c from 22 to 23" g$n.log || grep -qE "^NOT RAISED class $c .*stage 5" g$n.log; then
      ok "$n plane $c at L = 22 ($(pq $c)): $(stage g$n.log); $(grep -E '^(RAISED|NOT RAISED)' g$n.log | cut -c1-90)"
    else bad "$n plane $c at L = 22: status $rc, $(grep -E '^(RAISED|NOT|stage)' g$n.log | tail -2 | tr '\n' ' ' | cut -c1-300)"; fi
  else bad "$n iptr.py gave plane $c no transposition: $(tail -1 iptr_$c.log | cut -c1-200)"; fi
  n=$((n+1))
done
# point 708 in lift mode
if addtr ip708_25.txt 708 ip708_25tr.txt; then
  nice -n 10 ./raise_v "$T" lift:ip708_25tr.txt:708 --threads "$TH" > g5.log 2>&1; rc=$?
  if [ $rc = 0 ] && grep -q "^NO LIFT class 708 at R = 25" g5.log; then
    ok "5 point 708 at L = 25 in lift mode ($(pq 708)): $(stage g5.log); $(grep '^NO LIFT' g5.log | cut -c1-80)"
  else bad "5 point 708 at L = 25 in lift mode: status $rc, $(grep -E '^(NO LIFT|NOT|stage)' g5.log | tail -2 | tr '\n' ' ' | cut -c1-300)"; fi
else bad "5 iptr.py gave point 708 no transposition: $(tail -1 iptr_708.log | cut -c1-200)"; fi
[ $fails = 0 ] && say "TRANSPOSITION GATE PASSED" || say "TRANSPOSITION GATE: $fails FAILED"
