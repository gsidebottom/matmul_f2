#!/bin/bash
# The gate of stage S9d (the finer last step and the one call) through oracle/src/bin/rank334.rs, on a planted table:
# Tomar's table with the 17 plane classes (689 to 705) at 26 and point 707 at 27.  Every statement of these runs is
# about that changed table, not about Tomar's: the planes at 26 leave the point IP of class 708 at L = 26 without a
# solution, so its raise in lift mode is short, and the whole way of the finer last step runs in minutes.
#  1. the route `lift 708 P; lastfine 707 708` (P: the point IP of class 708 at L = 26 made by ../ip334 with the
#     planted planes): NO LIFT for class 708 at 26, then the finer last step passes: PROVED (a statement about the
#     changed table);
#  2. the finer last step without the raise in lift mode: NOT PROVED;
#  3. the old last step after the raise in lift mode (class 708 has the bound 26 only): NOT PROVED;
#  4. the finer last step with point 707 at its bound 26 of Tomar's table: NOT PROVED;
#  5. the old last step with both points planted at 27 (the gate 3 of runs/s4/gate.sh, shortened): PROVED.
# usage: [TH=4] bash runs/s9/gate_last.sh [WORK]
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
TH=${TH:-4}
OUT=$HERE/runs/s9/gate_last.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
ok() { say "ok   $*"; }
bad() { say "FAIL $*"; fails=$((fails+1)); }
: > "$OUT"
say "S9d gate (the finer last step and the one call, on a planted table), $(date '+%Y-%m-%d %H:%M'), $TH threads"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
cp "$HERE/oracle/target/release/rank334" "$W/" || exit 2
RK=$W/rank334; T=$I/table_v2.tsv
PL=$(for c in $(seq 689 705); do printf '%s=26,' "$c"; done); PL=${PL%,}
"$R/ip334" "$I/seeded334.tsv" "$T" 708 26 p708_26.txt --assume-classes "$PL" > mkip.log 2>&1 || { say "FAIL ip334 (see $W/mkip.log)"; exit 1; }
printf 'lift 708 p708_26.txt\nlastfine 707 708\n' > r1.txt
printf 'lastfine 707 708\n' > r2.txt
printf 'lift 708 p708_26.txt\nlast 707 708\n' > r3.txt
printf 'last 707 708\n' > r5.txt
run() { # name route sets
  nice -n 10 "$RK" "$T" "$2" --threads "$TH" --set "$3" > "$1.log" 2>&1; echo $?
}
rc=$(run g1 r1.txt "707=27,$PL")
if [ "$rc" = 0 ] && grep -q "NO LIFT class 708 (no small lift of 26 now)" g1.log && grep -q "^PROVED by the verified call rank334_prove" g1.log; then
  ok "1 lift 708 then lastfine 707 708 with the planes and 707 planted: $(grep 'NO LIFT' g1.log | cut -c1-90); PROVED (a statement about the changed table)"
else bad "1 lift then lastfine: status $rc, $(tail -2 g1.log | tr '\n' ' ' | cut -c1-300)"; fi
rc=$(run g2 r2.txt "707=27,$PL")
if [ "$rc" = 1 ] && grep -q "^NOT PROVED" g2.log && grep -q "the last step FAILED" g2.log; then ok "2 lastfine without the raise in lift mode: NOT PROVED"
else bad "2 lastfine without the lift: status $rc, $(tail -1 g2.log | cut -c1-200)"; fi
rc=$(run g3 r3.txt "707=27,$PL")
if [ "$rc" = 1 ] && grep -q "^NOT PROVED" g3.log && grep -q "NO LIFT class 708" g3.log && grep -q "the last step FAILED" g3.log; then ok "3 the old last step after the raise in lift mode: NOT PROVED"
else bad "3 the old last step after the lift: status $rc, $(tail -1 g3.log | cut -c1-200)"; fi
rc=$(run g4 r1.txt "$PL")
if [ "$rc" = 1 ] && grep -q "^NOT PROVED" g4.log && grep -q "the last step FAILED" g4.log; then ok "4 lastfine with point 707 at 26: NOT PROVED"
else bad "4 lastfine with 707 at 26: status $rc, $(tail -1 g4.log | cut -c1-200)"; fi
rc=$(run g5 r5.txt "707=27,708=27")
if [ "$rc" = 0 ] && grep -q "^PROVED by the verified call rank334_prove" g5.log; then ok "5 the old last step with both points planted at 27: PROVED (a statement about the changed table)"
else bad "5 the old last step with 27 and 27: status $rc, $(tail -1 g5.log | cut -c1-200)"; fi
[ $fails = 0 ] && say "S9d GATE PASSED" || say "S9d GATE: $fails FAILED"
