#!/bin/bash
# The gate of stage S9c (the raise of a point in lift mode) through oracle/src/bin/raise_v.rs:
#  1. class 707 (the point v2 = 10) at L = 25 (the IP of ../ip334): in the normal mode without the rule for equal
#     first factors (--nogauge) RAISED from 25 to 26; in lift mode (the step lift:IP:707) NO LIFT at R = 25; the
#     same leaves and the same counts of the completion search (its leaf has no completion, so the lift test never
#     runs);
#  2. negative tests at run time: a wrong full witness for one group element (--badfwit): NOT PROVED at stage 3 (the
#     verified check of the group); the lift mode with the rule for equal first factors on (--liftgauge): NOT PROVED
#     (ip_prove refuses it before the group);
#  3. with FULL=1: class 708 (the point v3 = 84) at L = 25 in both modes, as in 1 (no leaf; 31 minutes a run).
# The counts compared are the leaves, the cuts that failed their check and the counts of the completion search.  The
# nodes and the cuts used of the profile search are not: the spill gives jobs back by timing, so they differ from run
# to run of the same IP (class 708 at L = 25: 8,527,837, 8,525,445 and 8,534,319 nodes in three runs, 2026-12-25).
# usage: [TH=4] [FULL=1] bash runs/s9/gate_raise.sh [WORK]      (about 12 minutes on 4 threads; FULL adds about 62)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
TH=${TH:-4}
OUT=$HERE/runs/s9/gate_raise.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
ok() { say "ok   $*"; }
bad() { say "FAIL $*"; fails=$((fails+1)); }
: > "$OUT"
say "S9c gate (the raise of a point in lift mode), $(date '+%Y-%m-%d %H:%M'), $TH threads"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
cp "$HERE/oracle/target/release/raise_v" "$W/" || exit 2
RV=$W/raise_v; T=$I/table_v2.tsv
for c in 708 707; do
  [ -s ip${c}_25.txt ] || "$R/ip334" "$I/seeded334.tsv" "$T" $c 25 ip${c}_25.txt > mkip$c.log 2>&1 || { say "FAIL ip334 $c"; exit 1; }
done
counts() { grep '^search: ' "$1" | sed -E 's/^search: nodes [0-9]+ (leaves [0-9]+) dropped [0-9]+ cuts used [0-9]+ cuts that failed their check ([0-9]+); (completion search: [^;]*);.*/\1, failed cuts \2, \3/'; }
both() { # class
  local c=$1
  nice -n 10 "$RV" "$T" ip${c}_25.txt:$c --nogauge --threads "$TH" > g${c}n.log 2>&1; local rc1=$?
  nice -n 10 "$RV" "$T" lift:ip${c}_25.txt:$c --threads "$TH" > g${c}l.log 2>&1; local rc2=$?
  if [ $rc1 = 0 ] && grep -q "^RAISED class $c from 25 to 26" g${c}n.log; then ok "class $c at L = 25, normal mode without the rule: $(grep '^RAISED' g${c}n.log | cut -c1-70)"
  else bad "class $c normal mode: status $rc1, $(tail -1 g${c}n.log | cut -c1-200)"; fi
  if [ $rc2 = 0 ] && grep -q "^NO LIFT class $c at R = 25" g${c}l.log; then ok "class $c at L = 25, lift mode: $(grep '^NO LIFT' g${c}l.log | cut -c1-120)"
  else bad "class $c lift mode: status $rc2, $(tail -1 g${c}l.log | cut -c1-200)"; fi
  if [ "$(counts g${c}n.log)" = "$(counts g${c}l.log)" ] && [ -n "$(counts g${c}n.log)" ]; then ok "class $c, the same counts in both modes: $(counts g${c}l.log)"
  else bad "class $c, the counts differ: normal [$(counts g${c}n.log)] lift [$(counts g${c}l.log)]"; fi
}
# 1. class 707 at L = 25, both modes
both 707
# 2. negative tests at run time
nice -n 10 "$RV" "$T" lift:ip707_25.txt:707 --threads "$TH" --badfwit > g3a.log 2>&1; rc=$?
if [ $rc = 1 ] && grep -q "^NOT PROVED no lift of class 707 at R = 25 (stage 3)" g3a.log; then ok "3 a wrong full witness: $(grep '^NOT PROVED' g3a.log)"
else bad "3 a wrong full witness: status $rc, $(tail -1 g3a.log | cut -c1-200)"; fi
nice -n 10 "$RV" "$T" lift:ip707_25.txt:707 --threads "$TH" --liftgauge > g3b.log 2>&1; rc=$?
if [ $rc = 1 ] && grep -q "^NOT PROVED no lift of class 707 at R = 25 (stage 2)" g3b.log; then ok "3 lift mode with the rule for equal first factors: $(grep '^NOT PROVED' g3b.log)"
else bad "3 lift mode with the rule: status $rc, $(tail -1 g3b.log | cut -c1-200)"; fi
# 3. class 708 at L = 25, both modes
[ "${FULL:-0}" = 1 ] && both 708
[ $fails = 0 ] && say "S9c GATE PASSED" || say "S9c GATE: $fails FAILED"
