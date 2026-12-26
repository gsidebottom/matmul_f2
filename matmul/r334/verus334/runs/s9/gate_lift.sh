#!/bin/bash
# The gate of stage S9a (the verified lift test, src/lift.rs) through examples/lift_v.rs:
#  1. the 8 completions of the four leaves of class 708 at L = 26 that ../exp/allcomp lists with the pair symmetry, and
#     the 1,840 that it lists without it (all members of two classes under GL4 a leaf, least remainder rank 3): every
#     one must pass (nolift 1);
#  2. planted: each of the four completions in a target where a lift leaves a remainder of rank 0, 1 or 2; the answer
#     must agree with the least rank over all 2^26 lifts (Gray code): nolift 1 exactly when it is 2 or more;
#  3. random: 600 cases with 16 terms and 240 with 20 (as ../exp/lifttest.rs), the same agreement.
# The inputs are the main session's files (read only): ../runs/raise4/c708_L26/completions.txt and the outputs of
# ../exp/allcomp in ../runs/scratch_keep_2026-12-25/allc/r4 (run2.out with the pair symmetry, run3.out without).
# usage: bash runs/s9/gate_lift.sh [WORK]
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
W=${1:-$(mktemp -d)}; mkdir -p "$W"
OUT=$HERE/runs/s9/gate_lift.txt
( cd "$HERE" && cargo build -j 3 --release --offline --example lift_v > "$W/build.log" 2>&1 ) || { echo "FAIL build"; exit 1; }
cp "$HERE/target/release/examples/lift_v" "$W/lift_v" || exit 2; K=$W/lift_v
C=$R/runs/raise4/c708_L26/completions.txt
A=$R/runs/scratch_keep_2026-12-25/allc/r4
fails=0
: > "$OUT"
say() { echo "$1" | tee -a "$OUT"; }
say "S9a gate (the verified lift test), $(date '+%Y-%m-%d %H:%M')"
for f in run2 run3; do
  /usr/bin/time -l "$K" comps "$C" "$A/$f.out" 84 > "$W/comps_$f.txt" 2> "$W/comps_$f.err"
  t=$(grep "^TOTAL" "$W/comps_$f.txt")
  n=$(grep -c "^COMP" "$A/$f.out")
  if echo "$t" | grep -q "TOTAL comps $n nolift $n not-completions 0"; then say "ok   $f: $t (of $n COMP lines); $(awk '/ user /{print $3 " s user"}' "$W/comps_$f.err" | tail -1)"
  else say "FAIL $f: $t (of $n COMP lines)"; fails=$((fails+1)); fi
done
"$K" planted "$C" 84 20261225 > "$W/planted.txt" 2>&1
cat "$W/planted.txt" >> "$OUT"
t=$(grep "^TOTAL" "$W/planted.txt")
if echo "$t" | grep -q "TOTAL planted 12 agree 12" && [ "$(grep -c '^PLANTED.* rank [01] .*nolift 0 | ok' "$W/planted.txt")" = 8 ]; then say "ok   planted: $t, the 8 lifts of rank 0 and 1 rejected"
else say "FAIL planted: $t"; fails=$((fails+1)); fi
for spec in "600 16 7" "240 20 11"; do
  set -- $spec
  "$K" random $1 $2 $3 84 > "$W/random_$2.txt" 2>&1
  t=$(grep "^TOTAL" "$W/random_$2.txt")
  if echo "$t" | grep -q "TOTAL random $1 agree $1 "; then say "ok   random $2 terms: $t"
  else say "FAIL random $2 terms: $t"; fails=$((fails+1)); fi
done
[ $fails = 0 ] && say "S9a GATE PASSED" || say "S9a GATE: $fails FAILED"
