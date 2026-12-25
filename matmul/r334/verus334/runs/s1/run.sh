#!/bin/bash
# runs/s1/run.sh [WORKDIR] : the gate of stage S1 (PLAN_334.md).
#   1. Verus on the crate (sh build.sh, --no-cheating): 0 errors.
#   2. examples/s1_gate.rs: the verified check_sym on symmetries of <3,3,4> and on maps that are not, and the
#      verified quotient map and quotient target of five classes against the files of ../../../leafq.py.
# The output is gate.txt beside this script.  Environment: B334 (Tomar's archive, default
# ~/projects/rank444-f2-search), NT (threads of Verus and of cargo, default 3), CLASSES (default below: a plane with a
# label cap of 4, a plane, the two points of the last step, a class of dimension 4 and one of dimension 5).
set -u
HERE=$(cd "$(dirname "$0")" && pwd); CR=$(cd "$HERE/../.." && pwd); R334=$(cd "$CR/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; NT=${NT:-3}
CLASSES=${CLASSES:-"619 605 707 708 374 132"}
OUT=$HERE/gate.txt
{
echo "gate of stage S1, $(date '+%F %T'), $(uname -s) $(uname -m)"
( cd "$CR" && NT=$NT sh build.sh ) > "$W/verus.out" 2>&1; rc=$?
echo "Verus (rc $rc): $(grep 'verification results' "$W/verus.out")"
( cd "$CR" && cargo build -j "$NT" --release --offline --example s1_gate ) > "$W/cargo.out" 2>&1 || { echo "FAIL cargo build"; tail -5 "$W/cargo.out"; }
seq 1 511 > "$W/all511.txt"
ARGS=""
for c in $CLASSES; do
  mkdir -p "$W/q$c"
  python3 -I "$R334/leafq.py" "$I/seeded334.tsv" "$c" "$W/all511.txt" "$W/q$c" > "$W/q$c/leafq.out" || echo "FAIL leafq.py for class $c"
  ARGS="$ARGS $c $W/q$c/qS_c$c.t $W/q$c/inst_c$c.a"
done
"$CR/target/release/examples/s1_gate" "$I/seeded334.tsv" $ARGS
echo "rc of s1_gate: $?"
} > "$OUT" 2>&1
tail -3 "$OUT"
