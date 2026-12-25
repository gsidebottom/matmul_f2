#!/bin/bash
# The gate of stage S7 (the port of the speedups of ../ccore.rs commit 30d90e0 into the verified completion search):
# the verified search (examples/ksolve_v.rs) on the leaf sets of the gates of that commit
# (../runs/gate/ccore_fast_2026-12-24.txt).  The sets are copies, in set/, of ../runs/scratch_keep_2026-12-25/night2/set.
# Every output line (verdict and node count of each leaf, and a completion when one is found) must equal the line
# of the verified search before the port (vbase/, made with MAKEBASE=1): the port keeps the tree.  For information,
# the lines are also compared with those of the unverified csolve of commit 2774723 (base/): on the sets without a
# completion they are the same; a search with a completion stops at its first one, and the verified search takes
# the children of a node in another order, so there the node counts differ.
# usage: [TH=3] [SETS="mon pt ..."] [MAKEBASE=1] bash runs/s7/gate.sh [WORK]
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
D=$HERE/runs/s7
I=${I:-$HOME/projects/rank444-f2-search/src/search/inputs}
W=${1:-$(mktemp -d)}; mkdir -p "$W"
TH=${TH:-3}
OUT=$D/gate.txt
( cd "$HERE" && cargo build -j 3 --release --offline --example ksolve_v > "$W/build.log" 2>&1 ) || { echo "FAIL build"; exit 1; }
cp "$HERE/target/release/examples/ksolve_v" "$W/ksolve_v" || exit 2; K=$W/ksolve_v
# name class leaves options...
DEFS='mon 619 monster_c619.a --pairsym --gauge
mon_nogauge 619 mon6.a --pairsym --maxnodes 200000
pt 707 pt707_7839.a --pairsym
lf58 707 leaf58.a --pairsym --maxnodes 2000000
ptab 707 ptab.a --pairsym --maxnodes 300000
ptab_gauge 707 ptab.a --pairsym --gauge --maxnodes 300000
s658_nops 658 s658_3000.a
s658_gauge 658 s658_3000.a --pairsym --gauge
sat595 595 sat100_595.a --pairsym --maxnodes 30000
sat605 605 sat100_605.a --pairsym --maxnodes 30000
sat610 610 sat100_610.a --pairsym --maxnodes 30000
sat690 690 sat100_690.a --pairsym --maxnodes 30000
sat706 706 sat100_706.a --pairsym --maxnodes 30000
sat605_gauge 605 sat100_605.a --pairsym --gauge --maxnodes 30000'
SETS=${SETS:-$(echo "$DEFS" | awk '{print $1}' | tr '\n' ' ')}
run1() { # name
  local line; line=$(echo "$DEFS" | awk -v n="$1" '$1 == n')
  set -- $line; local name=$1 c=$2 f=$3; shift 3
  /usr/bin/time -l "$K" "$I/seeded334.tsv" "$c" "$D/set/$f" "$@" > "$W/$name.out" 2> "$W/$name.err"
}
export -f run1; export DEFS K I D W
echo "$SETS" | tr ' ' '\n' | grep . | xargs -P "$TH" -I{} bash -c 'run1 {}'
fails=0
: > "$OUT"
echo "S7 gate, $(date '+%Y-%m-%d %H:%M'), $TH processes" | tee -a "$OUT"
mkdir -p "$D/vbase"
for name in $SETS; do
  grep -v "^TOTAL" "$W/$name.out" > "$W/$name.res"
  [ "${MAKEBASE:-0}" = 1 ] && cp "$W/$name.res" "$D/vbase/$name.res"
  b=$D/vbase/$name.res
  cs=$(cmp -s <(sed -E 's/ \| verified [01] \| B.*//' "$W/$name.res") <(sed -E 's/ \| verified [01] \| B.*//' "$D/base/base_$name.res" 2>/dev/null) && echo "as csolve" || echo "not as csolve")
  n=$(grep -c . "$W/$name.res"); nb=$(grep -c . "$b")
  nodes=$(sed -E 's/.*nodes ([0-9]+).*/\1/' "$W/$name.res" | awk '{s+=$1} END{print s}')
  cyc=$(grep "cycles elapsed" "$W/$name.err" | awk '{print $1}')
  if [ "$n" -gt 0 ] && [ "$n" = "$nb" ] && cmp -s "$W/$name.res" "$b"; then
    echo "ok   $name: $n leaves, nodes $nodes, every line as before the port ($cs); cycles $cyc" | tee -a "$OUT"
  else
    echo "FAIL $name: $n lines (base $nb), nodes $nodes; first difference: $(diff "$W/$name.res" "$b" | head -3 | tr '\n' ' ' | cut -c1-240)" | tee -a "$OUT"
    fails=$((fails+1))
  fi
done
[ $fails = 0 ] && echo "S7 GATE PASSED" | tee -a "$OUT" || echo "S7 GATE: $fails FAILED" | tee -a "$OUT"
