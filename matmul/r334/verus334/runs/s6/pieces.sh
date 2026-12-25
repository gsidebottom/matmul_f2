#!/bin/bash
# The gate of the pieces of a hard leaf (src/kpiece.rs, src/ip_hard.rs): the leaf sets of the S2 gates, each leaf
# through refute_leaf_par as a hard leaf of a raise, its search cut into pieces of at most B nodes (default 2,000, so
# that the leaves are cut often) on TH threads (default 3).  The verdicts must be those of the S2 gates:
#   1. the 64 costly leaves of class 619 (../gate/monster_c619.a): all refuted
#   2. 2,000 leaves of class 619 (../gate/inst126_c619.a): all refuted
#   3. 200 leaves of class 605 that have a completion (../gate/sat_c605.a): none refuted (a completion is found)
#   4. one leaf of class 628 (../gate/open_c628.txt, raw labels, 2,309,384 nodes in one search): refuted
# The leaves with a completion get pieces of BSAT nodes (default 20,000): the pieces run round by round, so a
# completion that the search of the leaf meets early can come late with small pieces (sat39: 7,134 nodes in one
# search; not found in 120 s with pieces of 2,000; 0.12 s with pieces of 20,000).  A refuted leaf has every piece
# searched, so there the order does not matter.  A leaf with a completion gets at most 2,000,000 nodes (no new round
# after them; the S2 gate gave the search of such a leaf 300,000), so some end without a completion: not refuted.
# usage: [TH=3] [B=2000] [BSAT=20000] bash runs/s6/pieces.sh [WORK]
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
I=${I:-$HOME/projects/rank444-f2-search/src/search/inputs}
W=${1:-$(mktemp -d)}; mkdir -p "$W"
TH=${TH:-3}; B=${B:-2000}; BSAT=${BSAT:-20000}
OUT=$HERE/runs/s6/pieces.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
: > "$OUT"
say "S6 gate of the pieces, $(date '+%Y-%m-%d %H:%M'), $TH threads, pieces of at most $B nodes ($BSAT for the leaves with a completion)"
( cd "$HERE" && cargo build -j 3 --release --offline --example ksolve_v > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
cp "$HERE/target/release/examples/ksolve_v" "$W/ksolve_v" || exit 2; K=$W/ksolve_v
run() { # name class file want_unsat want_total budget [extra]
  local name=$1 c=$2 f=$3 wu=$4 wt=$5 bb=$6; shift 6
  "$K" "$I/seeded334.tsv" "$c" "$f" --pairsym --gauge --pieces "$TH" "$bb" "$@" > "$W/$name.res" 2> "$W/$name.err"
  local u n s
  u=$(grep -c "^UNSAT" "$W/$name.res"); n=$(grep -c "^UNSAT\|^NOTREFUTED" "$W/$name.res"); s=$(grep -c "sat 1 " "$W/$name.res")
  if [ "$u" = "$wu" ] && [ "$n" = "$wt" ]; then say "ok   $name: leaves $n, refuted $u, a completion found in $s"
  else say "FAIL $name: leaves $n, refuted $u (expected $wu of $wt), a completion found in $s"; fails=$((fails+1)); fi
  say "     $(tail -1 "$W/$name.res")"
}
run monster_c619 619 "$R/gate/monster_c619.a" 64 64 "$B"
run inst126_c619 619 "$R/gate/inst126_c619.a" 2000 2000 "$B"
run sat_c605 605 "$R/gate/sat_c605.a" 0 200 "$BSAT" --maxnodes 2000000
run open_c628 628 "$R/gate/open_c628.txt" 1 1 "$B" --raw
[ $fails = 0 ] && say "S6 PIECES GATE PASSED" || say "S6 PIECES GATE: $fails FAILED"
