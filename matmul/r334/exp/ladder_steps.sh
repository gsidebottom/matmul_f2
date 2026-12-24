#!/bin/bash
# exp/ladder_steps.sh LIMIT ENTRY... : for each entry class:partner:bound, raise steps of sub_raise.sh from that bound while a
# step ends "RAISED" within a search limit of LIMIT seconds (at most 4 steps); a line "class partner from to: last
# result" goes to ladder3.txt (appended).  Environment: STEPSECS (limit of a whole step, default LIMIT + 900), STH
# and CTH (threads of the search and of leafcheck, default 4 each), LEAFSECS (limit of a leaf, default 120)
HERE=$(cd "$(dirname "$0")/.." && pwd); B334=${B334:-$HOME/projects/rank444-f2-search}
W=${LADDER_DIR:-$HERE/runs/sub619}; mkdir -p "$W"; cd "$W" || exit 2
lim=$1; shift
for e in "$@"; do
  c=${e%%:*}; r=${e#*:}; p=${r%%:*}; b0=${r##*:}; b=$b0; last=""
  s=$(python3 -I - "$B334/src/search/inputs/seeded334.tsv" $c <<'PY'
import csv, sys
print({int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}[int(sys.argv[2])])
PY
)
  for step in $(seq 1 ${MAXSTEPS:-4}); do
    x=""; [ "$b" -gt "$s" ] && x="$c=$b"
    RAISEX=$x CTH=${CTH:-4} SECS=$lim LEAFSECS=${LEAFSECS:-120} SUB_DIR=$PWD/s${c}_L$b timeout ${STEPSECS:-$((lim + 900))} bash "$HERE/sub_raise.sh" $c $b ${STH:-4} > s${c}_L$b.out 2>&1
    last=$(cut -c1-300 s${c}_L$b/result.txt 2> /dev/null); [ -z "$last" ] && last="no result (time limit of the step)"
    echo "$(date '+%F %T') $last"
    case "$last" in *"RAISED to $((b+1))"*) b=$((b+1));; *) break;; esac
  done
  echo "$c $p $b0 $b: $last" >> ladder3.txt
done
echo "$(date '+%F %T') all done"
