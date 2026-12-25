#!/bin/bash
# exp/ladder619.sh DIR [CLASS...] : proves again the bounds of the 38 classes above plane class 619 that its raise
# takes as RAISEX (run_plane4.sh).  Each class S + <v> or S + <v, w> gets the steps of sub_raise.sh from the bound of
# Tomar's table up to the bound listed below (a step from its own bound L: a search of length L over the IP of the
# class, every leaf refuted).  A step rests on Tomar's table for every other class and on the step before it for its
# own class; no step uses another class of this list.  A step that ends OPEN (a leaf over the time limit) gets
# mopup_open.sh; exp/collect_raises.py then counts it.
#   DIR       the folder of the steps (s<C>_L<b>/), made if it is missing; a step with a result line is kept
#   CLASS...  only these classes (default: all 38)
# Environment: STH, CTH (threads of the search and of leafcheck, default 4 and 4), SECS (limit of a search, default
# 900), LEAFSECS (limit of a leaf, default 300), B334 (Tomar's archive, default ~/projects/rank444-f2-search).
# The last lines: the list that exp/collect_raises.py reads from DIR, and whether it holds the list below.
# First run: 2026-12-24 on the Mac (runs/gate/class619_ladder_2026-12-24.txt, sections 1 to 4).
set -u
D=${1:?folder of the steps}; shift
HERE=$(cd "$(dirname "$0")/.." && pwd); B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
TARGET="132=19,146=19,221=22,374=22,376=22,399=22,401=22,412=22,413=22,419=22,420=23,427=23,429=23,430=22,433=23,434=23,438=22,439=23,442=22,443=23,446=23,447=23,450=23,451=22,452=23,454=23,455=22,459=23,460=23,461=22,462=23,463=23,464=23,465=23,466=23,470=23,471=23,472=23"
mkdir -p "$D" || exit 2; D=$(cd "$D" && pwd)
only=" $* "
for e in $(echo "$TARGET" | tr ',' ' '); do
  c=${e%%=*}; b=${e##*=}
  [ $# -gt 0 ] && case "$only" in *" $c "*) ;; *) continue;; esac
  s=$(python3 -I - "$I/seeded334.tsv" "$c" <<'PY'
import csv, sys
print({int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}[int(sys.argv[2])])
PY
)
  L=$s
  while [ "$L" -lt "$b" ]; do
    S=$D/s${c}_L$L
    if ! head -1 "$S/result.txt" 2> /dev/null | grep -q -E "RAISED to $((L+1))|OPEN"; then
      x=""; [ "$L" -gt "$s" ] && x="$c=$L"
      RAISEX=$x B334=$B334 CTH=${CTH:-4} SECS=${SECS:-900} LEAFSECS=${LEAFSECS:-300} SUB_DIR=$S bash "$HERE/sub_raise.sh" "$c" "$L" "${STH:-4}" > "$S.out" 2>&1
    fi
    r=$(head -1 "$S/result.txt" 2> /dev/null | cut -c1-200)
    case "$r" in
      *"RAISED to $((L+1))"*) ;;
      *"OPEN"*) B334=$B334 bash "$HERE/mopup_open.sh" "$S" "$c" "${CTH:-4}" --gauge
                head -1 "$S/open_decided.txt" 2> /dev/null | grep -q '^UNSAT' || { echo "class $c at L = $L: a leaf over the limit is not refuted: $(head -1 "$S/open_decided.txt" 2> /dev/null | cut -c1-120)"; break; } ;;
      *) echo "class $c at L = $L: $r"; break;;
    esac
    echo "$(date '+%F %T') class $c: $L -> $((L+1))  ($(echo "$r" | sed -E 's/.*; (leaves [0-9]+): .*/\1/' | cut -c1-40))"
    L=$((L+1))
  done
done
got=$(python3 -I "$HERE/exp/collect_raises.py" "$D" "$I/seeded334.tsv" | tail -1)
echo "proved in $D: $got"
if [ $# -eq 0 ]; then
  if [ "$got" = "$TARGET" ]; then echo "THE LIST IS THE RAISEX LIST OF CLASS 619 (38 classes)"; else echo "THE LIST DIFFERS from the RAISEX list of class 619: $TARGET"; exit 1; fi
fi
