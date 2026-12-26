#!/bin/bash
# runs/route/make_route.sh DIR : the IP files and the route file of the whole run of `rank334`, in the order of the
# route of ../RUNBOOK.md (sections 6.1 to 6.4), made with the programs of the unverified route:
#
#   A  the 38 classes above plane class 619, each from the bound of Tomar's table to the bound of the list below, one
#      raise a step (`mkipS9`, as ../sub_raise.sh; the second step of a class names its own bound), then a step by
#      the transposition for every class that the IP of class 619 takes at the bound of its transpose;
#   B  the 13 plane raises at L = 24 (`mkipS9`, then ../iptr.py, which adds the transposition to the group of a
#      class that is equal to its transpose), and the four planes that get their bound by the transposition;
#   C  class 619 at L = 24, with the bounds of step A;
#   D  the points 707 and 708 at L = 26 (`../ip334`), with the 18 planes at 25: the raise of point 707 from 26 to 27,
#      and point 708 at 26 in lift mode (stage S9c of ../PLAN_334.md: no 26 terms modulo v3 have a small lift; the
#      main session found decompositions of T modulo v3 with 26 terms, commit 6c9a921, so 708 cannot be raised);
#   E  the finer last step (stage S9d): 707 at 27, 708 at 26 (Tomar's table) and no small lift of 26 terms at 708.
#
# Nothing here is trusted: the verified call checks every row of every IP against the bounds that its ladder has at
# that step, so a wrong order or a wrong bound makes a step fail.  The script only writes files; it runs no search.
# Two classes are transposes of each other, up to the maps a -> P a Q, when they have one class of <3,3,3> (the
# column cls333 of seeded334.tsv), as ../run_plane4.sh takes it.
#
# Output in DIR: route.txt (a step a line, with the names of the IP files of DIR), the IP files, make_route.log.
# Environment: B334 (Tomar's archive, default ~/projects/rank444-f2-search).
set -u
D=${1:?the folder for the IP files and the route}
HERE=$(cd "$(dirname "$0")/../.." && pwd); R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
mkdir -p "$D" || exit 2; D=$(cd "$D" && pwd); cd "$D" || exit 2
LOG=$D/make_route.log; : > "$LOG"; : > route.txt
TARGET="132=19,146=19,221=22,374=22,376=22,399=22,401=22,412=22,413=22,419=22,420=23,427=23,429=23,430=22,433=23,434=23,438=22,439=23,442=22,443=23,446=23,447=23,450=23,451=22,452=23,454=23,455=22,459=23,460=23,461=22,462=23,463=23,464=23,465=23,466=23,470=23,471=23,472=23"
PLANES="659 657 668 685 679 680 678 687 683 673 677 682 658"
ASSUME="658,677,683,679,659,682,680,673,668,619,657,687,678,685"
# the bounds of mkipS9 beside the seeded table: his raised lines and planes, one higher
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
seeded() { python3 -I - "$I/seeded334.tsv" "$1" <<'PY'
import csv, sys
print({int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}[int(sys.argv[2])])
PY
}
# with_tp LIST: the classes of the list and the classes of their transposes, each at the largest bound of its group
# (an entry is c=b; for a list of classes without bounds: the classes alone)
with_tp() { python3 -I - "$I/seeded334.tsv" "$1" <<'PY'
import csv, sys
k = {int(r['idx']): r['cls333'] for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
out = {}
for e in sys.argv[2].split(','):
    c, _, b = e.partition('=')
    for d in k:
        if k[d] == k[int(c)]: out[d] = max(out.get(d, ''), b, key=lambda s: int(s or 0))
print(','.join('%d=%s' % (c, out[c]) if out[c] else str(c) for c in sorted(out)))
PY
}
# tr_steps LIST: for every class d that with_tp adds to the list, or lifts above its own entry, the line "tr d c" with
# a class c of the list that has that bound and the cls333 of d
tr_steps() { python3 -I - "$I/seeded334.tsv" "$1" <<'PY'
import csv, sys
k = {int(r['idx']): r['cls333'] for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
own = {}
for e in sys.argv[2].split(','):
    c, _, b = e.partition('=')
    own[int(c)] = int(b or 0)
for d in sorted(k):
    grp = [c for c in own if k[c] == k[d]]
    if not grp: continue
    best = max(grp, key=lambda c: own[c])
    if d != best and own.get(d, -1) < own[best]: print('tr %d %d' % (d, best))
PY
}
mk() {  # mk CLASS L FILE RAISELIST : the IP of mkipS9, with the transposition added when the class equals its transpose
  "$B/mkipS9" "$I/seeded334.tsv" "$1" "$2" "$3" --raise "$4" --maxgroup 2048 >> "$LOG" 2>&1 || { echo "mkipS9 failed for class $1 at L = $2 (see $LOG)"; exit 1; }
  if [ "${5:-}" = tr ]; then
    python3 -I "$R/iptr.py" "$3" "$I/seeded334.tsv" "$1" "$3.tr" >> "$LOG" 2>&1; rc=$?
    if [ $rc -eq 0 ]; then mv "$3.tr" "$3"; elif [ $rc -ne 3 ]; then echo "iptr.py failed for class $1 (see $LOG)"; exit 1; fi
  fi
}
# --- A
echo "# step A: the classes above class 619" >> route.txt
for e in $(echo "$TARGET" | tr ',' ' '); do
  c=${e%%=*}; b=${e##*=}; s=$(seeded "$c"); L=$s
  while [ "$L" -lt "$b" ]; do
    x=""; [ "$L" -gt "$s" ] && x=",$c=$L"
    mk "$c" "$L" "a_c${c}_L$L.txt" "$RAISE$x"
    echo "raise $c a_c${c}_L$L.txt" >> route.txt
    L=$((L+1))
  done
done
tr_steps "$TARGET" >> route.txt
# --- B
echo "# step B: the 13 plane raises at L = 24" >> route.txt
for c in $PLANES; do
  mk "$c" 24 "b_c${c}_L24.txt" "$RAISE" tr
  echo "raise $c b_c${c}_L24.txt" >> route.txt
done
tr_steps "$(for c in $PLANES; do printf '%s=25,' "$c"; done | sed 's/,$//')" >> route.txt
# --- C
echo "# step C: class 619 at L = 24" >> route.txt
mk 619 24 c_c619_L24.txt "$RAISE,$(with_tp "$TARGET")" tr
echo "raise 619 c_c619_L24.txt" >> route.txt
tr_steps "619=25" >> route.txt
# --- D
echo "# step D: the two points at L = 26" >> route.txt
for c in 707 708; do
  "$R/ip334" "$I/seeded334.tsv" "$I/table_v2.tsv" "$c" 26 "d_c${c}_L26.txt" --assume-classes "$(with_tp "$ASSUME")" >> "$LOG" 2>&1 || { echo "ip334 failed for class $c (see $LOG)"; exit 1; }
  python3 -I "$R/iptr.py" "d_c${c}_L26.txt" "$I/seeded334.tsv" "$c" "d_c${c}_L26.txt.tr" >> "$LOG" 2>&1; rc=$?
  if [ $rc -eq 0 ]; then mv "d_c${c}_L26.txt.tr" "d_c${c}_L26.txt"; elif [ $rc -ne 3 ]; then echo "iptr.py failed for class $c (see $LOG)"; exit 1; fi
  if [ "$c" = 707 ]; then echo "raise $c d_c${c}_L26.txt" >> route.txt; else echo "lift $c d_c${c}_L26.txt" >> route.txt; fi
done
# --- E
echo "# step E: the finer last step" >> route.txt
echo "lastfine 707 708" >> route.txt
echo "route.txt: $(grep -c '^raise' route.txt) raises, $(grep -c '^lift' route.txt) raise in lift mode, $(grep -c '^tr' route.txt) steps by the transposition, the finer last step; $(ls | grep -c '_L[0-9]*.txt$') IP files in $D"
