#!/bin/bash
# runs/caps/make.sh DIR : the IP files and the route file of raises that should end without a leaf, by the caps of
# the class table alone.  Asked by the paper session on 2027-01-01 for the analysis of <3,4,4> (Greg: "Yes"):
#
#   1  class 689 (basis 1,2) at L = 22      with Tomar's table and no raised bound of our route
#   2  class 690 (basis 1,8) at L = 22      the same
#   3  class 412 at L = 21                  a raise of step A of the route (../route/make_route.sh); step 4 needs it
#   4  class 706 (basis 1) at L = 24        with the bounds that the steps 1 to 3 give
#
# The table of the run is Tomar's table_v2.tsv, the column cert_lb (no value: 0), with --set 689=22,690=22,706=24:
# cert_lb has no value for the classes 689 and 706, and its value 23 for class 690 is lowered to 22.
#
# Every IP is made by mkipS9 of Tomar's archive with --raise for every class: the bound that the ladder of the
# verified call has when it takes that step (the changed table, then one more for each class that an earlier step
# raised).  A row of an IP is "at most L - bound(class of the superspace) terms in that superspace", so no row
# claims more than the ladder has, and none claims less.  Nothing here is trusted: the verified call checks every
# row against its ladder.  The script only writes files; it runs no search.
#
# Output in DIR: route.txt, the four IP files, table.txt (the bounds of the changed table, a class a line),
# raise_<step>.txt (the --raise list of each step), make.log, sha256.txt.
# Environment: B334 (Tomar's archive, default ~/projects/rank444-f2-search).
set -u
D=${1:?the folder for the IP files and the route}
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
SET="689=22,690=22,706=24"
mkdir -p "$D" || exit 2; D=$(cd "$D" && pwd); cd "$D" || exit 2
LOG=$D/make.log; : > "$LOG"; : > route.txt
# bounds TABLE_V2 CHANGES : "c=b,..." for every class, cert_lb (no value: 0) with the changes applied in order
bounds() { python3 -I - "$I/table_v2.tsv" "$1" <<'PY'
import csv, sys
t = list(csv.DictReader(open(sys.argv[1]), delimiter='\t'))
b = [int(r['cert_lb']) if r['cert_lb'].strip().isdigit() else 0 for r in t]
assert len(b) == 710 and all(int(r['c']) == i for i, r in enumerate(t))
for e in sys.argv[2].split(','):
    c, v = e.split('='); b[int(c)] = int(v)
print(','.join('%d=%d' % (c, v) for c, v in enumerate(b)))
PY
}
mk() {  # mk STEP CLASS L FILE CHANGES : the IP of the class at L with the ladder's bounds
  bounds "$5" > "raise_$1.txt" || { echo "the bounds of step $1 failed"; exit 1; }
  "$B/mkipS9" "$I/seeded334.tsv" "$2" "$3" "$4" --raise "$(cat "raise_$1.txt")" --maxgroup 2048 >> "$LOG" 2>&1 || { echo "mkipS9 failed for class $2 at L = $3 (see $LOG)"; exit 1; }
  echo "raise $2 $4" >> route.txt
}
bounds "$SET" | tr ',' '\n' > table.txt
echo "# the changed table: --set $SET" >> route.txt
echo "# steps 1 and 2: the two lines at L = 22, with the changed table alone" >> route.txt
mk 1 689 22 c689_L22.txt "$SET"
mk 2 690 22 c690_L22.txt "$SET,689=23"
echo "# step 3: class 412 at L = 21, a raise of step A of the route" >> route.txt
mk 3 412 21 a_c412_L21.txt "$SET,689=23,690=23"
echo "# step 4: the point of rank one at L = 24" >> route.txt
mk 4 706 24 c706_L24.txt "$SET,689=23,690=23,412=22"
shasum -a 256 route.txt table.txt raise_[1-4].txt c689_L22.txt c690_L22.txt a_c412_L21.txt c706_L24.txt > sha256.txt
echo "route.txt: $(grep -c '^raise' route.txt) raises; $(ls | grep -c '_L[0-9]*.txt$') IP files, $(du -sk . | cut -f1) kB in $D"
