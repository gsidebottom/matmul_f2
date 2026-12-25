#!/bin/bash
# A gate of stage S3: the verified profile search (the driver oracle/src/bin/ipsearch.rs) on the whole IP of two
# small classes, against Tomar's lineenum9m8: the same leaves, with each of the two oracles (scan: every row at
# every node, no LP; lp: lookahead and LP), and no cut that failed its check.
#   class 132 at L = 18: 1 leaf      class 221 at L = 21: 6 leaves
# usage: bash runs/s3/small.sh [WORK]
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
OUT=$HERE/runs/s3/small.txt
K=$HERE/oracle/target/release/ipsearch
say() { echo "$*" | tee -a "$OUT"; }
: > "$OUT"
say "S3, two small classes, $(date '+%Y-%m-%d %H:%M')"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
# the program of this run, frozen
cp "$K" "$W/ipsearch" || exit 2; K=$W/ipsearch
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
echo 0 > root.txt; echo 0 > j0.txt
fails=0
for cl in "132 18 1" "221 21 6"; do set -- $cl
  "$B/mkipS9" "$I/seeded334.tsv" "$1" "$2" "ip$1.txt" --raise "$RAISE" --maxgroup 2048 > "mkip$1.log" 2>&1 || { say "FAIL mkipS9 class $1"; fails=$((fails+1)); continue; }
  "$B/lineenum9m8" "ip$1.txt" --lp 1 $(($2-1)) --sepmode 1 --inherit 0 --lpadd 50 --sibk 4 --threads 1 --out "lv$1.txt" > "le$1.log" 2>&1
  for o in scan lp; do
    r=$("$K" "ip$1.txt" root.txt j0.txt --out "v_lv$1.txt" --oracle $o --lp 1 $(($2-1)) 2> "v$1.err")
    n=$(grep -c . "v_lv$1.txt")
    if [ "$n" = "$3" ] && cmp -s <(sort "lv$1.txt") <(sort "v_lv$1.txt") && echo "$r" | grep -q "failed their check 0 "; then say "ok   class $1 at L = $2, oracle $o: $n leaves, the leaves of lineenum9m8; $r"
    else say "FAIL class $1 at L = $2, oracle $o: $n leaves (expected $3); $r"; fails=$((fails+1)); fi
  done
done
[ $fails = 0 ] && say "S3 SMALL CLASSES PASSED" || say "S3 SMALL CLASSES: $fails FAILED"
