#!/bin/bash
# mkip.sh C L : the IP of plane class C at length L as run_plane4.sh makes it (mkipS9 with the raise list of the
# main session, then iptr.py, which adds the transposition when the class is its own transpose), in c<C>_L<L>/ of
# this folder, from the copies in tools/.  Prints the labels and the largest label cap.
set -u
C=$1; L=$2; T=$(cd "$(dirname "$0")" && pwd)/tools; D=$(cd "$(dirname "$0")" && pwd)/c${C}_L$L
mkdir -p "$D" && cd "$D" || exit 2
RAISE=$(python3 -I - "$T/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
"$T/mkipS9" "$T/seeded334.tsv" "$C" "$L" ip.txt --raise "$RAISE" --maxgroup 2048 > mkip.log 2>&1; rc=$?
[ $rc -ne 0 ] && { echo "c$C L=$L mkipS9 rc=$rc: $(tail -1 mkip.log | cut -c1-200)"; exit 1; }
python3 -I "$T/iptr.py" ip.txt "$T/seeded334.tsv" "$C" ip_tr.txt > iptr.log 2>&1; rc=$?
if [ $rc -eq 0 ]; then mv ip.txt ip_g0.txt && mv ip_tr.txt ip.txt; elif [ $rc -ne 3 ]; then echo "c$C iptr failed"; exit 1; fi
python3 -I "$T/leafq.py" "$T/seeded334.tsv" "$C" /dev/null . > /dev/null
nlab=$(awk 'NR==1{print $4+0; exit}' ip.txt); mcap=$(awk '$1=="C" && $4==1 {if($3>m) m=$3} END{print m+0}' ip.txt)
lb=$(sed -n 's/.*(dim [0-9]*, lb \([0-9]*\)).*/\1/p' mkip.log | head -1)
echo "c$C L=$L labels $nlab cap $mcap lb $lb; $(tail -1 iptr.log | cut -c1-120)"
