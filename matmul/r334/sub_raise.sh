#!/bin/bash
# sub_raise.sh C L [THREADS] : one raise of a class of <3,3,4> whose IP may have label caps up to 8 (the classes of
# dimension 4 and more): QuotLB(S_C, L + 1) by a search of length L.  Tomar's mkipS9 (bounds: his table, his raised
# lines and planes one higher, and the classes of RAISEX="c=b,c=b,.." at the bounds given there: raises of this
# script), his lineenum9m8 with a leaf file, and leafcheck on the file (CPU alone; --gauge: L is the proved bound of
# the class, so no decomposition has fewer terms).  In SUB_DIR (default runs/sub619/s<C>_L<L>).  The result line goes
# to result.txt: RAISED to L+1 / NOT RAISED (a leaf has a completion: the rank is L) / OPEN (a leaf over the time
# limit) / MONOTONE (a superspace has a bound above L, so the class has it too) / a failure.
# Environment: SECS (limit of the search, default 600), LEAFSECS (limit of a leaf, default 600), CTH (threads of
# leafcheck, default 3), RAISEX, B334.
set -u
C=${1:?class}; L=${2:?length}; TH=${3:-4}; CTH=${CTH:-3}; SECS=${SECS:-600}; LEAFSECS=${LEAFSECS:-600}
HERE=$(cd "$(dirname "$0")" && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
D=${SUB_DIR:-$HERE/runs/sub619/s${C}_L$L}; mkdir -p "$D"; cd "$D" || exit 2
rm -f result.txt
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
[ -n "${RAISEX:-}" ] && RAISE="$RAISE,$RAISEX"
echo "$RAISE" > raise_list.txt
t0=$(date +%s)
$B/mkipS9 "$I/seeded334.tsv" "$C" "$L" ip.txt --raise "$RAISE" --maxgroup 2048 > mkip.log 2>&1; rc=$?
if [ $rc -eq 3 ]; then echo "c$C L=$L MONOTONE: a superspace already has a bound above L" | tee result.txt; exit 0; fi
[ $rc -ne 0 ] && { echo "c$C L=$L mkipS9 rc=$rc: $(tail -1 mkip.log | cut -c1-200)" | tee result.txt; exit 1; }
lb=$(sed -n 's/.*(dim [0-9]*, lb \([0-9]*\)).*/\1/p' mkip.log | head -1)
[ "$lb" = "$L" ] || { echo "c$C L=$L the bound of the class is $lb, not L: no raise from the bound" | tee result.txt; exit 1; }
rm -f leaves.txt state.txt search.log
timeout "$SECS" $B/lineenum9m8 ip.txt --lp 1 $((L-1)) --sepmode 1 --inherit 0 --lpadd 50 --sibk 4 --threads "$TH" \
  --frontier 3 --seed 1 --state state.txt --out leaves.txt >> search.log 2>&1
rc=$?
grep -q '^DONE frontier run' search.log || { echo "c$C L=$L search not finished (rc $rc, limit ${SECS} s): $(grep '^t=' search.log | tail -1 | cut -c1-160)" | tee result.txt; exit 1; }
fin=$(grep 'FINAL' search.log | tail -1 | cut -c1-140)
nl=$(grep -c . leaves.txt)
python3 -I "$HERE/leafq.py" "$I/seeded334.tsv" "$C" /dev/null . > /dev/null
rm -f completions.txt
"$HERE/leafcheck" qS_c$C.t --raw "$I/seeded334.tsv" "$C" --in leaves.txt --threads "$CTH" --gauge --sat completions.txt \
  --timelimit "$LEAFSECS" > leafcheck.out 2> leafcheck.log; lrc=$?
[ $lrc -eq 0 ] && grep -q '^FINAL' leafcheck.out || { echo "c$C L=$L leafcheck failed (rc $lrc)" | tee result.txt; exit 1; }
nc=$(sed -n 's/^leaves \([0-9]*\):.*/\1/p' leafcheck.out | head -1)
[ "$nc" = "$nl" ] || { echo "c$C L=$L leafcheck read $nc leaves, the file has $nl" | tee result.txt; exit 1; }
s=$(grep -c '^SAT' completions.txt 2> /dev/null); a=$(grep -c '^ABORT' completions.txt 2> /dev/null); s=${s:-0}; a=${a:-0}
if [ "$s" -gt 0 ]; then verdict="NOT RAISED: $s leaves have a completion"; elif [ "$a" -gt 0 ]; then verdict="OPEN: $a leaves over the limit of ${LEAFSECS} s"; else verdict="RAISED to $((L+1))"; fi
echo "c$C L=$L $verdict; search: $fin; $(head -1 leafcheck.out | cut -c1-200); $(( $(date +%s) - t0 )) s" | tee result.txt
