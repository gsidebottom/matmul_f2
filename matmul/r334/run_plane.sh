#!/bin/bash
# run_plane.sh C L ENUM THREADS : one class raise of <3,3,4> with Tomar's programs: QuotLB(S_C, L + 1) by a search of
# length L. Steps, in runs/raise/c<C>_L<L>/:
#   1. the IP by his mkipS9 (bounds: the seeded table, with his raised lines and planes one higher; --maxgroup 2048);
#   2. the search by his lineenum9<ENUM> (vr: label caps up to 3, m4: up to 4) with the options of his table searches,
#      on THREADS threads in jobs at depth 3, resumable (--state); leaves in leaves.txt;
#   3. the leaf questions (leafq.py) and his tsolve334 on them in NP parts at once (default 12; time limit 60 s, then
#      600 s for the leaves left); a SAT leaf means the class cannot be raised to L + 1.
# The result line goes to result.txt. Environment: SECS (time limit of the search, default 7200), NP (12).
set -u
C=${1:?class}; L=${2:?length}; E=${3:?vr or m4}; TH=${4:-10}; SECS=${SECS:-7200}; NP=${NP:-12}
HERE=$(cd "$(dirname "$0")" && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}   # his search archive unpacked in src/, its programs built in bin/
B=$B334/bin; I=$B334/src/search/inputs
D=$HERE/runs/raise/c${C}_L$L; mkdir -p "$D"; cd "$D" || exit 2
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
t0=$(date +%s)
if [ ! -s ip.txt ]; then $B/mkipS9 "$I/seeded334.tsv" "$C" "$L" ip.txt --raise "$RAISE" --maxgroup 2048 > mkip.log 2>&1; rc=$?
  if [ $rc -eq 3 ]; then echo "c$C L=$L MONOTONE: a superspace already has a bound above L" | tee result.txt; exit 0; fi
  [ $rc -ne 0 ] && { echo "c$C L=$L mkipS9 rc=$rc" | tee result.txt; exit 1; }; fi
if [ ! -s search.done ]; then
  timeout "$SECS" $B/lineenum9$E ip.txt --lp 1 $((L-1)) --sepmode 1 --inherit 0 --lpadd 50 --sibk 4 --threads "$TH" \
    --frontier 3 --seed 1 --state state.txt --out leaves.txt >> search.log 2>&1
  rc=$?; grep -q '^DONE frontier run' search.log && grep 'FINAL' search.log | tail -1 > search.done
  [ -s search.done ] || { echo "c$C L=$L search not finished (rc $rc, limit ${SECS}s): $(grep '^t=' search.log | tail -1)" | tee result.txt; exit 1; }
fi
nl=$(wc -l < leaves.txt | tr -d ' ')
python3 -I "$HERE/leafq.py" "$I/seeded334.tsv" "$C" leaves.txt comp > leafq.log
u=0; left=comp/inst_c$C.a
for lim in 60 600; do [ -s "$left" ] || break
  rm -f comp/part_${lim}_*; awk -v P="$NP" -v pre="comp/part_${lim}_" '{ f = sprintf("%s%02d", pre, (NR - 1) % P); print > f }' "$left"
  for f in comp/part_${lim}_[0-9][0-9]; do ( $B/tsolve334 --timelimit $lim --target comp/qS_c$C.t "$f" > "$f.res" 2>/dev/null ) & done; wait
  cat comp/part_${lim}_[0-9][0-9].res > comp/res_$lim.txt
  s=$(grep -c '^SAT' comp/res_$lim.txt); u=$((u + $(grep -c '^UNSAT' comp/res_$lim.txt)))
  if [ "$s" -gt 0 ]; then echo "c$C L=$L SAT: $s leaves have a completion, so the class stays at L ($(cat search.done))" | tee result.txt; exit 9; fi
  sed -n 's/^ABORT \([^|]*\)|.*/\1/p' comp/res_$lim.txt > comp/left_$lim.a; left=comp/left_$lim.a
done
a=$(wc -l < "$left" | tr -d ' ')
echo "c$C L=$L RAISED to $((L+1)) if no ABORT: $(cat search.done | cut -c1-120); leaves $nl, UNSAT $u, ABORT $a; $(( $(date +%s) - t0 )) s" | tee result.txt
