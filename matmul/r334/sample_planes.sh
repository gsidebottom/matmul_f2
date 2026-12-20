#!/bin/bash
# sample_planes.sh SECS THREADS : a short sample of each of the 40 plane raises that the <3,3,4> point searches at
# L = 26 need (the planes with bound 23 or 24 in the point IPs), with Tomar's programs: his IP (mkipS9, with his raised
# lines and planes one higher) at L = the bound of the plane, his search (lineenum9vr, or lineenum9m4 when a label cap
# exceeds 3) for SECS seconds on THREADS threads in jobs at depth 3, then leafroot on the leaves it wrote.
# One line per plane in runs/sample/summary.tsv: class, L, jobs, jobs done, nodes, leaves, refuted at the root, passed on.
SECS=${1:-60}; TH=${2:-12}
HERE=$(cd "$(dirname "$0")" && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}   # his search archive unpacked in src/, its programs built in bin/
B=$B334/bin; I=$B334/src/search/inputs
OUT=$HERE/runs/sample; mkdir -p "$OUT"
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
PLANES=$(python3 -I - "$I/table_v2.tsv" <<'PY'
import csv, sys
rows = list(csv.DictReader(open(sys.argv[1]), delimiter='\t'))
print(' '.join('%s:%s' % (r['c'], r['lb_used']) for r in rows
               if r['dim'] == '3' and (r['rows707'] != '-' or r['rows708'] != '-') and int(r['lb_used']) >= 23))
PY
)
[ -s "$OUT/summary.tsv" ] || printf 'class\tL\tjobs\tdone\tnodes\tleaves\troot\tpassed\n' > "$OUT/summary.tsv"
for cl in $PLANES; do
  c=${cl%:*}; L=${cl#*:}
  grep -q "^$c	" "$OUT/summary.tsv" && continue
  D=$OUT/c$c; mkdir -p "$D"
  $B/mkipS9 "$I/seeded334.tsv" "$c" "$L" "$D/ip.txt" --raise "$RAISE" --maxgroup 2048 > "$D/mkip.log" 2>&1
  [ -s "$D/ip.txt" ] || { printf '%s\t%s\tMONOTONE or no IP\n' "$c" "$L" >> "$OUT/summary.tsv"; continue; }
  e=$(awk '$1=="C" && $4==1 {if($3>m) m=$3} END{m+=0; if(m<=3) print "vr"; else if(m<=4) print "m4"; else print "m8"}' "$D/ip.txt")
  rm -f "$D/leaves.txt"
  timeout "$SECS" $B/lineenum9$e "$D/ip.txt" --lp 1 $((L-1)) --sepmode 1 --inherit 0 --lpadd 50 --sibk 4 --threads "$TH" \
    --frontier 3 --seed 1 --out "$D/leaves.txt" > "$D/search.log" 2>&1
  jobs=$(sed -n 's/^frontier depth 3: \([0-9]*\) nodes.*/\1/p' "$D/search.log" | tail -1)
  last=$(grep -E '^(t=|FINAL)' "$D/search.log" | tail -1)
  done_=$(echo "$last" | sed -n 's/.*done \([0-9]*\)\/.*/\1/p'); nodes=$(echo "$last" | sed -n 's/.* nodes \([0-9.e+]*\) .*/\1/p')
  nl=$(wc -l < "$D/leaves.txt" 2>/dev/null | tr -d ' '); root=0; passed=0
  if [ "${nl:-0}" -gt 0 ]; then
    python3 -I "$HERE/leafq.py" "$I/seeded334.tsv" "$c" "$D/leaves.txt" "$D" > /dev/null
    r=$("$HERE/leafroot" "$D/qS_c$c.t" "$D/inst_c$c.a" "$TH" "$D/surv.a" 2>/dev/null)
    root=$(echo "$r" | sed -n 's/.*refuted at the root \([0-9]*\),.*/\1/p'); passed=$(echo "$r" | sed -n 's/.*passed on \([0-9]*\);.*/\1/p')
    hyp=$(echo "$r" | sed -n 's/.*hyperplane fail \([0-9]*\),.*/\1/p'); root=$((root + hyp))
    rm -f "$D/leaves.txt" "$D/inst_c$c.a"
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$c" "$L" "${jobs:-?}" "${done_:-?}" "${nodes:-?}" "${nl:-0}" "$root" "$passed" >> "$OUT/summary.tsv"
  echo "c$c L$L ($e): jobs ${jobs:-?}, done ${done_:-?}, nodes ${nodes:-?}, leaves ${nl:-0}, root $root, passed $passed"
done
echo "SAMPLE DONE"
