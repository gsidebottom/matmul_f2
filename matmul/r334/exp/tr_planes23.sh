#!/bin/bash
# exp/tr_planes23.sh WORKDIR [CLASS...] : a test of the transposition in the group of a profile search (iptr.py).
# For each plane class that is equal to its transpose (default: the ten of the 17 planes with most rows in the point
# searches): the IP at L = 23 (Tomar's mkipS9; the length of his own raise of the class, a complete search of
# seconds), the same IP with the transposition added to its group, both searched completely, and exp/trcheck.py on the
# two sets of leaves: the leaves under the larger group, with their transposes, are exactly the leaves under the
# smaller one, orbit by orbit.
# B334: Tomar's search archive unpacked in src/ with its programs built in bin/ (default ~/projects/rank444-f2-search).
HERE=$(cd "$(dirname "$0")/.." && pwd); W=${1:?work folder}; shift
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
[ $# -gt 0 ] || set -- 659 668 657 677 682 680 678 683 679 619
mkdir -p "$W" && cd "$W" || exit 2
fail=0
for C in "$@"; do
  # (the IP of a plane does not depend on the list of raised lines and planes: no --raise)
  "$B/mkipS9" "$I/seeded334.tsv" "$C" 23 ip_${C}_g.txt --maxgroup 2048 > mk_$C.log 2>&1 || { echo "class $C: mkipS9 failed"; fail=1; continue; }
  python3 -I "$HERE/iptr.py" ip_${C}_g.txt "$I/seeded334.tsv" "$C" ip_${C}_h.txt > iptr_$C.log 2>&1 || { echo "class $C: $(tail -1 iptr_$C.log)"; fail=1; continue; }
  for v in g h; do rm -f lv_${C}_$v.txt   # (the search appends to its leaf file)
    INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2 timeout 900 "$HERE/lp/lineenum9vrf" ip_${C}_$v.txt --lp 1 22 --sepmode 1 --inherit 1 --lpadd 10 --sibk 4 \
      --threads ${TH:-2} --seed 1 --frontier 3 --out lv_${C}_$v.txt > run_${C}_$v.log 2>&1
    grep -q '^DONE' run_${C}_$v.log || { echo "class $C: the $v run did not finish"; fail=1; }
  done
  n() { grep -E '^depth hist' "$1" | sed 's/depth hist: //' | tr ' ' '\n' | awk '{s+=$1} END{print s+0}'; }
  r=$(python3 -I "$HERE/exp/trcheck.py" ip_${C}_g.txt ip_${C}_h.txt lv_${C}_g.txt lv_${C}_h.txt) || fail=1
  echo "class $C L=23: nodes $(n run_${C}_g.log) under G, $(n run_${C}_h.log) under H; $r"
done
[ $fail = 0 ] && echo "all ok" || echo "FAILED"
exit $fail
