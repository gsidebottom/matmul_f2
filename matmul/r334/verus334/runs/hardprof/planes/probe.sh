#!/bin/bash
# probe.sh LIMIT C:L ... : the search of each class at L on 4 threads at nice 10 for at most LIMIT seconds, with the
# options of run_plane4.sh for a plane IP; the leaves go to c<C>_L<L>/leaves.txt, the log to search.log, and a line
# per class to probe.txt (rc 124: the time limit; then the last progress line estimates the size)
cd "$(dirname "$0")" || exit 2
LIM=$1; shift
export INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2
for e in "$@"; do C=${e%%:*}; L=${e##*:}; D=c${C}_L$L
  mcap=$(awk '$1=="C" && $4==1 {if($3>m) m=$3} END{print m+0}' $D/ip.txt)
  bin=tools/lineenum9vrf; [ "$mcap" -eq 4 ] && bin=tools/lineenum9m4f
  t0=$(date +%s)
  ( cd $D && timeout "$LIM" nice -n 10 ../$bin ip.txt --lp 1 $((L-4)) --sepmode 1 --inherit 1 --lpadd 10 --donate 12 --sibk 4 \
      --threads 4 --frontier 3 --seed 1 --out leaves.txt > search.log 2>&1; echo $? > search.rc )
  echo "c$C L=$L rc $(cat $D/search.rc) $(( $(date +%s) - t0 )) s, leaves written $(wc -l < $D/leaves.txt); $(grep -E '^t=|^DONE' $D/search.log | tail -1 | cut -c1-200)" >> probe.txt
done
echo done >> probe.txt
