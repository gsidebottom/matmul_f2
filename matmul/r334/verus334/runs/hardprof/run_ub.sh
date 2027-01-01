#!/bin/bash
# soundness test of the group rule on the 15 known completions of plane classes (ub/, copies of the main session's
# runs/ub): each leaf in the all-completions mode, without and with the rule; 4 processes at a time, nice 10
cd "$(dirname "$0")/ub" || exit 2
TL=${TL:-900}
ls ub_c*_r*.txt | sed -E 's/ub_c([0-9]+)_r([0-9]+).txt/\1/' | sort -n > classes.txt
rm -f res_*.txt
for c in $(cat classes.txt); do for m in old new; do echo "$c $m"; done; done | \
  xargs -P 4 -L 1 bash -c 'opt=""; [ "$1" = new ] && opt="--grpsym"; f=$(ls ub_c$0_r*.txt); nice -n 10 ../symtest qS_c$0.t $f --ub --timelimit '"$TL"' $opt > res_$0_$1.txt 2> res_$0_$1.err; echo "rc $?" >> res_$0_$1.txt'
echo done > ub_done.txt
