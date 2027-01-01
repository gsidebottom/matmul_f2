#!/bin/bash
# the soundness test of run_ub.sh in the test mode of choose (CSOLVE_GSTRESS: below the root, with no group partly
# assigned, branch on a member of a group), without and with the group rule; results res_<class>_<old|new>_s.txt
cd "$(dirname "$0")/ub" || exit 2
TL=${TL:-900}
rm -f res_*_s.txt
for c in $(cat classes.txt); do for m in old new; do echo "$c $m"; done; done | \
  CSOLVE_GSTRESS=1 xargs -P 4 -L 1 bash -c 'opt=""; [ "$1" = new ] && opt="--grpsym"; f=$(ls ub_c$0_r*.txt); nice -n 10 ../symtest2 qS_c$0.t $f --ub --timelimit '"$TL"' $opt > res_$0_$1_s.txt 2> res_$0_$1_s.err; echo "rc $?" >> res_$0_$1_s.txt'
echo done > ub_stress_done.txt
