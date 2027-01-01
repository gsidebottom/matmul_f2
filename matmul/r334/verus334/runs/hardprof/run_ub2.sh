#!/bin/bash
# the second soundness test on the 15 known completions (ub/): every variant in the all-completions mode; results
# res_<class>_<variant>.txt.  Variants: s_old, s_new, s_root: the test mode of choose (CSOLVE_GSTRESS) without the
# rule, with it below the root, with it at the root too; root: the normal mode with it at the root too; nosym: no GL4
# rule at all (the reference), only for the leaves whose old search has under 1,000 nodes.  4 at a time, nice 10.
cd "$(dirname "$0")/ub" || exit 2
TL=${TL:-600}
{ for c in $(cat classes.txt); do [ $c = 20 ] && continue
    echo "$c s_old"; echo "$c s_new"; echo "$c s_root"; echo "$c root"; done
  for c in 595 637 653 663 666 670; do echo "$c nosym"; done; } | \
  xargs -P 4 -L 1 bash -c 'v=$1; e=""; o=""
    case $v in s_old) e=CSOLVE_GSTRESS=1;; s_new) e=CSOLVE_GSTRESS=1; o=--grpsym;; s_root) e=CSOLVE_GSTRESS=1; o=--grproot;;
      root) o=--grproot;; nosym) o=--nosym;; esac
    f=$(ls ub_c$0_r*.txt); env $e nice -n 10 ../symtest2 qS_c$0.t $f --ub --timelimit '"$TL"' $o > res_$0_$v.txt 2> res_$0_$v.err; echo "rc $?" >> res_$0_$v.txt'
echo done > ub2_done.txt
