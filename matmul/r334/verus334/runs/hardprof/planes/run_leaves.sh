#!/bin/bash
# run_leaves.sh DIR C TL [VARIANTS] : every leaf of DIR/inst_c<C>.a through ../symtest2 in the all-completions mode,
# once per variant, 4 threads at nice 10, at most TL seconds a leaf; DIR/res_<variant>.txt.  Variants:
#   old     the rules of the raise (root rule, pair symmetry, gauge rule)
#   new     and the group rule below the root (--grpsym)
#   root    and the group rule at the root too (--grproot)
#   s_old, s_new, s_root   the same three in the test mode of choose (CSOLVE_GSTRESS=1: below the root, when no
#           group is partly assigned, branch on a member of a group, so that the rule applies far more often)
#   nosym   no GL4 rule at all (the reference)
cd "$(dirname "$0")" || exit 2
D=$1; C=$2; TL=$3; V=${4:-old new root s_old s_new s_root nosym}
for v in $V; do e=""; o=""
  case $v in new) o=--grpsym;; root) o=--grproot;; s_old) e=CSOLVE_GSTRESS=1;; s_new) e=CSOLVE_GSTRESS=1; o=--grpsym;;
    s_root) e=CSOLVE_GSTRESS=1; o=--grproot;; nosym) o=--nosym;; esac
  t0=$(date +%s)
  env $e nice -n 10 ../symtest2 $D/qS_c$C.t $D/inst_c$C.a --leaves --all --threads 4 --timelimit "$TL" $o > $D/res_$v.txt 2> $D/res_$v.err
  echo "c$C $v rc $? $(( $(date +%s) - t0 )) s: $(tail -1 $D/res_$v.txt | cut -c1-200)" >> $D/runs.txt
done
echo "done $V" >> $D/runs.txt
