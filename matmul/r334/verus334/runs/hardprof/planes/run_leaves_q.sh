#!/bin/bash
# run_leaves_q.sh DIR C TL [VARIANTS] : as run_leaves.sh, through ../symtest3 --quiet (for leaf files of many leaves: only
# the leaves that are not UNSAT are listed, and the totals); DIR/res_<variant>.txt.  TH threads (default 4).
cd "$(dirname "$0")" || exit 2
D=$1; C=$2; TL=$3; V=${4:-old new root s_old s_new s_root nosym}; TH=${TH:-4}
for v in $V; do e=""; o=""
  case $v in new) o=--grpsym;; root) o=--grproot;; s_old) e=CSOLVE_GSTRESS=1;; s_new) e=CSOLVE_GSTRESS=1; o=--grpsym;;
    s_root) e=CSOLVE_GSTRESS=1; o=--grproot;; nosym) o=--nosym;; esac
  t0=$(date +%s)
  env $e nice -n 10 ../symtest3 $D/qS_c$C.t $D/inst_c$C.a --leaves --all --quiet --threads $TH --timelimit "$TL" $o > $D/res_$v.txt 2> $D/res_$v.err
  echo "c$C $v rc $? $(( $(date +%s) - t0 )) s: $(tail -1 $D/res_$v.txt | cut -c1-300)" >> $D/runs.txt
done
echo "done $V" >> $D/runs.txt
