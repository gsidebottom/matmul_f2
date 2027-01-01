#!/bin/bash
# run_ubs.sh DIR C TL [VARIANTS] : every decomposition of DIR/flips_c<C>.txt (flipsat) through ../symtest3 --ubs: its
# leaf in the all-completions mode, once per variant, 4 threads at nice 10, at most TL seconds a leaf; the class of the
# known completion must be among the classes found.  DIR/ubs_<variant>.txt.  Variants as in run_leaves.sh.
cd "$(dirname "$0")" || exit 2
D=$1; C=$2; TL=$3; V=${4:-old new root s_old s_new s_root}
for v in $V; do e=""; o=""
  case $v in new) o=--grpsym;; root) o=--grproot;; s_old) e=CSOLVE_GSTRESS=1;; s_new) e=CSOLVE_GSTRESS=1; o=--grpsym;;
    s_root) e=CSOLVE_GSTRESS=1; o=--grproot;; nosym) o=--nosym;; esac
  t0=$(date +%s)
  env $e nice -n 10 ../symtest3 $D/qS_c$C.t $D/flips_c$C.txt --ubs --threads ${TH:-4} --timelimit "$TL" --quiet $o > $D/ubs_$v.txt 2> $D/ubs_$v.err
  echo "c$C $v rc $? $(( $(date +%s) - t0 )) s: $(tail -1 $D/ubs_$v.txt | cut -c1-260)" >> $D/ubs_runs.txt
done
echo "done $V" >> $D/ubs_runs.txt
