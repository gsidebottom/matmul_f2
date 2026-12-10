#!/bin/bash
# chain2.sh: after chain1: the point (light sample, then ten heavy jobs with a node budget), and tsolve4 on dumped leaves
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
E=$S/e1g; R=$E/run; cd $E
log() { echo "$(date +%H:%M:%S) $*" >> $R/chain2.log; }
n=0; until [ -f $R/chain1.done ] || [ $n -ge 1440 ]; do sleep 5; n=$((n+1)); done
log start
TMO=1500 ./run_cap.sh pt 10 $R/spt $R/spt_jobs.txt; log spt
TMO=1200 ./run_cap.sh pt 10 $R/spt_hi $R/spt_hi_jobs.txt --budget 50000; log spt_hi
cd $R/leaves460 && ( /usr/bin/time -l $S/bin/tsolve4 --target q460.t q460_20k.a > ts_20k_p.out 2> ts_20k_p.time ); log tsolve4
touch $R/chain2.done; log done
