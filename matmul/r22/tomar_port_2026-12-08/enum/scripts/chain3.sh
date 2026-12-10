#!/bin/bash
# chain3.sh: after chain2: leaf certificates on cap 422 (small strata) and on two jobs of 1e6-1e7 nodes of caps 436, 422 and class 485
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
E=$S/e1g; R=$E/run; cd $E
log() { echo "$(date +%H:%M:%S) $*" >> $R/chain3.log; }
n=0; until [ -f $R/chain2.done ] || [ $n -ge 1440 ]; do sleep 5; n=$((n+1)); done
log start
TMO=2400 ./run_emit.sh 422 10 $R/s422_em $R/s422_em_jobs.txt; log s422_em
TMO=2400 ./run_emit.sh 436 10 $R/s436_em4 $R/s436_em4_jobs.txt; log s436_em4
TMO=2400 ./run_emit.sh 422 10 $R/s422_em4 $R/s422_em4_jobs.txt; log s422_em4
TMO=2400 ./run_emit.sh 485 10 $R/s485_em4 $R/s485_em4_jobs.txt; log s485_em4
touch $R/chain3.done; log done
