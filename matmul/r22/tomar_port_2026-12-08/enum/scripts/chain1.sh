#!/bin/bash
# chain1.sh: the timing runs, one after another on 10 threads
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
E=$S/e1g; R=$E/run; cd $E
log() { echo "$(date +%H:%M:%S) $*" >> $R/chain1.log; }
log start
TMO=1500 ./run_cap.sh 422 10 $R/s422 $R/s422_jobs.txt; log s422
for c in 485 487 490; do
  TMO=1500 ./run_class_jobs.sh $c 10 $R/s${c}_lo $R/s${c}_lo_jobs.txt; log s${c}_lo
  TMO=1500 ./run_class_jobs.sh $c 10 $R/s${c}_hi $R/s${c}_hi_jobs.txt --budget 20000000; log s${c}_hi
  TMO=1800 ./run_emit.sh $c 10 $R/s${c}_em $R/s${c}_em_jobs.txt; log s${c}_em
done
TMO=1800 ./run_emit.sh 436 10 $R/s436_em $R/s436_em_jobs.txt; log s436_em
touch $R/chain1.done; log done
