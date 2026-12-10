#!/bin/bash
# case II of the rank-22 search WITHOUT the 441 line-cap rows: a sample by part of the depth-5 frontier (5,406 jobs)
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
cd $S/admis
run() { # name range sample limit
  rm -f nocapS_$1.jobs
  ADMIS_THREADS=8 /usr/bin/time -l ./admis_b search $S/tables/kept_C3eDc4d.txt --order 321 --kmin 14 --typecut --split 5 --root-test \
    --job-range $2 --sample $3 --seed 21 --shuffle --time-limit $4 --job-stats nocapS_$1.jobs > nocapS_$1.log 2>&1
  echo "$1: exit $? ; $(grep -c ' 1$' nocapS_$1.jobs) jobs finished of $(wc -l < nocapS_$1.jobs) started ; $(grep ' user' nocapS_$1.log | awk '{print $3}') CPU-s"
}
run head 0,99 8 2700
run mid 100,499 16 1500
run rest 500,5405 80 1500
echo DONE
