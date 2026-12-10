#!/bin/bash
# final sets of the main case from three parts of the depth-5 frontier, for the cost of the completion search
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
cd $S/admis
run() { # name range sample limit
  rm -f strata_$1.jobs
  ADMIS_THREADS=10 ./admis_b search $S/tables/kept_C3eD479c4d.txt --order 321 --kmin 14 --typecut --split 5 --root-test \
    --job-range $2 --sample $3 --seed 3 --shuffle --time-limit $4 --out strata_$1.txt --job-stats strata_$1.jobs > strata_$1.log 2>&1
  echo "$1: exit $? ; $(wc -l < strata_$1.txt) sets ; $(grep -c ' 1$' strata_$1.jobs) jobs finished of $(wc -l < strata_$1.jobs) started"
}
run head 0,99 10 170
run mid 100,499 30 170
run rest 500,4669 400 260
echo DONE
