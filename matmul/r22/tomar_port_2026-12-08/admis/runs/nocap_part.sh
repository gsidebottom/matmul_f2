#!/bin/bash
# one part of the sizing sample with the faster search and the completion search inside: name range sample limit threads
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
cd $S/admis
rm -f nocapN_$1.jobs
ADMIS_THREADS=$5 /usr/bin/time -l ./admis_d search $S/tables/kept_C3eDc4d.txt --order 321 --kmin 14 --typecut --split 5 --complete \
  --job-range $2 --sample $3 --seed 21 --shuffle --time-limit $4 --job-stats nocapN_$1.jobs > nocapN_$1.log 2>&1
echo "$1: exit $? ; $(grep -c ' 1$' nocapN_$1.jobs) jobs finished of $(wc -l < nocapN_$1.jobs) started ; $(grep ' user' nocapN_$1.log | awk '{print $3}') CPU-s" > nocapN_$1.done
