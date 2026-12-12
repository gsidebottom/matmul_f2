#!/bin/bash
# The rank-22 search WITHOUT the 441 line-cap rows (case II, k >= 14, type condition), with his root test and the
# completion search on every final set, and a count of the final sets that respect the 441 rows (must be 75,177,701).
# Resumable: finished jobs are read back from nocap_full.jobs.
# Binary: admis_bin here = a build of admis_source_of_this_run.rs (with ckern_lib_of_this_run.rs):
#   rustc --edition 2021 -O -C target-cpu=native admis.rs -o admis   (source = commit 865f0aa6 plus --dual2)
# Rows: zstd -d of rank333-f2/data/tables/kept_C3eDc4d.txt.zst (a copy is in the session scratchpad).
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
R=/Users/greg/projects/logic/matmul/r22/tomar_port_2026-12-08/admis/runs/nocap_full
cd $R
KEPT=$S/tables/kept_C3eDc4d.txt
if [ ! -f $KEPT ]; then KEPT=$R/kept_C3eDc4d.txt; [ -f $KEPT ] || zstd -d -q /Users/greg/projects/rank333-f2/data/tables/kept_C3eDc4d.txt.zst -o $KEPT; fi
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads ${ADMIS_THREADS:-14}" >> $R/launches.txt
ADMIS_THREADS=${ADMIS_THREADS:-14} caffeinate -i /usr/bin/time -l $R/admis_bin search $KEPT --order 321 --kmin 14 --typecut \
  --split 5 --complete --dual2 --count-rows $R/../lines441.txt --time-limit 259200 --job-stats $R/nocap_full.jobs > $R/nocap_full.$(date +%m%d_%H%M).log 2>&1
echo "exit $? $(date '+%Y-%m-%d %H:%M:%S')" >> $R/launches.txt
