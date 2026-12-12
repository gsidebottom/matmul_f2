#!/bin/bash
# split_three_jobs.sh: the search alone against the search with the root test and the completion search on every
# set (as in the full run), jobs 4, 105 and 515 of the run without the line cap, one thread each, interleaved, two
# rounds.  The machine runs a 14-thread job meanwhile: compare within a round, not with other measurements.
P=/Users/greg/projects/matmul_f2/matmul/r22/tomar_port_2026-12-08
B=$P/gpu/runs/probe/admis_probe2_bin
K=$P/inputs/tables/kept_C3eDc4d.txt
O=$P/gpu/runs/split
for round in 1 2; do
  for j in 4 105 515; do
    for mode in bare complete; do
      if [ $mode = bare ]; then extra=""; else extra="--complete --count-rows $P/admis/runs/lines441.txt"; fi
      ADMIS_THREADS=1 /usr/bin/time -l $B search $K --order 321 --kmin 14 --typecut --split 5 --dual2 --job-range $j,$j \
          $extra --job-stats $O/split_${mode}.jobs > $O/run_r${round}_j${j}_${mode}.log 2>&1
      echo "$(date '+%H:%M:%S') round $round job $j $mode: $(tail -1 $O/split_${mode}.jobs | awk '{print "seconds", $7, "nodes", $2, "sets", $3, "final", $5}')"
    done
  done
done
