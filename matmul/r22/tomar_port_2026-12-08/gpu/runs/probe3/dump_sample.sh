#!/bin/bash
# dump_sample.sh: the subproblems of the rank-one phase (live lists of at most 64 group elements) of 15 jobs of the
# run without the line cap, with the nodes, the sets and the check value of the sets below each, by admis_probe3
# (make_probe.py).  Jobs 4, 105, 515, and per part of the frontier (0-99, 100-499, 500-5405) three random jobs of
# 5e6 to 4e7 nodes and one random job of more than 1e8 nodes; a big job runs 300 s, and its dump holds the
# subproblems finished by then.  One thread a job, two jobs at a time.
P=/Users/greg/projects/matmul_f2/matmul/r22/tomar_port_2026-12-08
B=$P/gpu/runs/probe/admis_probe3_bin
K=$P/inputs/tables/kept_C3eDc4d.txt
O=$P/gpu/runs/probe3
run() {
  j=$1; lim=$2
  ADMIS_THREADS=1 /usr/bin/time -l $B search $K --order 321 --kmin 14 --typecut --split 5 --dual2 --job-range $j,$j \
      --handoff-live 64 --dump $O/job$j.dump --time-limit $lim --job-stats $O/probe3.jobs > $O/job$j.log 2>&1
  echo "$(date '+%H:%M:%S') job $j: $(grep -E '^INCOMPLETE|^probe:' $O/job$j.log | tr '\n' ' ' | cut -c1-200)"
}
export -f run
export B K O
printf '%s\n' "4 3000" "105 3000" "515 3000" "25 3000" "84 3000" "86 3000" "35 320" "208 3000" "235 3000" "464 3000" "293 320" "989 3000" "1855 3000" "2014 3000" "1325 320" \
  | xargs -P 2 -L 1 bash -c 'run $0 $1'
echo "done $(date '+%H:%M:%S')"
