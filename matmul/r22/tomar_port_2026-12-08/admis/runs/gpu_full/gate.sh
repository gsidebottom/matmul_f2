#!/bin/bash
# gate.sh [JOBLOG]: the gate of the run with the GPU.
#   1. ../nocap_gate.sh on its job log: each of the 5,406 jobs once, 75,177,701 final sets that respect the 441 rows,
#      no satisfiable completion, none over the node limit, every final set refuted;
#   2. every line equal to the line of the same job in ../nocap_full/nocap_full.jobs (the run without the GPU) in all
#      fields but the seconds, and no job missing or twice.
R=$(cd "$(dirname "$0")" && pwd)
J=${1:-$R/gpu_full.jobs}
REF=$R/../nocap_full/nocap_full.jobs
"$R/../nocap_gate.sh" "$J"; g1=$?
awk 'NR == FNR { ref[$1] = $2" "$3" "$4" "$5" "$6" "$8" "$9" "$10" "$11" "$12" "$13" "$14; nref++; next }
  { got[$1]++; k = $2" "$3" "$4" "$5" "$6" "$8" "$9" "$10" "$11" "$12" "$13" "$14
    if (!($1 in ref)) extra++
    else if (ref[$1] != k) { diff++; if (diff <= 5) print "DIFFERS job " $1 ": " k " | without the GPU " ref[$1] }
    else same++ }
  END { for (j in ref) if (!(j in got)) missing++
        for (j in got) if (got[j] > 1) twice++
        printf "lines equal to the run without the GPU: %d of %d; %d differ, %d missing, %d not in that run, %d twice\n", same, nref, diff + 0, missing + 0, extra + 0, twice + 0
        exit !(same == nref && diff + missing + extra + twice == 0) }' "$REF" "$J"; g2=$?
if [ $g1 -eq 0 ] && [ $g2 -eq 0 ]; then echo "GATE (both parts) ok"; else echo "GATE (both parts) FAIL"; exit 1; fi
