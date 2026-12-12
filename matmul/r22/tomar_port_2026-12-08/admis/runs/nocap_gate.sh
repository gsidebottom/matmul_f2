#!/bin/bash
# nocap_gate.sh [JOBLOG]: the gate of the search of case II without the 441 line-cap rows (runs/nocap_full/).
#
# A line of the job log has 14 fields:
#   1 index  2 nodes  3 sets  4 sets that pass the root test  5 final sets  6 their check value  7 seconds  8 done
#   9 final sets that respect the 441 line rows  10 their check value
#   11 completions refuted  12 satisfiable  13 over the node limit  14 completion nodes
# THE GATE: each of the 5,406 jobs has one line with done = 1; field 9 sums to 75,177,701, Tomar's number of
# admissible sets in case II; fields 12 and 13 sum to 0; field 5 and field 11 have the same sum.
J=${1:-$(cd "$(dirname "$0")" && pwd)/nocap_full/nocap_full.jobs}
awk -v want_jobs=5406 -v want=75177701 '
  NF != 14 { bad++; next }
  $8 != 1 { notdone++; next }
  { if (seen[$1]++) dup++; if ($1 < 0 || $1 >= want_jobs) range++
    n++; nodes += $2; sets += $3; rootok += $4; fin += $5; secs += $7; resp += $9; ref += $11; sat += $12; over += $13; cn += $14 }
  END {
    printf "lines with done = 1: %d (twice: %d, index out of range: %d); other lines: %d not done, %d malformed\n", n, dup, range, notdone, bad
    printf "nodes %.0f, sets %.0f, pass the root test %.0f, final sets %.0f, thread-seconds %.0f\n", nodes, sets, rootok, fin, secs
    printf "final sets that respect the 441 line rows: %.0f (his admissible sets: %d)\n", resp, want
    printf "completion search: refuted %.0f, satisfiable %.0f, over the node limit %.0f, nodes %.0f\n", ref, sat, over, cn
    ok = (n == want_jobs && dup == 0 && range == 0 && bad == 0 && resp == want && sat == 0 && over == 0 && fin == ref)
    printf "GATE %s\n", (ok ? "ok" : "FAIL")
    exit !ok
  }' "$J"
