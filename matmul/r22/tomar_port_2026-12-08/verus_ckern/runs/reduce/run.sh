#!/bin/bash
# Stage R4 of PLAN_reduction.md: the reduction at run time (src/reduce.rs, src/reduce_run.rs, examples/ladder_v.rs
# reduce), with the bounds of Tomar's table as the premise on the bounds.  Verified code checks the 56,448
# symmetries of the group, proves the capacities of the five closure classes from the subspaces inside them, and
# checks the bound 21 of the 511 points and the capacity of each of the 3,781,613 rows of the kept table.
# CHECKED means: with the premise on the bounds, the completeness of the search for the admissible sets on this
# table and group, and no listed set with a completion, <3,3,3> has no decomposition with 22 terms or fewer.
#   bash run.sh     WIT=<the folder of the witness files that ../../../classes/run_rowcls.sh writes>
# Record: reduce_dry.log, without the times; times.txt has the times.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
L=${L:-$P/verus_ckern/target/release/examples/ladder_v}
WIT=${WIT:?set WIT to the folder of the witness files}
T=$P/classes/class_table.tsv
echo "start $(date '+%Y-%m-%d %H:%M:%S')" > "$R/times.txt"
/usr/bin/time -p "$L" reduce "$T" "$P" "$WIT" > "$R/reduce_dry.raw" 2> "$R/reduce.time"
sed -E 's/ \([0-9.]+ s\)$//; s/ \([0-9.]+ s to read, [0-9.]+ s to check\)//' "$R/reduce_dry.raw" > "$R/reduce_dry.log"
grep -E '^(group|reduction)' "$R/reduce_dry.raw" | sed -E 's/: CHECKED.*//' >> "$R/times.txt"
cat "$R/reduce.time" >> "$R/times.txt"
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')" >> "$R/times.txt"
rm -f "$R/reduce_dry.raw" "$R/reduce.time"
cat "$R/reduce_dry.log"
