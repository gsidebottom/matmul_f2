#!/bin/bash
# Stage R3 of PLAN_reduction.md: the ladder (src/ladder.rs, examples/ladder_v.rs).
# 1. The dry run of the witnesses, with the bounds of Tomar's table as the premise: the verified
#    Ladder::rows_bounded on each of the 88 IPs of the route, and the verified Ladder::list_bound on each of the
#    3,781,613 rows of the kept table.  It checks a class and a symmetry for every row.
# 2. The ladder from the bounds of Rudich and Rousseau on the 66 small classes and the 22 classes that get their
#    bound by monotonicity from them (steps_small.txt, by make_steps.py): Ladder::raise and Ladder::mono.
#   bash run.sh [TH]     TH threads (default 12); WIT=<the folder of the witness files that
#                        ../../../classes/run_rowcls.sh writes>
# Records: rows.log and ladder_small.log, without the times; times.txt has the times.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
L=${L:-$P/verus_ckern/target/release/examples/ladder_v}
TH=${1:-12}
WIT=${WIT:?set WIT to the folder of the witness files}
T=$P/classes/class_table.tsv
notime() { sed -E 's/ \([0-9.]+ s\)$//; s/; [0-9.]+ s( on [0-9]+ threads)?$//'; }
python3 "$R/make_steps.py" "$T" "$P/inputs/small_classes/ip" "$WIT/mono.wit" > "$R/steps_small.txt" || exit 1
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH" > "$R/times.txt"
/usr/bin/time -p "$L" rows "$T" "$P" "$WIT" --threads "$TH" > "$R/rows.raw" 2> "$R/rows.time"
notime < "$R/rows.raw" > "$R/rows.log"
grep -E '^(IPs|kept table)' "$R/rows.raw" >> "$R/times.txt"
cat "$R/rows.time" >> "$R/times.txt"
/usr/bin/time -p "$L" raise "$T" "$P" "$WIT" "$(cat "$R/steps_small.txt")" --threads "$TH" > "$R/ladder_small.raw" 2> "$R/ladder.time"
notime < "$R/ladder_small.raw" > "$R/ladder_small.log"
tail -1 "$R/ladder_small.raw" >> "$R/times.txt"
cat "$R/ladder.time" >> "$R/times.txt"
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')" >> "$R/times.txt"
rm -f "$R/rows.raw" "$R/rows.time" "$R/ladder_small.raw" "$R/ladder.time"
tail -2 "$R/rows.log"
tail -1 "$R/ladder_small.log"
