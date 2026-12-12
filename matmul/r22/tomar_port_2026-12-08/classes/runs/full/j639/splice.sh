#!/bin/bash
# splice.sh [apply]: check the run of job 639 in parts (run.sh) and, with "apply", write the line of job 639 into
# ../c487.jobs and stop the first run of job 639, so that run_classes.sh goes on with the class gate.
#
# The checks: the run in parts ended (no INCOMPLETE), every starting point is a node of the search, every part has
# one finished line, ../c487.jobs has 54,906 finished lines and none for job 639, and the solutions of the parts
# plus those of the other 54,906 jobs are his number of leaves of class 487.  The line of job 639: nodes = the
# nodes of the parts + the 785 nodes of depths 5 to 8 (dump.txt); solutions, refuted, satisfiable, over the limit,
# completion nodes and seconds = sums over the parts; check value = the wrapping sum of the parts' check values
# (a job's check value is the wrapping sum of its leaves' values).  A last field "parts:j639/c487_j639.jobs" says
# where the line comes from; the readers of the job log (ipenum, run_classes.sh) read the first 11 fields only.
# The solutions of the parts over the node limit go to ../c487.hard, where run_classes.sh gives them to the kernel.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../../.." && pwd)
F=$P/classes/runs/full
MAIN_PID=${MAIN_PID:-34376}
ABOVE=785
fail() { echo "NOT SPLICED: $*"; exit 1; }
log=$(ls -t "$R"/c487_j639.*.log 2>/dev/null | head -1)
[ -n "$log" ] || fail "no log of the run in parts"
grep -q '^search:' "$log" || fail "the run in parts has not ended ($log)"
grep -q INCOMPLETE "$log" && fail "the run in parts stopped before the end"
grep -q 'are not nodes' "$log" && fail "some starting points are not nodes of the search"
nparts=$(grep -c . "$R/j639_d9.txt")
ndone=$(awk '$7 == 1 {print $1}' "$R/c487_j639.jobs" | sort -u | grep -c .)
nlines=$(grep -c . "$R/c487_j639.jobs")
[ "$ndone" -eq "$nparts" ] && [ "$nlines" -eq "$nparts" ] || fail "parts: $nparts starting points, $ndone finished, $nlines lines"
his=$(awk '$1 == 487 {print $4}' "$P/classes/runs/his_totals_per_class.txt")
read -r nmain others < <(awk '$7 == 1 && $1 != 639 {n++; s += $4} END {print n, s}' "$F/c487.jobs")
grep -q '^639 ' "$F/c487.jobs" && fail "../c487.jobs has a line for job 639 already"
[ "$nmain" -eq 54906 ] || fail "../c487.jobs has $nmain finished lines, not 54906"
read -r nodes sol secs ref sat ov cn < <(awk -v a=$ABOVE '{n += $3; s += $4; t += $6; r += $8; sa += $9; o += $10; c += $11}
    END {printf "%d %d %.3f %d %d %d %d\n", n + a, s, t, r, sa, o, c}' "$R/c487_j639.jobs")
hash=$(python3 -I -c 'import sys; print("%016x" % (sum(int(l.split()[4], 16) for l in open(sys.argv[1])) % (1 << 64)))' "$R/c487_j639.jobs")
nhard=0; [ -s "$R/c487_j639.hard" ] && nhard=$(grep -c . "$R/c487_j639.hard")
echo "parts $nparts, solutions $sol, other jobs $nmain with $others, sum $((sol + others)), his $his"
echo "refuted $ref, satisfiable $sat, over the limit $ov (lines in c487_j639.hard: $nhard), completion nodes $cn, seconds $secs"
[ $((sol + others)) -eq "$his" ] || fail "the solutions do not add up to his number"
[ "$sat" -eq 0 ] && [ $((ref + ov)) -eq "$sol" ] && [ "$ov" -eq "$nhard" ] || fail "refuted + over != solutions, or a satisfiable leaf, or a missing hard line"
line="639 639 $nodes $sol $hash $secs 1 $ref $sat $ov $cn parts:j639/c487_j639.jobs"
echo "line: $line"
[ "${1:-}" = apply ] || { echo "checks ok; run \"$0 apply\" to write the line and stop PID $MAIN_PID"; exit 0; }
ps -p "$MAIN_PID" -o command= | grep -q 'ipenum_bin search .*c487/ipns' || fail "PID $MAIN_PID is not the class run of 487"
[ "$nhard" -gt 0 ] && cat "$R/c487_j639.hard" >> "$F/c487.hard"
echo "$line" >> "$F/c487.jobs"
kill -TERM "$MAIN_PID"
echo "spliced $(date '+%Y-%m-%d %H:%M:%S'): line written, PID $MAIN_PID stopped" | tee -a "$R/launches.txt"
