#!/bin/bash
# Stage R6: the record of rank_v and the restart from it.  A short run (five steps of the ladder and four small boxes,
# from the bounds of Tomar's table) is stopped by SIGKILL during its last box, and a torn line goes to the end of its
# record.  A new process must start from the record: the five steps and three boxes from it, the fourth box again,
# and then the cover check fails (four boxes do not hold every type), as in a run without a stop.
#   bash restart_test.sh WIT [TH]   WIT: the witness files (../classes/run_rowcls.sh); TH threads (default 14).
#   D: the driver (default target/release/examples/rank_v); WORK: the folder of the output (default a new one).
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
WIT=$1
TH=${2:-14}
D=${D:-$P/verus_ckern/target/release/examples/rank_v}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/rank_v_restart.XXXXXX")}
echo "c150,c159,c185,m298,c460" > "$WORK/steps.txt"
B="17,0,5;16,1,5;14,0,8;15,3,4"
cd "$P/verus_ckern" || exit 1
rm -f "$WORK/record.txt"
"$D" "$P" "$WIT" "$WORK/steps.txt" "$B" --threads "$TH" --start table --record "$WORK/record.txt" > "$WORK/a.out" 2>&1 &
pid=$!
for _ in $(seq 900); do grep -q '^box 2 ' "$WORK/a.out" && break; sleep 1; done
sleep 20
kill -9 "$pid"
wait "$pid" 2>/dev/null
grep -q '^box 3 ' "$WORK/a.out" && { echo "FAILED: box 3 ended before the stop"; exit 1; }
echo "process $pid stopped by SIGKILL during box 3"
printf 'box 3 15,3' >> "$WORK/record.txt"
"$D" "$P" "$WIT" "$WORK/steps.txt" "$B" --threads "$TH" --start table --record "$WORK/record.txt" > "$WORK/b.out" 2>&1
rc=$?
grep -E '^(rank_v|record|box|check: the cover)' "$WORK/b.out" | cut -c1-200
ok=1
[ "$rc" = 1 ] || { echo "FAILED: the restart ended with $rc, not 1"; ok=0; }
grep -q '^rank_v: 5 steps of the ladder (5 from the record), 4 boxes (3 from the record)' "$WORK/b.out" || { echo "FAILED: not 5 steps and 3 boxes from the record"; ok=0; }
grep -q '^record: the line "box 3 15,3" is not a whole line' "$WORK/b.out" || { echo "FAILED: the torn line was not found"; ok=0; }
grep -q '^box 3 (15, 3, 4): PROVED; .*nodes 185454319 leaves 8935382 check value 74e6c91be9031247; 8935382 refuted, 0 SATISFIABLE, 0 over the node limit; 61936071 kernel nodes; jobs 77' "$WORK/b.out" || { echo "FAILED: box 3 without the counts of its record"; ok=0; }
grep -q '^check: the cover: the boxes hold every open type: FAILED' "$WORK/b.out" || { echo "FAILED: no failed cover check"; ok=0; }
[ "$(grep -c '^box 3 15,3,4 PROVED' "$WORK/record.txt")" = 1 ] || { echo "FAILED: the record has not one whole line of box 3"; ok=0; }
grep -q 'box 3 15,3$' "$WORK/record.txt" && { echo "FAILED: the torn line is still in the record"; ok=0; }
[ "$ok" = 1 ] && echo "PASSED: the restart took 5 steps and 3 boxes from the record, left out the torn line, proved box 3 with the counts of its record, and failed at the cover check" || exit 1
