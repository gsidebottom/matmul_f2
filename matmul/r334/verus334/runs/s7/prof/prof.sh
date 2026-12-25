#!/bin/bash
# prof.sh NAME SET [options]: sample the verified search (ksolve_v) on a leaf set of runs/s7/set for 15 s, after 4 s
# of warm-up, at nice 10; the search is then stopped by its pid.  Output: NAME.sample.txt in WORK (default: $TMPDIR/s7prof).
set -u
HERE=$(cd "$(dirname "$0")/../../.." && pwd)
I=${I:-$HOME/projects/rank444-f2-search/src/search/inputs}
W=${WORK:-${TMPDIR:-/tmp}/s7prof}; mkdir -p "$W"
NAME=$1; CLS=$2; SET=$3; shift 3
K=$W/ksolve_v_prof; cp "$HERE/target/release/examples/ksolve_v" "$K"
nice -n 10 "$K" "$I/seeded334.tsv" "$CLS" "$HERE/runs/s7/set/$SET" "$@" > "$W/$NAME.out" 2>&1 &
P=$!
sleep 4
sample $P 15 -file "$W/$NAME.sample.txt" > /dev/null 2>&1
kill $P 2>/dev/null; wait $P 2>/dev/null
echo "sampled $NAME (pid $P)"
