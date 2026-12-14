#!/bin/bash
# All 88 IPs of parts 2 to 4 of the route through the entry point (src/ip_entry.rs, ip_prove): one verified call for
# an IP builds the model, sets up the leaf, checks the group and runs the theorem.  This script runs the two scripts of
# the earlier stages with the driver of the entry point, one IP at a time on TH threads, the jobs from a shared
# counter:
# - ../ipenum_threads/theorem_queue.sh: the 66 small classes, class 460 and the point;
# - ../ipenum_stage8/theorem_large.sh: the 21 large classes, the smallest first.
# Both compare each run with ipenum's records from the route: the nodes of the search, the leaves, the check value,
# and the counts of the completion search.
#   bash run_all.sh [TH]     TH threads (default 14); the logs go to $WORK/small and $WORK/large, and the lines of the
#                            two scripts to $WORK/small.out and $WORK/large.out; PART=small or PART=large runs one part;
#                            SUMMARIZE=1 runs nothing and prints the lines of the logs in $WORK
set -u
R=$(cd "$(dirname "$0")" && pwd)
TH=${1:-14}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/ipenum_entry.XXXXXX")}
PART=${PART:-all}
mkdir -p "$WORK/small" "$WORK/large" || exit 1
if [ "$PART" = all ] || [ "$PART" = small ]; then
  WORK=$WORK/small bash "$R/../ipenum_threads/theorem_queue.sh" "$TH" > "$WORK/small.out" 2>&1
fi
if [ "$PART" = all ] || [ "$PART" = large ]; then
  WORK=$WORK/large bash "$R/../ipenum_stage8/theorem_large.sh" "$TH" > "$WORK/large.out" 2>&1
fi
echo "small: $(grep -c 'PROVED' "$WORK/small.out") PROVED, $(grep -c 'equal to ipenum |' "$WORK/small.out") equal to ipenum, of $(grep -c '^[a-z]*[0-9]*: \|^point: ' "$WORK/small.out") IPs"
echo "large: $(grep -c 'PROVED' "$WORK/large.out") PROVED, $(grep -c 'counts equal to the route' "$WORK/large.out") with the route's counts, $(grep -c ': equal to ipenum' "$WORK/large.out") with ipenum's nodes and check value, of $(grep -c '^c[0-9]*: ' "$WORK/large.out") classes"
