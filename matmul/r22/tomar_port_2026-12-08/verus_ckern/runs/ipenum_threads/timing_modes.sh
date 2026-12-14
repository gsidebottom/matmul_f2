#!/bin/bash
# The two ways to hand out the jobs, timed on a quiet machine with TH threads (default 10, the performance cores):
# - class 460 as in the route (--split 6): ipenum (IPENUM_BIN, a build of ../../../classes/ipenum.rs with the route's
#   flags), the verified theorem with the shared counter, and with fixed shares (--round-robin), in turn, PAIRS times;
# - class 303 as in the route (--split 5) with its jobs over 300 s split again at depth 9: the verified theorem with
#   the shared counter, then with fixed shares, once each.
# Prints the counts and the times of each run.
#   bash timing_modes.sh IPENUM_BIN [TH] [PAIRS]
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
I=$1
TH=${2:-10}
PAIRS=${3:-2}
OUT=${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/timing_modes.XXXXXX")}
tm() { awk '/^real/ {r = $2} /^user/ {u = $2} END {print "real", r, "user", u}' "$1"; }
vline() { grep '^verified search on' "$1" | sed 's/.*): //; s/;.*//'; }
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH pairs $PAIRS; load before: $(uptime | sed 's/.*load averages*: //')"
D=$P/inputs/e1g/ip/hcap/run/c460
E=$(awk '{print $1}' "$D/eb")
for k in $(seq 1 "$PAIRS"); do
  IPENUM_THREADS=$TH /usr/bin/time -p "$I" search "$D/ipns" --order "$D/o_tighta" --split 6 --complete --E "$E" \
      --maxnodes 1000000 > "$OUT/c460.ipenum.$k.log" 2>&1
  echo "class 460, round $k, ipenum: $(grep '^TOTAL' "$OUT/c460.ipenum.$k.log" | sed 's/,//g' | awk '{print "nodes", $6, "leaves", $8, "check value", $11}') | $(tm "$OUT/c460.ipenum.$k.log")"
  for mode in counter shares; do
    rr=""
    [ $mode = shares ] && rr=--round-robin
    /usr/bin/time -p "$V" "$D/ipns" --order "$D/o_tighta" --complete --E "$E" --maxnodes 1000000 --theorem --split 6 \
        --threads "$TH" $rr > "$OUT/c460.$mode.$k.log" 2>&1
    echo "class 460, round $k, verified theorem, $mode: $(vline "$OUT/c460.$mode.$k.log") | $(grep -c '^theorem: PROVED' "$OUT/c460.$mode.$k.log") PROVED | $(tm "$OUT/c460.$mode.$k.log")"
  done
done
D=$P/inputs/small_classes/ip/c303
E=$(awk '{print $1}' "$D/eb")
for mode in counter shares; do
  rr=""
  [ $mode = shares ] && rr=--round-robin
  /usr/bin/time -p "$V" "$D/ipns" --order "$D/o_tighta" --complete --E "$E" --maxnodes 1000000 --theorem --split 5 \
      --threads "$TH" $rr --refine "$P/classes/runs/small/e303.jobs" --refine-secs 300 > "$OUT/e303.$mode.log" 2>&1
  echo "class 303, verified theorem, $mode: $(vline "$OUT/e303.$mode.log") | $(grep -c '^theorem: PROVED' "$OUT/e303.$mode.log") PROVED | $(tm "$OUT/e303.$mode.log")"
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S'); load after: $(uptime | sed 's/.*load averages*: //')"
