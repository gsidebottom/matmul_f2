#!/bin/bash
# The build for 256 elements before and after the width change of stage R5 (src/ip_bits.rs: sets of IW words):
# class 460 through the verified entry point, as in the route (--split 6), the two builds in turn, PAIRS times, on
# TH threads.  BEFORE and AFTER are builds of examples/ipenum_v.rs: of commit a6e37ab, and of the tree with the
# width change (without the feature wide).
#   bash ab_width.sh BEFORE AFTER [TH] [PAIRS]
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
TH=${3:-10}
PAIRS=${4:-3}
OUT=${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/ab_width.XXXXXX")}
D=$P/inputs/e1g/ip/hcap/run/c460
E=$(awk '{print $1}' "$D/eb")
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH pairs $PAIRS; load before: $(uptime | sed 's/.*load averages*: //')"
for k in $(seq 1 "$PAIRS"); do
  for v in before after; do
    B=$1
    [ $v = after ] && B=$2
    /usr/bin/time -p "$B" "$D/ipns" --order "$D/o_tighta" --complete --E "$E" --maxnodes 1000000 --theorem --split 6 \
        --threads "$TH" > "$OUT/$v.$k.log" 2>&1
    echo "round $k $v: $(grep '^verified search on' "$OUT/$v.$k.log" | sed 's/.*): //; s/;.*//') | $(grep -c '^theorem: PROVED' "$OUT/$v.$k.log") PROVED | $(awk '/^real/ {r = $2} /^user/ {u = $2} END {print "real", r, "user", u}' "$OUT/$v.$k.log")"
  done
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S'); load after: $(uptime | sed 's/.*load averages*: //')"
