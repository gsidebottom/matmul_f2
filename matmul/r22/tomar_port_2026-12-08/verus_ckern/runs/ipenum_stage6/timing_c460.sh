#!/bin/bash
# Class 460 split into jobs as in the route (--split 6, his order, --complete --E 84,..., --maxnodes 1000000), on TH
# threads: ipenum and the verified driver in turn, PAIRS pairs, each pair in the order ipenum, verified.  ipenum is a
# build of ../../../classes/ipenum.rs with the route's flags (IPENUM_BIN).  Prints the lines of each run that hold the
# counts and the times.
#   bash timing_c460.sh IPENUM_BIN [TH] [PAIRS]
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
I=$1
TH=${2:-10}
PAIRS=${3:-2}
D=$P/inputs/e1g/ip/hcap/run/c460
E=$(awk '{print $1}' "$D/eb")
OUT=${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/timing6.XXXXXX")}
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH pairs $PAIRS E $E; other load: $(uptime | sed 's/.*load averages*: //')"
for k in $(seq 1 "$PAIRS"); do
  for prog in ipenum verified; do
    if [ $prog = ipenum ]; then
      IPENUM_THREADS=$TH /usr/bin/time -l "$I" search "$D/ipns" --order "$D/o_tighta" --split 6 --complete --E "$E" \
          --maxnodes 1000000 > "$OUT/$prog.$k.log" 2>&1
      cnt=$(grep '^TOTAL' "$OUT/$prog.$k.log" | sed 's/,//g' | awk '{print "nodes", $6, "solutions", $8, "check", $11}')
    else
      /usr/bin/time -l "$V" "$D/ipns" --order "$D/o_tighta" --split 6 --threads "$TH" --complete --E "$E" \
          --maxnodes 1000000 > "$OUT/$prog.$k.log" 2>&1
      cnt=$(echo "$(grep '^verified search' "$OUT/$prog.$k.log" | awk '{print "nodes", $4, "solutions", $6}') check $(grep '^check value' "$OUT/$prog.$k.log" | awk '{print $3}')")
    fi
    tm=$(awk '/ real / {print "real", $1, "user", $3, "sys", $5}' "$OUT/$prog.$k.log")
    echo "pair $k $prog: $cnt | $tm | load after: $(uptime | sed 's/.*load averages*: //')"
  done
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
