#!/bin/bash
# Classes 303 and 321 split deeper than in the route: --split D (default 7) instead of 5, both classes at once, TH
# threads each, with the route's other options (his order, --complete --E, --maxnodes 1000000).  The totals must equal
# those at split 5 (compare_split.log): nodes, solutions, check value, the counts of the kernel and the hard leaves; the
# split changes only how the work is cut into jobs.  Prints per class the totals, the number of jobs, the longest job
# and the time.
#   bash deeper_split.sh [D] [TH]
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
D=${1:-7}
TH=${2:-6}
OUT=${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/deeper6.XXXXXX")}
echo "start $(date '+%Y-%m-%d %H:%M:%S') split $D threads $TH each; load: $(uptime | sed 's/.*load averages*: //')"
for nm in e303 e321; do
  dir=$P/inputs/small_classes/ip/c${nm#?}
  E=$(awk '{print $1}' "$dir/eb")
  /usr/bin/time -l "$V" "$dir/ipns" --order "$dir/o_tighta" --complete --E "$E" --maxnodes 1000000 --split "$D" \
      --threads "$TH" --job-stats "$OUT/$nm.jobs" --hard-out "$OUT/$nm.hard" > "$OUT/$nm.log" 2>&1 &
done
wait
for nm in e303 e321; do
  log=$OUT/$nm.log
  vt="$(grep '^verified search:' "$log" | awk '{print $4, $6}') $(grep '^check value' "$log" | awk '{print $3}')"
  vc=$(grep '^verified completion' "$log" | sed 's/[;,]//g' | awk '{print $7, $9, $11, $16, $18}')
  ref=$(grep "^$nm:" "$R/compare_split.log" | sed 's/^[^:]*: verified //' | awk -F'|' '{print $1 "|" $2}' | sed 's/ *| */ | /; s/ *$//')
  verdict=DIFFERENT
  [ "$vt | $vc" = "$ref" ] && verdict="equal to split 5"
  hard=$(sort -u "$OUT/$nm.hard" | grep -c .)
  if cmp -s <(sort -u "$P/classes/runs/small/$nm.hard") <(sort -u "$OUT/$nm.hard"); then hard="$hard, equal to the route's"; else hard="$hard, DIFFERENT from the route's"; fi
  long=$(sort -k6,6 -g -r "$OUT/$nm.jobs" | head -3 | awk '{printf "job %s %s s; ", $1, $6}')
  tm=$(awk '/ real / {print $1, $3}' "$log")
  echo "$nm split $D: $vt | $vc | $verdict | hard $hard | jobs $(grep -c . "$OUT/$nm.jobs"), longest: $long| wall user $tm"
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
