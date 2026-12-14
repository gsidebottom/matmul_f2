#!/bin/bash
# Stage 6: the jobs.  examples/ipenum_v.rs with --split (src/ip_job.rs) on the 66 small classes and on class 460,
# with the options of the route: his order (o_tighta), the basis of E from the class's file eb, --maxnodes 1000000,
# the split of the route (5 for the small classes, ../../../classes/run_small_classes.sh; 6 for class 460,
# ../../../classes/run_classes.sh), and TH threads.  Each class runs alone on its threads, as in the route.
#
# The references are ipenum's records from the route:
# - its log: the TOTAL line (nodes, solutions, check value) and the line of the completion search; the latest
#   ../../../classes/runs/small/NAME.*.log, and ../../../classes/runs/full/c460.*.log;
# - its job log NAME.jobs, one line a job: every field but the seconds;
# - its hard file NAME.hard, as sorted sets of lines.
#
#   bash compare.sh [TH]     TH threads a class (default 12); ONLY="e150 c460" restricts the run to the classes named;
#                            THFILE names a file whose number, when present, replaces TH from the next class on
# Output: one line a class with its time, then DONE.  The logs, job files and hard files go to $WORK (default a new
# directory under ${TMPDIR:-/tmp}).
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
TH=${1:-12}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/ipenum_compare6.XXXXXX")}
SM=$P/classes/runs/small
FU=$P/classes/runs/full
mkdir -p "$WORK" || exit 1
{
  awk '{print $1}' "$SM/results.txt" | while read -r nm; do echo "$nm $P/inputs/small_classes/ip/c${nm#?} 5 $SM/$nm"; done
  echo "c460 $P/inputs/e1g/ip/hcap/run/c460 6 $FU/c460"
} | awk -v only="${ONLY:-}" 'only == "" || index(" " only " ", " " $1 " ")' > "$WORK/list.txt"
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH work $WORK"
while read -r nm dir split ref; do
  # the threads can change between classes: THFILE holds the number to use from the next class on
  [ -n "${THFILE:-}" ] && [ -s "$THFILE" ] && TH=$(cat "$THFILE")
  E=$(awk '{print $1}' "$dir/eb")
  log=$WORK/$nm.log
  /usr/bin/time -l "$V" "$dir/ipns" --order "$dir/o_tighta" --complete --E "$E" --maxnodes 1000000 \
      --split "$split" --threads "$TH" --job-stats "$WORK/$nm.jobs" --hard-out "$WORK/$nm.hard" > "$log" 2>&1
  rlog=$(ls -t "$ref".*.log | grep -v '\.hard\.' | head -1)
  # nodes, solutions, check value; refuted, satisfiable, over the limit, kernel nodes, at most one node
  rt=$(grep '^TOTAL' "$rlog" | sed 's/,//g' | awk '{print $6, $8, $11}')
  rc=$(grep '^completion search' "$rlog" | sed 's/[;,]//g' | awk '{print $9, $11, $13, $18, $20}')
  vt="$(grep '^verified search:' "$log" | awk '{print $4, $6}') $(grep '^check value' "$log" | awk '{print $3}')"
  vc=$(grep '^verified completion' "$log" | sed 's/[;,]//g' | awk '{print $7, $9, $11, $16, $18}')
  verdict=equal
  [ -n "$rt" ] && [ "$vt" = "$rt" ] || verdict="DIFFERENT search (route $rt)"
  [ -n "$rc" ] && [ "$vc" = "$rc" ] || verdict="$verdict, DIFFERENT completion (route $rc)"
  nj=$(grep -c . "$WORK/$nm.jobs")
  if cmp -s <(sort -n "$ref.jobs" | awk '{$6 = ""; print}') <(sort -n "$WORK/$nm.jobs" | awk '{$6 = ""; print}'); then
    jl="$nj job lines equal"
  else
    jl="job lines DIFFERENT"
    verdict="$verdict, job lines DIFFERENT"
  fi
  if cmp -s <(sort -u "$ref.hard" 2>/dev/null) <(sort -u "$WORK/$nm.hard"); then
    hard="hard equal ($(sort -u "$WORK/$nm.hard" | grep -c .))"
  else
    hard="hard DIFFERENT"
    verdict="$verdict, hard DIFFERENT"
  fi
  tm=$(awk '/ real / {print $1, $3}' "$log")
  echo "$nm: verified $vt | $vc | $jl | $hard | wall user $tm | $verdict"
done < "$WORK/list.txt"
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
