#!/bin/bash
# The verified threaded theorem with the jobs from a shared counter (src/ip_threads.rs, ip_theorem_queue; the default
# of the final driver) on the 66 small classes, class 460 and the point, one IP at a time on TH threads, with the
# options of the route: his order (the point: --orbit-order 0,3,2,4,5), the basis of E, --maxnodes 1000000, the split
# of the route (5 for the small classes, 6 for class 460, 4 for the point), the hard lists refuted with the node limit
# 2,000,000,000.  The jobs that took more than 300 s in the route's job log are split again at depth split + 4.
# Compared with ipenum's records from the route: the nodes of the search, the solutions and the check value (the TOTAL
# line of its log), and the counts of the completion search (refuted, satisfiable, over the node limit, nodes).  Since
# the two-row bound (2026-12-18) the verified search visits fewer nodes than ipenum: the solutions, the check value and
# the counts of the completion search must still be equal.
#   bash theorem_queue.sh [TH]   TH threads (default 12); ONLY="e150 c460 point" restricts the run; SUMMARIZE=1 runs
#                                nothing and prints the lines of the logs in $WORK
# Output: one line an IP, then DONE.  The logs go to $WORK.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
TH=${1:-12}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/ipenum_queue.XXXXXX")}
mkdir -p "$WORK" || exit 1
{
  awk '{print $1}' "$P/classes/runs/small/results.txt" | while read -r nm; do
    echo "$nm $P/inputs/small_classes/ip/c${nm#?} 5 $P/classes/runs/small/$nm"
  done
  echo "c460 $P/inputs/e1g/ip/hcap/run/c460 6 $P/classes/runs/full/c460"
  echo "point $P/inputs/e1g/ip 4 $P/point/runs/full/point"
} | awk -v only="${ONLY:-}" 'only == "" || index(" " only " ", " " $1 " ")' > "$WORK/list.txt"
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH"
while read -r nm dir sp ref; do
  log=$WORK/$nm.log
  if [ "$nm" = point ]; then
    ord="--orbit-order 0,3,2,4,5"
    E=1
  else
    ord="--order $dir/o_tighta"
    E=$(awk '{print $1}' "$dir/eb")
  fi
  if [ -z "${SUMMARIZE:-}" ]; then
    /usr/bin/time -p "$V" "$dir/ipns" $ord --complete --E "$E" --maxnodes 1000000 --theorem --split "$sp" \
        --threads "$TH" --refine "$ref.jobs" --refine-secs 300 > "$log" 2>&1
  fi
  [ -s "$log" ] || { echo "$nm: no log"; continue; }
  rlog=$(ls -t "$ref".*.log | grep -v '\.hard\.' | head -1)
  # nodes, solutions, check value; refuted, satisfiable, over the limit, kernel nodes
  rt=$(grep '^TOTAL' "$rlog" | sed 's/,//g' | awk '{print $6, $8, $11}')
  rc=$(grep '^completion search' "$rlog" | sed 's/[;,]//g' | awk '{print $9, $11, $13, $18}')
  line=$(grep '^verified search on' "$log" | sed 's/[;,()]//g')
  vt=$(echo "$line" | awk '{for (i = 1; i <= NF; i++) { if ($i == "nodes" && n == "") n = $(i + 1); if ($i == "leaves") l = $(i + 1); if ($i == "value") h = $(i + 1) } print n, l, h}')
  vc=$(echo "$line" | awk '{for (i = 1; i <= NF; i++) { if ($i == "refuted" && u == "") u = $(i - 1); if ($i == "SATISFIABLE") s = $(i - 1); if ($i == "over") o = $(i - 1); if ($i == "nodes" && $(i - 2) == "limit") k = $(i - 1) } print u, s, o, k}')
  jobs=$(echo "$line" | sed 's/.*split [0-9]* \([0-9]*\) jobs \([0-9]*\) heavy.*/\1 jobs \2 heavy/')
  grp=$(grep '^group:' "$log" | sed 's/^group: //; s/ ([0-9.]* s)//g')
  thm=$(grep '^theorem:' "$log" | sed 's/^theorem: //')
  t=$(awk '/^real/ {print $2}' "$log")
  u=$(awk '/^user/ {print $2}' "$log")
  # A search with more cuts than ipenum's (the two-row bound) visits fewer nodes and must find the same sets: then the
  # verdict names both node counts.
  verdict="equal to ipenum"
  if [ -z "$rt" ] || [ "$vt" != "$rt" ]; then
    if [ -n "$rt" ] && [ "${vt#* }" = "${rt#* }" ]; then
      verdict="the sets of ipenum, with ${vt%% *} nodes (ipenum ${rt%% *})"
    else
      verdict="search DIFFERENT (ipenum $rt)"
    fi
  fi
  [ -n "$rc" ] && [ "$vc" = "$rc" ] || verdict="$verdict, completion DIFFERENT (ipenum $rc)"
  echo "$nm: split $sp, $jobs | $grp | nodes leaves check $vt | refuted sat over kernel-nodes $vc | $verdict | $thm | real $t s user $u s"
done < "$WORK/list.txt"
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
