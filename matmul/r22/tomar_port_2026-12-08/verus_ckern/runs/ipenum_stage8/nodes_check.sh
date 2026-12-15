#!/bin/bash
# The nodes of the search in the logs of the stage 8 run of 2026-12-14 against ipenum's totals from the route.
#
# ipenum's total of a class is the TOTAL line of its log (classes/runs/full/cC.*.log).  It equals the nodes of the top
# search above the split, plus the nodes of the jobs (the third field of classes/runs/full/cC.jobs; a job counts its
# root).  This script computes that sum too ("top + jobs"): the final driver's --jobs-only prints the nodes of the top
# search with the roots of the jobs, so the sum is that number, less the number of jobs, plus the nodes of the jobs.
# The log of class 487 has no TOTAL line, because the route stopped that run to split its last job by hand
# (classes/runs/full/j639).  For class 487 the script compares with "top + jobs", which equals the TOTAL line in
# the 20 classes that have one.
#
# The builds of that run left the nodes between the two split depths out of the count when jobs were split again
# (the final driver counts them).  For a class with such jobs this script adds them: --jobs-only prints the nodes of
# the top search and of the searches below the heavy jobs, with and without --refine, and the difference is what the
# log's count leaves out.
# The order of a class: classes/runs/full/order_C.chosen holds the path of the order file on the machine of the
# route's run.  The part of that path after the folder of this port names the same file in any copy of the
# repository, and ordfile gives it.
#   WORK=<the logs> bash nodes_check.sh
# Output: one line a class, then the number of classes whose total equals ipenum's.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
F=$P/classes/runs/full
ordfile() { echo "$P/$(sed 's|.*tomar_port_2026-12-08/||' "$F/order_$1.chosen")"; }
REFINE_SECS=${REFINE_SECS:-300}
n=0
eq=0
nt=0
eqt=0
for log in "$WORK"/c*.log; do
  c=$(basename "$log" .log)
  c=${c#c}
  grep -q '^theorem:' "$log" || continue
  d=$P/inputs/e1g/ip/hcap/run/c$c
  case $c in 485|487|490) sp=5;; *) sp=6;; esac
  h=$(grep '^verified search' "$log" | sed 's/.* \([0-9]*\) heavy jobs split again.*/\1/')
  q=$(grep '^verified search' "$log" | sed 's/.*): nodes \([0-9]*\) leaves.*/\1/')
  tot=$(grep -h '^TOTAL' "$F"/c$c.*.log | tail -1 | sed 's/,//g' | awk '{print $6}')
  a0=$("$V" "$d/ipns" --order "$(ordfile "$c")" --complete --E "$(awk '{print $1}' "$d/eb")" --theorem \
      --split $sp --threads 2 --jobs-only 2>&1 | grep '^jobs' | sed 's/.*: //')
  nj=$(awk 'END {print NR}' "$F/c$c.jobs")
  js=$(awk '{s += $3} END {printf "%d", s}' "$F/c$c.jobs")
  tj=$((a0 - nj + js))
  extra=0
  if [ "$h" != 0 ]; then
    a1=$("$V" "$d/ipns" --order "$(ordfile "$c")" --complete --E "$(awk '{print $1}' "$d/eb")" --theorem \
        --split $sp --threads 2 --jobs-only --refine "$F/c$c.jobs" --refine-secs "$REFINE_SECS" 2>&1 | grep '^jobs' | sed 's/.*: //')
    extra=$((a1 - a0))
  fi
  n=$((n + 1))
  if [ -n "$tot" ]; then
    nt=$((nt + 1))
    ref=$tot
    src="ipenum's TOTAL $tot"
    [ "$tot" = "$tj" ] && { eqt=$((eqt + 1)); src="$src (top + jobs: equal)"; } || src="$src (top + jobs: DIFFERENT, $tj)"
  else
    ref=$tj
    src="ipenum's top + jobs $tj (no TOTAL line)"
  fi
  verdict=DIFFERENT
  [ "$((q + extra))" = "$ref" ] && { verdict=equal; eq=$((eq + 1)); }
  echo "c$c: heavy jobs $h, nodes in the log $q, below the heavy jobs $extra, sum $((q + extra)), $src, $verdict"
done
echo "$eq of $n classes: the nodes of the search equal ipenum's total"
echo "$eqt of $nt classes with a TOTAL line: the TOTAL equals the top nodes plus the nodes of the jobs"
