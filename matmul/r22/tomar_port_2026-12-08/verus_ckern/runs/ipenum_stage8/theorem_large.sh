#!/bin/bash
# Stage 8: the verified threaded theorem (src/ip_threads.rs) on the 21 large classes of the route, one class at a time
# on TH threads, with the options of the route's run (../../../classes/run_classes.sh): the chosen order
# (classes/runs/full/order_C.chosen), the basis of E, --maxnodes 1000000, the split 6 (5 for classes 485, 487 and 490),
# the hard lists refuted with the node limit 2,000,000,000.  The jobs that took more than REFINE_SECS seconds in the
# route's job log (classes/runs/full/cC.jobs) are split again at depth split + 4 (the route split job 639 of class 487
# at depth 9 by hand); the verified refine proves that the new list still covers every solution.  The counts are
# compared with the route's records (classes/runs/full/results.txt: solutions, refuted inside, over the node limit,
# nodes of the completion search).  The final driver also prints the nodes of the search and the check value, and
# they are compared with ipenum's: the TOTAL line of its log (classes/runs/full/cC.*.log).  The log of class 487 has
# no TOTAL line (the route stopped that run to split its last job by hand, classes/runs/full/j639), so its
# reference comes from its job log: the nodes of the top search (--jobs-only, less the roots of the jobs) plus the
# nodes of the jobs, and the wrapping sum of the check values of the jobs.  In the 20 classes with a TOTAL line,
# these sums equal the TOTAL line (nodes_check.sh for the nodes, ../ipenum_entry/check_values.sh for the check
# values).  A log of the builds before the final driver has no check value; for those, nodes_check.sh compares the
# nodes.
#   bash theorem_large.sh [TH]   TH threads (default 13); ONLY="420 460" restricts the run; ORDER="..." sets the order;
#                                MODE=rr gives each thread a fixed share of the jobs (--round-robin; then use about four
#                                times as many threads as cores, under nice); the default takes the jobs from a shared
#                                counter; SUMMARIZE=1 runs nothing and prints the lines of the logs in $WORK
# Output: one line a class, then DONE.  The logs go to $WORK.
# The order of a class: classes/runs/full/order_C.chosen holds the path of the order file on the machine of the
# route's run.  The part of that path after the folder of this port names the same file in any copy of the
# repository, and ordfile gives it.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
TH=${1:-13}
REFINE_SECS=${REFINE_SECS:-300}
MODE=${MODE:-queue}
RR=""
[ "$MODE" = rr ] && RR=--round-robin
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/ipenum_large.XXXXXX")}
F=$P/classes/runs/full
ordfile() { echo "$P/$(sed 's|.*tomar_port_2026-12-08/||' "$F/order_$1.chosen")"; }
mkdir -p "$WORK" || exit 1
# the classes, the smallest route time first
LIST=${ORDER:-$(awk '{for (i = 1; i <= NF; i++) if ($i == "thread-s") print $1, $(i + 1)}' "$F/results.txt" | sort -k2,2 -g | awk '{print $1}')}
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH refine-secs $REFINE_SECS work $WORK"
for c in $LIST; do
  [ -n "${ONLY:-}" ] && ! echo " $ONLY " | grep -q " $c " && continue
  d=$P/inputs/e1g/ip/hcap/run/c$c
  case $c in 485|487|490) sp=5;; *) sp=6;; esac
  log=$WORK/c$c.log
  if [ -z "${SUMMARIZE:-}" ]; then
    /usr/bin/time -p "$V" "$d/ipns" --order "$(ordfile "$c")" --complete --E "$(awk '{print $1}' "$d/eb")" \
        --maxnodes 1000000 --theorem --split "$sp" --threads "$TH" $RR --refine "$F/c$c.jobs" \
        --refine-secs "$REFINE_SECS" > "$log" 2>&1
  fi
  [ -s "$log" ] || { echo "c$c: no log"; continue; }
  ref=$(grep "^$c " "$F/results.txt" | awk '{for (i = 1; i <= NF; i++) { if ($i == "solutions") s = $(i + 1); if ($i == "refuted-inside") u = $(i + 1); if ($i == "over-the-limit") o = $(i + 1); if ($i == "completion-nodes-inside") k = $(i + 1) } print s, u, 0, o, k}')
  grp=$(grep '^group:' "$log" | sed 's/^group: //; s/ ([0-9.]* s)//g')
  srch=$(grep '^verified search on' "$log" | sed 's/[;,()]//g' | awk '{for (i = 1; i <= NF; i++) { if ($i == "leaves") l = $(i + 1); if ($i == "refuted" && u == "") u = $(i - 1); if ($i == "SATISFIABLE") s = $(i - 1); if ($i == "over") o = $(i - 1); if ($i == "nodes" && $(i - 2) == "limit") k = $(i - 1) } print l, u, s, o, k}')
  jobs=$(grep '^verified search on' "$log" | sed 's/.*split [0-9]*, \([0-9]*\) jobs, \([0-9]*\) heavy jobs split again at depth \([0-9]*\).*/\1 jobs, \2 heavy at depth \3/')
  nth=$(grep '^verified search on' "$log" | sed 's/^verified search on \([0-9]*\) threads.*/\1/')
  thm=$(grep '^theorem:' "$log" | sed 's/^theorem: //')
  t=$(awk '/^real/ {print $2}' "$log")
  u=$(awk '/^user/ {print $2}' "$log")
  verdict="counts equal to the route"
  [ -n "$srch" ] && [ "$srch" = "$ref" ] || verdict="counts DIFFERENT (route $ref)"
  nc=""
  if grep '^verified search on' "$log" | grep -q 'check value'; then
    vt=$(grep '^verified search on' "$log" | sed 's/[;,()]//g' | awk '{for (i = 1; i <= NF; i++) { if ($i == "nodes" && n == "") n = $(i + 1); if ($i == "value") h = $(i + 1) } print n, h}')
    rt=$(grep -h '^TOTAL' "$F"/c$c.*.log 2>/dev/null | tail -1 | sed 's/,//g' | awk '{print $6, $11}')
    if [ -z "$rt" ]; then
      a0=$("$V" "$d/ipns" --order "$(ordfile "$c")" --complete --E "$(awk '{print $1}' "$d/eb")" --theorem \
          --split "$sp" --threads 2 --jobs-only 2>&1 | grep '^jobs' | sed 's/.*: //')
      rt=$(python3 -c 'import sys
s = 0; n = 0; k = 0
for l in open(sys.argv[1]):
    t = l.split(); n += int(t[2]); s = (s + int(t[4], 16)) & (2**64 - 1); k += 1
print(int(sys.argv[2]) - k + n, "%016x" % s)' "$F/c$c.jobs" "$a0")
    fi
    nc=" | nodes check $vt: equal to ipenum"
    [ -n "$rt" ] && [ "$vt" = "$rt" ] || nc=" | nodes check $vt: DIFFERENT (ipenum $rt)"
  fi
  echo "c$c: $nth threads, split $sp, $jobs | $grp | leaves refuted sat over kernel-nodes $srch | $verdict$nc | $thm | real $t s user $u s"
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
