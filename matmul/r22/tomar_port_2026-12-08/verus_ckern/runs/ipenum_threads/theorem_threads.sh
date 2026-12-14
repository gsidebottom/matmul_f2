#!/bin/bash
# The verified threaded theorem (src/ip_threads.rs, ip_theorem_threads) on the 66 small classes, class 460 and the
# point, one IP at a time on TH threads, with the options of the route: his order (the point: --orbit-order
# 0,3,2,4,5), the basis of E, --maxnodes 1000000, the hard lists refuted with the node limit 2,000,000,000, and the
# split of the route (5 for the small classes, 6 for class 460, 4 for the point) except classes 303 and 321 at
# split 7 (at split 5 each ends with one long job).  The counts are compared with the single-thread theorem of stage 7
# (../ipenum_stage7/theorem_all.log) and, for the point, with ipenum's route log (../../../point/runs/full).
# Each thread has a fixed share of the jobs (--round-robin), as in the build that made theorem_threads.log; the final
# driver takes the jobs from a shared counter by default (theorem_queue.sh).
#   bash theorem_threads.sh [TH]   TH threads (default 12); ONLY="e150 c460 point" restricts the run
# Output: one line an IP, then DONE.  The logs go to $WORK.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
TH=${1:-12}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/ipenum_threads.XXXXXX")}
S7=$R/../ipenum_stage7/theorem_all.log
mkdir -p "$WORK" || exit 1
{
  awk '{print $1}' "$P/classes/runs/small/results.txt" | while read -r nm; do
    sp=5
    case $nm in e303|e321) sp=7;; esac
    echo "$nm $P/inputs/small_classes/ip/c${nm#?} $sp"
  done
  echo "c460 $P/inputs/e1g/ip/hcap/run/c460 6"
  echo "point $P/inputs/e1g/ip 4"
} | awk -v only="${ONLY:-}" 'only == "" || index(" " only " ", " " $1 " ")' > "$WORK/list.txt"
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH"
while read -r nm dir sp; do
  log=$WORK/$nm.log
  if [ "$nm" = point ]; then
    /usr/bin/time -p "$V" "$dir/ipns" --orbit-order 0,3,2,4,5 --complete --E 1 --maxnodes 1000000 --theorem \
        --split "$sp" --threads "$TH" --round-robin > "$log" 2>&1
    ref="7409768 0 0 $(grep '^completion search' "$P/point/runs/full/point.1210_210437.log" | sed 's/[;,]//g' | awk '{print $18}')"
  else
    /usr/bin/time -p "$V" "$dir/ipns" --order "$dir/o_tighta" --complete --E "$(awk '{print $1}' "$dir/eb")" \
        --maxnodes 1000000 --theorem --split "$sp" --threads "$TH" --round-robin > "$log" 2>&1
    ref=$(grep "^$nm:" "$S7" | sed 's/.*| search //' | awk '{print $1, $2, $3, $4}')
  fi
  grp=$(grep '^group:' "$log" | sed 's/^group: //')
  srch=$(grep '^verified search on' "$log" | sed 's/[;,()]//g' | awk '{for (i = 1; i <= NF; i++) { if ($i == "refuted" && u == "") u = $(i - 1); if ($i == "SATISFIABLE") s = $(i - 1); if ($i == "over") o = $(i - 1); if ($i == "nodes" && $(i - 2) == "limit") k = $(i - 1) } print u, s, o, k}')
  jobs=$(grep '^verified search on' "$log" | sed 's/.*split [0-9]* \([0-9]*\) jobs.*/\1/; s/.*split [0-9]*, \([0-9]*\) jobs.*/\1/')
  thm=$(grep '^theorem:' "$log" | sed 's/^theorem: //')
  t=$(awk '/^real/ {print $2}' "$log")
  verdict="counts equal"
  [ -n "$srch" ] && [ "$srch" = "$ref" ] || verdict="counts DIFFERENT (reference $ref)"
  echo "$nm: split $sp, $jobs jobs | $grp | search $srch | $verdict | $thm | real $t s"
done < "$WORK/list.txt"
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
