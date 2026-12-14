#!/bin/bash
# Stage 7: the verified theorem of each IP (src/ip_orbit.rs, ip_theorem_run) on the 66 small classes and on class 460,
# with the options of the route (his order o_tighta, the basis of E from eb, --maxnodes 1000000; the hard list refuted
# with the node limit 2,000,000,000).  examples/ipenum_v.rs --theorem checks the group, runs the search from the root
# on one thread, refutes the hard list and prints PROVED when no solution over the labels has an instance with a
# completion.  The counts of the search are compared with ipenum's records from the route (classes/runs/small/
# results.txt; for class 460, 2,037,189 refuted and 50,551,201 nodes of the kernel).
#   bash theorem_all.sh [JOBS]   JOBS runs at once (default 12), the largest classes first; ONLY="..." restricts them
# Output: one line a class, then DONE.  The logs go to $WORK.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
JOBS=${1:-12}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/ipenum_theorem7.XXXXXX")}
RES=$P/classes/runs/small/results.txt
mkdir -p "$WORK" || exit 1
{
  awk '{for (i = 1; i <= NF; i++) if ($i == "thread-s") print $1, $(i + 1)}' "$RES" | while read -r nm ts; do
    echo "$nm $P/inputs/small_classes/ip/c${nm#?} $ts"
  done
  echo "c460 $P/inputs/e1g/ip/hcap/run/c460 140"
} | sort -k3,3 -g -r | awk -v only="${ONLY:-}" 'only == "" || index(" " only " ", " " $1 " ")' > "$WORK/list.txt"
run_one() {  # run_one NAME DIR
  local E
  E=$(awk '{print $1}' "$2/eb")
  /usr/bin/time -p "$V" "$2/ipns" --order "$2/o_tighta" --complete --E "$E" --maxnodes 1000000 --theorem \
      > "$WORK/$1.log" 2>&1
}
export -f run_one
export V WORK
echo "start $(date '+%Y-%m-%d %H:%M:%S') jobs $JOBS"
awk '{print $1, $2}' "$WORK/list.txt" | xargs -P "$JOBS" -n 2 bash -c 'run_one "$0" "$1"'
sort -k1,1 "$WORK/list.txt" | while read -r nm dir ts; do
  log=$WORK/$nm.log
  grp=$(grep '^group:' "$log" | sed 's/^group: //')
  srch=$(grep '^verified search on one thread' "$log" | sed 's/[;,]//g' | awk '{print $6, $8, $10, $15}')
  if [ "$nm" = c460 ]; then
    ref="2037189 0 0 50551201"
  else
    ref=$(grep "^$nm " "$RES" | awk '{for (i = 1; i <= NF; i++) { if ($i == "refuted-inside") u = $(i + 1); if ($i == "over-the-limit") o = $(i + 1); if ($i == "completion-nodes-inside") k = $(i + 1) } print u, 0, o, k}')
  fi
  thm=$(grep '^theorem:' "$log" | sed 's/^theorem: //')
  t=$(awk '/^real/ {print $2}' "$log")
  verdict="counts equal to the route"
  [ "$srch" = "$ref" ] || verdict="counts DIFFERENT (route $ref)"
  echo "$nm: $grp | search $srch | $verdict | $thm | real $t s"
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
