#!/bin/bash
# Stage 5: the leaves.  examples/ipenum_v.rs with --complete --E (src/ip_leaf.rs) on the 66 small classes and on
# class 460, with the options of the route: his order (o_tighta), the basis of E from the class's file eb, and
# --maxnodes 1000000 for the 66 small classes (../../../classes/run_small_classes.sh).
#
# The references are ipenum's records from the route:
# - the 66 small classes: ../../../classes/runs/small/results.txt (solutions, refuted, over the node limit, nodes of
#   the completion search; the route split each class into jobs, which changes none of these) and the hard files
#   ../../../classes/runs/small/NAME.hard (compared as sorted sets of lines);
# - class 460: ../../../classes/runs/class460_enumerate_and_refute.log (2,037,189 solutions, all refuted, 50,551,201
#   nodes of the completion search, 1,168,514 solutions with at most one node);
# - the nodes of the search: ../ipenum_stage4/compare_with_group.log (ipenum on one thread, no split).
#
#   bash compare.sh [JOBS]     runs JOBS drivers at once (default 12), the largest classes first; ONLY="e150 c460"
#                              restricts the run to the classes named
# Output: one line a class, then DONE.  The logs and hard files of the driver go to $WORK (default a new directory
# under ${TMPDIR:-/tmp}).
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
JOBS=${1:-12}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/ipenum_compare5.XXXXXX")}
RES=$P/classes/runs/small/results.txt
S4=$R/../ipenum_stage4/compare_with_group.log
mkdir -p "$WORK" || exit 1
# the list: name, directory, the route's seconds (for the order of the runs)
{
  awk '{for (i = 1; i <= NF; i++) if ($i == "thread-s") print $1, $(i + 1)}' "$RES" | while read -r nm ts; do
    echo "$nm $P/inputs/small_classes/ip/c${nm#?} $ts"
  done
  echo "c460 $P/inputs/e1g/ip/hcap/run/c460 140"
} | sort -k3,3 -g -r | awk -v only="${ONLY:-}" 'only == "" || index(" " only " ", " " $1 " ")' > "$WORK/list.txt"
run_one() {  # run_one NAME DIR
  local E
  E=$(awk '{print $1}' "$2/eb")
  timeout 21600 "$V" "$2/ipns" --order "$2/o_tighta" --complete --E "$E" --maxnodes 1000000 \
      --hard-out "$WORK/$1.hard" > "$WORK/$1.log" 2>&1
}
export -f run_one
export V WORK
awk '{print $1, $2}' "$WORK/list.txt" | xargs -P "$JOBS" -n 2 bash -c 'run_one "$0" "$1"'
# the comparison, in the order of the names
sort -k1,1 "$WORK/list.txt" | while read -r nm dir ts; do
  log=$WORK/$nm.log
  nodes=$(grep '^verified search:' "$log" | awk '{print $4, $6}')
  cl=$(grep '^verified completion' "$log" | sed 's/[;,]//g')
  ver="$(echo "$nodes" | awk '{print $2}') $(echo "$cl" | awk '{print $7, $11, $16}')"
  sat=$(echo "$cl" | awk '{print $9}')
  le1=$(echo "$cl" | awk '{print $18}')
  lt=$(grep -c 'equal to ipenum' "$log")
  c=c${nm#?}
  s4=$(grep "^$c " "$S4" | sed 's/.*| verified //; s/ |.*//')
  if [ "$nm" = c460 ]; then
    ref="2037189 2037189 0 50551201"
    hard=$( [ -s "$WORK/$nm.hard" ] && echo "hard DIFFERENT" || echo "hard equal (none)")
    extra=" | at most one node $le1 (ipenum 1168514)"
    [ "$le1" = 1168514 ] || extra="$extra MISMATCH"
  else
    ref=$(grep "^$nm " "$RES" | awk '{for (i = 1; i <= NF; i++) { if ($i == "solutions") s = $(i + 1); if ($i == "refuted-inside") u = $(i + 1); if ($i == "over-the-limit") o = $(i + 1); if ($i == "completion-nodes-inside") k = $(i + 1) } print s, u, o, k}')
    if cmp -s <(sort -u "$P/classes/runs/small/$nm.hard" 2>/dev/null) <(sort -u "$WORK/$nm.hard"); then
      hard="hard equal ($(sort -u "$WORK/$nm.hard" | grep -c .))"
    else
      hard="hard DIFFERENT"
    fi
    extra=""
  fi
  verdict=equal
  [ -n "$cl" ] && [ "$ver" = "$ref" ] && [ "$sat" = 0 ] || verdict=DIFFERENT
  [ "$nodes" = "$s4" ] || verdict="$verdict, nodes DIFFERENT from stage 4 ($s4)"
  [ "$lt" = 1 ] || verdict="$verdict, values not checked against lt"
  case "$hard" in *DIFFERENT*) verdict="$verdict, $hard";; esac
  echo "$nm: route $ref | verified $ver | nodes ${nodes:-none} | $hard$extra | $verdict"
done
echo DONE
