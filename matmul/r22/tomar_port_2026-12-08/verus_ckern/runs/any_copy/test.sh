#!/bin/bash
# The run scripts that read classes/runs/full/order_C.chosen work from any copy of the repository (2026-12-15).
#
# An order record (classes/runs/full/order_C.chosen) holds the path of the chosen order file of class C on the machine
# of the route's run.  Four scripts gave that path to the programs as it stands, so they ran only in that folder of
# that machine: classes/runs/full/j639/run.sh, ../ipenum_stage7/group_all.sh, ../ipenum_stage8/theorem_large.sh and
# ../ipenum_stage8/nodes_check.sh (../ipenum_entry/run_all.sh runs theorem_large.sh).  Since 2026-12-15 they take the
# part of the path after the folder of this port, which names the same file in any copy, as
# ../ipenum_stage4/compare.sh already did.  The order records are unchanged.
#
# This test runs the five scripts in three places:
#   here    the repository itself: group_all.sh, theorem_large.sh on class 460, nodes_check.sh, compare.sh models;
#   copy    a clone at another path, the records as they are: the same, with theorem_large.sh through run_all.sh, then
#           ../ipenum_entry/check_values.sh, and j639/run.sh (it reads its 6,050 finished parts back);
#   moved   a clone whose order records name a folder that does not exist, as on a reader's machine: the same, and
#           j639/run.sh also without its job log, so that it searches (stopped after 25 s).
# In "moved" the scripts of commit 57f1a15, before the change, are the control: the four changed scripts must fail.
# Each result is compared with the committed record of the route or of step 3.  j639/run.sh writes into its own
# folder, so it runs in the clones only.
#
# The clones get what a reader provides: the inputs (a link to the inputs of this repository), the job log of class
# 460 (zstd -d of its .zst), the driver (a copy of V) and the binary of the class run (a copy of IPENUM).
#   bash test.sh [TH]    TH threads for class 460 (default 10); WORK=<a folder for the clones and the logs> (default: a
#                        new temporary one); V and IPENUM as below
# Output: one line a check, then the number of checks that passed.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
TOP=$(cd "$P" && git rev-parse --show-toplevel) || exit 1
PORT=${P#"$TOP"/}
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
IPENUM=${IPENUM:-$P/classes/runs/full/ipenum_bin}
TH=${1:-10}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/any_copy.XXXXXX")}
OLD=57f1a15
SCRIPTS="classes/runs/full/j639/run.sh verus_ckern/runs/ipenum_stage7/group_all.sh verus_ckern/runs/ipenum_stage8/theorem_large.sh verus_ckern/runs/ipenum_stage8/nodes_check.sh"
[ -x "$V" ] && [ -x "$IPENUM" ] || { echo "no driver or no ipenum binary"; exit 1; }
mkdir -p "$WORK" || exit 1
[ -e "$WORK/copy" ] || [ -e "$WORK/moved" ] && { echo "WORK already holds a clone"; exit 1; }
C1=$WORK/copy/$PORT
C2=$WORK/moved/$PORT
(cd "$TOP" && git diff -- $(for s in $SCRIPTS; do echo "$PORT/$s"; done)) > "$WORK/scripts.patch"
for c in copy moved; do
  git clone -q "$TOP" "$WORK/$c" || exit 1
  [ -s "$WORK/scripts.patch" ] && { (cd "$WORK/$c" && git apply "$WORK/scripts.patch") || exit 1; }
  C=$WORK/$c/$PORT
  for s in $SCRIPTS; do
    git -C "$WORK/$c" show "$OLD:$PORT/$s" > "$C/$(dirname "$s")/OLD_$(basename "$s")" || exit 1
  done
  ln -s "$P/inputs" "$C/inputs"
  zstd -d -k -q "$C/classes/runs/full/c460.jobs.zst" || exit 1
  mkdir -p "$C/verus_ckern/target/release/examples"
  cp "$V" "$C/verus_ckern/target/release/examples/ipenum_v"
  cp "$IPENUM" "$C/classes/runs/full/ipenum_bin"
done
for f in "$C2"/classes/runs/full/order_*.chosen; do
  sed 's|.*tomar_port_2026-12-08/|/nonexistent/elsewhere/tomar_port_2026-12-08/|' "$f" > "$f.tmp" && mv "$f.tmp" "$f"
done
n=0; gone=0
for f in "$C2"/classes/runs/full/order_*.chosen; do n=$((n + 1)); [ -e "$(cat "$f")" ] || gone=$((gone + 1)); done
echo "start $(date '+%Y-%m-%d %H:%M:%S'); the scripts of the test: $(git -C "$TOP" rev-parse --short HEAD)$([ -s "$WORK/scripts.patch" ] && echo ' with the changes of the working tree'); the control: $OLD"
echo "moved: $gone of $n order records name a file that does not exist"
pass=0; total=0
check() {  # check NAME ok|FAILED DETAIL
  total=$((total + 1))
  [ "$2" = ok ] && pass=$((pass + 1))
  echo "$1: $2${3:+ ($3)}"
}
is() { [ "$1" = "$2" ] && echo ok || echo FAILED; }

# the group check on all 88 files: four runs at once, one thread each
bash "$P/verus_ckern/runs/ipenum_stage7/group_all.sh" > "$WORK/here_group.out" 2>&1 &
G1=$!
bash "$C1/verus_ckern/runs/ipenum_stage7/group_all.sh" > "$WORK/copy_group.out" 2>&1 &
G2=$!
bash "$C2/verus_ckern/runs/ipenum_stage7/group_all.sh" > "$WORK/moved_group.out" 2>&1 &
G3=$!
bash "$C2/verus_ckern/runs/ipenum_stage7/OLD_group_all.sh" > "$WORK/control_group.out" 2>&1 &
G4=$!

# the theorem on class 460, then the node check on its log
normL() { grep '^c460: ' | sed -E 's/^c460: [0-9]+ threads/c460: N threads/; s/\([0-9.]+ s\)/(T s)/g; s/ \| real .*//'; }
refL=$(normL < "$P/verus_ckern/runs/ipenum_entry/theorem_large.log")
refN=$(grep '^c460: ' "$P/verus_ckern/runs/ipenum_stage8/nodes_check.txt")
WORK=$WORK/here_large V=$V ONLY=460 bash "$P/verus_ckern/runs/ipenum_stage8/theorem_large.sh" "$TH" > "$WORK/here_large.out" 2>&1
check "here: theorem_large.sh on class 460 against ../ipenum_entry/theorem_large.log" "$(is "$(normL < "$WORK/here_large.out")" "$refL")" "$(grep -c PROVED "$WORK/here_large.out") PROVED"
WORK=$WORK/here_large V=$V bash "$P/verus_ckern/runs/ipenum_stage8/nodes_check.sh" > "$WORK/here_nodes.out" 2>&1
check "here: nodes_check.sh on that log against ../ipenum_stage8/nodes_check.txt" "$(is "$(grep '^c460: ' "$WORK/here_nodes.out")" "$refN")"
WORK=$WORK/copy_entry V=$V PART=large ONLY=460 bash "$C1/verus_ckern/runs/ipenum_entry/run_all.sh" "$TH" > "$WORK/copy_run_all.out" 2>&1
check "copy: run_all.sh, the large part on class 460" "$(is "$(normL < "$WORK/copy_entry/large.out")" "$refL")" "$(grep -c PROVED "$WORK/copy_entry/large.out") PROVED"
WORK=$WORK/copy_entry/large V=$V bash "$C1/verus_ckern/runs/ipenum_stage8/nodes_check.sh" > "$WORK/copy_nodes.out" 2>&1
check "copy: nodes_check.sh on that log" "$(is "$(grep '^c460: ' "$WORK/copy_nodes.out")" "$refN")"
WORK=$WORK/copy_entry/large bash "$C1/verus_ckern/runs/ipenum_entry/check_values.sh" > "$WORK/copy_values.out" 2>&1
check "copy: check_values.sh on that log" "$(is "$(grep -c '^1 of 1 ' "$WORK/copy_values.out")" 2)"
WORK=$WORK/moved_large V=$V ONLY=460 bash "$C2/verus_ckern/runs/ipenum_stage8/theorem_large.sh" "$TH" > "$WORK/moved_large.out" 2>&1
check "moved: theorem_large.sh on class 460" "$(is "$(normL < "$WORK/moved_large.out")" "$refL")" "$(grep -c PROVED "$WORK/moved_large.out") PROVED"
WORK=$WORK/moved_large V=$V bash "$C2/verus_ckern/runs/ipenum_stage8/nodes_check.sh" > "$WORK/moved_nodes.out" 2>&1
check "moved: nodes_check.sh on that log" "$(is "$(grep '^c460: ' "$WORK/moved_nodes.out")" "$refN")"
WORK=$WORK/control_large V=$V ONLY=460 bash "$C2/verus_ckern/runs/ipenum_stage8/OLD_theorem_large.sh" "$TH" > "$WORK/control_large.out" 2>&1
check "control, moved: the theorem_large.sh of $OLD proves nothing" "$(is "$(grep -c PROVED "$WORK/control_large.out")" 0)" "$(grep -c 'cannot read the order file' "$WORK/control_large/c460.log") order file not read"
WORK=$WORK/moved_large V=$V bash "$C2/verus_ckern/runs/ipenum_stage8/OLD_nodes_check.sh" > "$WORK/control_nodes.out" 2>&1
check "control, moved: the nodes_check.sh of $OLD gets another sum of the top search and the jobs" "$(is "$(grep -c 'top + jobs: DIFFERENT' "$WORK/control_nodes.out")" 1)"

# the fifth reader, unchanged: the models of all 88 IPs against ipenum's, with the order of the route for the large classes
refM=$P/verus_ckern/runs/ipenum_stage4/compare_models.log
for n in here copy moved; do
  case $n in here) C=$P;; copy) C=$C1;; moved) C=$C2;; esac
  bash "$C/verus_ckern/runs/ipenum_stage4/compare.sh" models > "$WORK/${n}_models.out" 2>&1
  check "$n: ../ipenum_stage4/compare.sh models against its record compare_models.log" "$(cmp -s "$WORK/${n}_models.out" "$refM" && echo ok || echo FAILED)" "$(grep -c '| equal' "$WORK/${n}_models.out") models equal to ipenum's"
done

# the run of job 639 of class 487 in parts (13 threads; 24 minutes in the route), in the clones only
below() { local c; for c in $(pgrep -P "$1"); do echo "$c"; below "$c"; done; }   # every descendant of a PID
j639() {  # j639 NAME CLONE SCRIPT: run it; after 25 s stop the search by its PID, if it still runs
  local d=$2/classes/runs/full/j639
  (cd "$d" && bash "$3") > "$WORK/$1_j639.stdout" 2>&1 &
  local pid=$! q
  sleep 25
  J639_STATE="ended by itself"
  if kill -0 "$pid" 2>/dev/null; then
    J639_STATE="searching after 25 s, not stopped"
    for q in $(below "$pid"); do   # the search is the descendant that runs ipenum_bin (caffeinate leaves a helper beside it)
      case "$(ps -p "$q" -o comm=)" in */ipenum_bin) kill "$q" && J639_STATE="searching after 25 s, stopped";; esac
    done
  fi
  wait "$pid"
  J639_LOG=$(ls -t "$d"/c487_j639.*.log | head -1)
}
routeT=$(grep '^TOTAL' "$P/classes/runs/full/j639/c487_j639.1211_131401.log")
j639 copy "$C1" run.sh
check "copy: j639/run.sh reads its 6,050 finished parts back and gives the route's total" "$(is "$(grep '^TOTAL' "$J639_LOG")" "$routeT")" "$J639_STATE; $(grep -c '6050 finished before' "$J639_LOG") line with 6050 finished before"
j639 control "$C2" OLD_run.sh
check "control, moved: the j639/run.sh of $OLD cannot read the order file" "$(is "$(grep -c 'cannot read the order file' "$J639_LOG")" 1)" "$J639_STATE"
j639 moved "$C2" run.sh
check "moved: j639/run.sh reads its finished parts back and gives the route's total" "$(is "$(grep '^TOTAL' "$J639_LOG")" "$routeT")" "$J639_STATE"
mv "$C2/classes/runs/full/j639/c487_j639.jobs" "$C2/classes/runs/full/j639/c487_j639.jobs.route"
j639 moved_search "$C2" run.sh
parts=$(python3 - "$C2/classes/runs/full/j639/c487_j639.jobs" "$C2/classes/runs/full/j639/c487_j639.jobs.route" <<'PY'
import sys
def load(p):
    d = {}
    for l in open(p).read().split('\n')[:-1]:   # a line cut off by the stop has no newline and is left out
        t = l.split()
        if len(t) >= 6:
            d[t[0]] = t[:5] + t[6:]          # every field but the seconds
    return d
new, ref = load(sys.argv[1]), load(sys.argv[2])
same = sum(1 for k in new if k in ref and new[k] == ref[k])
print("%d %d %d" % (len(new), same, sum(int(v[2]) for v in new.values())))
PY
)
set -- $parts
check "moved: j639/run.sh without its job log searches, and its parts equal the route's lines but for the seconds" "$([ "${1:-0}" -gt 0 ] && [ "${1:-0}" = "${2:-x}" ] && echo ok || echo FAILED)" "$J639_STATE; ${1:-0} parts finished, ${2:-0} equal, ${3:-0} nodes"

wait $G1 $G2 $G3 $G4
normG() { grep -E '^(point|large/|small/)' | sed -E 's/ \([0-9.]+ s\)//g; s/ \| real [0-9.]+ s//'; }
normG < "$P/verus_ckern/runs/ipenum_stage7/group_all.log" > "$WORK/ref_group.norm"
for n in here copy moved; do
  normG < "$WORK/${n}_group.out" > "$WORK/${n}_group.norm"
  check "$n: group_all.sh on all 88 files against ../ipenum_stage7/group_all.log" "$(cmp -s "$WORK/ref_group.norm" "$WORK/${n}_group.norm" && echo ok || echo FAILED)" "$(grep -c . "$WORK/${n}_group.norm") lines"
done
normG < "$WORK/control_group.out" > "$WORK/control_group.norm"
bad=$(diff "$WORK/ref_group.norm" "$WORK/control_group.norm" | grep -c '^> large/')
other=$(diff "$WORK/ref_group.norm" "$WORK/control_group.norm" | grep '^>' | grep -vc '^> large/')
check "control, moved: the group_all.sh of $OLD fails on the 21 large classes only" "$([ "$bad" = 21 ] && [ "$other" = 0 ] && echo ok || echo FAILED)" "$bad large classes fail, $(grep -c 'exit 101' "$WORK/control_group.out") with exit 101, $other other lines differ"
echo "$pass of $total checks passed"
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
