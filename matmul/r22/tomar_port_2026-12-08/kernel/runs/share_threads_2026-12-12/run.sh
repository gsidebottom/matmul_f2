#!/bin/bash
# run.sh: the test, the regate and the timing of ckern when its threads take the instances one at a time
# (2026-12-12).  Before, a free thread took the next 64, so a file of at most 64 instances ran on one thread.
#   ckern_bin       ../../ckern.rs after the change
#   ckern_prev_bin  ckern.rs of commit 2cb9670 (64 at a time; sources.sha256 has both sources)
# Every run is timed by /usr/bin/time -l.  Usage: PARTS=TABC ./run.sh > run.out 2>&1
#  T. the 22 tests of ../scheme_print_2026-12-12 (run_tests.sh there), the new binary on 14 threads: the node files
#     must equal those of the tests there (2 threads), with as many SCHEME lines, and check_scheme_lines.py must
#     accept every scheme printed.
#  A. the four families of ckern's gate on 10 threads, new and prev in 3 rounds (new first in rounds 1 and 3, prev
#     first in round 2): the node files must equal those of the 2026-12-09 gate.
#  B. the three families of leancal's gate on one thread: the node files must equal those that leancal keeps;
#     class460_20k in 3 rounds, new and prev.
#  C. the 22 files of solutions over the node limit of the route, on 14 threads one after another, as the route
#     runs them (classes/run_classes.sh, run_small_classes.sh): the node files must equal those of
#     ../scheme_print_2026-12-12 (one thread), and the lines "instances" and "nodes" those of the full run.  Then
#     prev and new again on c420 and e321, as an A/B on the same day.
# load.log samples the load every 30 s, with the three busiest processes that are not ckern.
R=$(cd "$(dirname "$0")" && pwd)
cd "$R" || exit 1
P=$(cd "$R/../../.." && pwd)
SP=$R/../scheme_print_2026-12-12
S=${GATE_DIR:-/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar}
K=$S/kernel
LC=$P/leancal
C=${CLONE:-$HOME/projects/rank333-f2}/data/checks/controls
PARTS=${PARTS:-TABC}
TMP=${TMPDIR:-/tmp}/ckern_share_$$
mkdir -p "$TMP"
echo "start $(date '+%Y-%m-%d %H:%M:%S')"
( while kill -0 $$ 2>/dev/null; do
    echo "$(date +%H:%M:%S) load $(uptime | sed 's/.*averages: //') | $(ps -Ao pcpu,comm -r | grep -v ckern | sed -n '2,4p' | awk '{printf "%s %s; ", $1, $2}')"
    sleep 30
  done ) > load.log 2>&1 &
LP=$!
trap 'kill $LP 2>/dev/null' EXIT

tm() {  # the times and counts of /usr/bin/time -l in a log
  awk '$2 == "real" { r = $1; u = $3; s = $5 } /instructions retired/ { i = $1 } /cycles elapsed/ { c = $1 }
       END { printf "real %s user %s sys %s instructions %s cycles %s", r, u, s, i, c }' "$1"
}

# T. the tests
ft() {  # ft NAME INSTFILE [ckern options]
  local name=$1 inst=$2
  shift 2
  rm -f "T_$name.schemes"
  CKERN_THREADS=14 timeout 120 /usr/bin/time -l ./ckern_bin "$@" --maxnodes 100000000 --nodes-out "T_$name.nodes" \
      --schemes-out "T_$name.schemes" "$inst" > "T_$name.log" 2>&1
  local en=$? same=DIFFERENT chk=none
  cmp -s "T_$name.nodes" "$SP/$name.new.nodes" && same=equal
  [ -s "T_$name.schemes" ] && chk=$(python3 -I "$SP/check_scheme_lines.py" "T_$name.schemes" "$inst" | tail -1)
  echo "T $name: exit $en; node file as in the test before: $same; SCHEME lines $(grep -c '^SCHEME' "T_$name.log")" \
       "(before $(grep -c '^SCHEME' "$SP/$name.new.log")); gate lines ok $(grep -c '^gate.*: ok' "T_$name.log");" \
       "check of the text: $chk"
}
if [[ $PARTS == *T* ]]; then
  ft lader "$C/lader.a"
  ft lader_e0 "$C/lader.a" --E 0
  for k in 0 1 2 3 4 5 6 7 8 9 10 11; do
    ft pos$k "$C/pos$k.a" --target "$C/pos$k.t"
  done
  ft la_r23 "$SP/la_r23.txt"
  ft la_drop22 "$SP/la_drop22.txt"
  ft la_e1_r22 "$SP/la_e1_r22.txt" --E 1
  ft la_e1_r22_reps "$SP/la_e1_r22_reps.txt" --E 1
  ft la_e12_r21 "$SP/la_e12_r21.txt" --E 1,2
  ft la_e124_r20 "$SP/la_e124_r20.txt" --E 1,2,4
fi

# A. the families of ckern's gate
fa() {  # fa ROUND new|prev NAME FILE [ckern options]
  local r=$1 v=$2 name=$3 f=$4 b=./ckern_bin same=DIFFERENT
  shift 4
  [ "$v" = prev ] && b=./ckern_prev_bin
  CKERN_THREADS=10 /usr/bin/time -l $b "$@" --nodes-out "$TMP/A_$name.$v.nodes" "$f" > "A_$name.$v.r$r.log" 2>&1
  cmp -s "$TMP/A_$name.$v.nodes" "$K/g_$name.ck" && same=equal
  echo "A r$r $v $name: node file of the 2026-12-09 gate $same; $(grep -c '^SCHEME' "A_$name.$v.r$r.log") SCHEME lines;" \
       "$(tm "A_$name.$v.r$r.log")"
}
fa4() {  # fa4 ROUND new|prev
  fa $1 $2 class485_line "$K/c485_50k.txt" --E 20,10
  fa $1 $2 cap436_hard "$S/leafreasons/c436/leaves_two_jobs.txt" --E 1,34,80 --maxnodes 300000
  fa $1 $2 point "$S/point/point_leaves_30k.txt" --E 1
  fa $1 $2 full_tensor "$S/admis/strata_head_30k.txt"
}
if [[ $PARTS == *A* ]]; then
  fa4 1 new; fa4 1 prev
  fa4 2 prev; fa4 2 new
  fa4 3 new; fa4 3 prev
fi

# B. the families of leancal's gate (one thread, as there)
fb() {  # fb ROUND new|prev NAME REF [ckern options] INSTANCES; REF is a node file or the sha256 file of one
  local r=$1 v=$2 name=$3 ref=$4 b=./ckern_bin same=DIFFERENT
  shift 4
  [ "$v" = prev ] && b=./ckern_prev_bin
  CKERN_THREADS=1 /usr/bin/time -l $b "$@" --nodes-out "$TMP/B_$name.$v.nodes" > "B_$name.$v.r$r.log" 2>&1
  case $ref in
    *.sha256) [ "$(shasum -a 256 < "$TMP/B_$name.$v.nodes" | awk '{print $1}')" = "$(awk '{print $1}' "$ref")" ] && same=equal;;
    *) cmp -s "$TMP/B_$name.$v.nodes" "$ref" && same=equal;;
  esac
  echo "B r$r $v $name: node file kept by leancal $same; $(tm "B_$name.$v.r$r.log")"
}
if [[ $PARTS == *B* ]]; then
  T460=$LC/inputs/q460.t
  fb 1 new class460_20k "$LC/runs/gate/class460_20k.ckern.nodes" --target "$T460" "$LC/inputs/q460_20k.a"
  fb 1 prev class460_20k "$LC/runs/gate/class460_20k.ckern.nodes" --target "$T460" "$LC/inputs/q460_20k.a"
  fb 2 prev class460_20k "$LC/runs/gate/class460_20k.ckern.nodes" --target "$T460" "$LC/inputs/q460_20k.a"
  fb 2 new class460_20k "$LC/runs/gate/class460_20k.ckern.nodes" --target "$T460" "$LC/inputs/q460_20k.a"
  fb 3 new class460_20k "$LC/runs/gate/class460_20k.ckern.nodes" --target "$T460" "$LC/inputs/q460_20k.a"
  fb 3 prev class460_20k "$LC/runs/gate/class460_20k.ckern.nodes" --target "$T460" "$LC/inputs/q460_20k.a"
  fb 1 new full_tensor_3k "$LC/runs/gate/full_tensor_3k.ckern.nodes" "$LC/inputs/ts3k.txt"
  zstd -q -dc "$LC/inputs/q460.a.zst" > "$TMP/q460.a"
  fb 1 new class460_all "$LC/runs/gate/class460_all.nodes.sha256" --target "$T460" "$TMP/q460.a"
fi

# C. the hard files of the route, one after another on 14 threads
fc() {  # fc LOGNAME BIN NAME FILE E REF
  local lg=$1 b=$2 name=$3 f=$4 e=$5 ref=$6 same=DIFFERENT
  rm -f "$lg.nodes"
  : > "$lg.schemes"
  CKERN_THREADS=14 /usr/bin/time -l $b --E "$e" --maxnodes 2000000000 --schemes-out "$lg.schemes" --nodes-out "$lg.nodes" \
      "$f" < /dev/null > "$lg.log" 2>&1
  cmp -s "$lg.nodes" "$SP/C_$name.new.nodes" && same=equal
  local want got
  want="$(grep '^instances' "$ref" | sed 's/;.*//') $(grep '^nodes' "$ref")"
  got="$(grep '^instances' "$lg.log" | sed 's/;.*//') $(grep '^nodes' "$lg.log")"
  [ "$got" = "$want" ] && got="as the full run" || got="DIFFERENT from the full run ($got)"
  echo "C $lg: $got; node file as with one thread: $same; $(grep -c '^SCHEME' "$lg.log") SCHEME lines; $(tm "$lg.log");" \
       "full run: $(awk '$2 == "real" { printf "real %s user %s", $1, $3 }' "$ref")"
}
if [[ $PARTS == *C* ]]; then
  while read name f e ref; do
    fc "C_$name" ./ckern_bin "$name" "$f" "$e" "$ref"
  done < "$SP/C_files.txt"
  for name in c420 e321; do
    line=$(grep "^$name " "$SP/C_files.txt")
    set -- $line
    fc "C2_$name.prev" ./ckern_prev_bin "$1" "$2" "$3" "$4"
    fc "C2_$name.new" ./ckern_bin "$1" "$2" "$3" "$4"
  done
fi
kill $LP
rm -rf "$TMP"
echo "end $(date '+%Y-%m-%d %H:%M:%S')"
