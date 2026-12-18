#!/bin/bash
# Stage R5: a test of the scripts that control the run (start.sh, pause.sh, continue.sh, stop.sh, status.sh, the
# locks of queue_case2.sh and the checkpoints of run.sh), on two boxes of about a minute, 12,22,22 (case I) and
# 12,21,22, four threads each, and on two boxes of a few seconds.
#   bash ctl_test.sh DIR > ctl_test.txt      DIR: a new, empty folder for the records of the test
# A: a pause stops the two drivers (their CPU time stands still), continue.sh ends it, and the counts of case I
#    are those of the committed record.
# B: stop.sh ends the drivers; each stopped box keeps its checkpoint; a new start proves the boxes WITH A
#    CHECKPOINT, case I with the counts of the committed record; a start when all are PROVED runs no box.
# C: the lock of a copy that no longer runs is taken over.
# D: without the file DRIVER a box is one call, with no checkpoint.
# E (with B2, a second build of the driver): a stopped box goes on with the driver of its checkpoint after DRIVER
#    names the second build, and a new box runs with the second build.
#   B=FIRST B2=SECOND bash ctl_test.sh DIR      B: the build of parts A to E (start.sh's default without it)
# REF: the counts of case I with the build B (the default is the record of the build before the two-row bound).
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
T=${1:?a new, empty folder for the records of the test}
[ -d "$T" ] && [ -z "$(ls -A "$T")" ] || { echo "the folder must be there and empty"; exit 1; }
export OUT=$T
export BOXES="12,22,22 12,21,22"
export CKFLUSH=2
REF=${REF:-"nodes 6975195 leaves 20880 check value a9f3f102d933ed9d; 20880 refuted, 0 SATISFIABLE, 0 over the node limit; 248948 kernel nodes"}
fail=0
check() { if eval "$2"; then echo "PASS $1"; else echo "FAIL $1"; fail=1; fi; }
wait_for() { local k=0; while ! eval "$1"; do k=$((k + 1)); [ "$k" -gt "$2" ] && return 1; sleep 1; done; return 0; }
drivers() { cat "$T"/box_*.pid 2>/dev/null | awk '{print $1}'; }
cpu() { ps -o time= -p "$1" | tr -d ' '; }
jl() { local c; c=$(grep -c '^J ' "$1" 2>/dev/null); echo "${c:-0}"; }
two_run='[ "$(ls "$T"/box_*.pid 2>/dev/null | wc -l)" -eq 2 ]'
two_search='[ "$(jl "$T/box_12_22_22.ck")" -ge 2 ] && [ "$(jl "$T/box_12_21_22.ck")" -ge 2 ]'
both_proved='grep -q ": PROVED" "$T/box_12_22_22.log" 2>/dev/null && grep -q ": PROVED" "$T/box_12_21_22.log" 2>/dev/null'
no_copy='! ls "$T"/queue.*.run > /dev/null 2>&1'

echo "== A: pause and continue"
bash "$R/start.sh" 2 4 4
wait_for "$two_run" 60; wait_for "$two_search" 600
bash "$R/pause.sh"
sleep 2
d=$(drivers)
c1=""; for p in $d; do c1="$c1 $(cpu "$p")"; done
sleep 8
c2=""; st=""; for p in $d; do c2="$c2 $(cpu "$p")"; st="$st$(ps -o state= -p "$p" | cut -c1)"; done
check "A1 the two drivers are stopped" '[ "$st" = "TT" ]'
check "A2 their CPU time stands still for 8 s:$c1" '[ -n "$c1" ] && [ "$c1" = "$c2" ]'
bash "$R/status.sh"
bash "$R/continue.sh"
sleep 3
c3=""; for p in $d; do c3="$c3 $(cpu "$p")"; done
check "A3 their CPU time moves after continue.sh" '[ "$c3" != "$c2" ]'
wait_for "$both_proved" 1800
check "A4 the two boxes are PROVED after the pause, each in one process" 'grep -q "): PROVED: " "$T/box_12_22_22.log" && grep -q "): PROVED: " "$T/box_12_21_22.log"'
check "A5 the counts of 12,22,22 are those of the committed record" 'grep -q "$REF" "$T/box_12_22_22.log" && grep -q "$REF" "$R/box_12_22_22.log"'
check "A6 the times of the two boxes name the pause" '[ "$(grep -c ": paused 1 times" "$T/times.txt")" -eq 2 ]'
wait_for "$no_copy" 120
check "A7 the two copies of the queue have ended" "$no_copy"
check "A8 a box proved in one process leaves no checkpoint" '[ -z "$(ls "$T"/box_*.ck* 2>/dev/null)" ]'

echo "== B: stop, and start again from the checkpoints"
rm -f "$T"/box_*.log
bash "$R/start.sh" 2 4 4
wait_for "$two_run" 60; wait_for "$two_search" 600
d=$(drivers)
bash "$R/stop.sh"
alive=0; for p in $d; do kill -0 "$p" 2>/dev/null && alive=1; done
check "B1 no driver runs after stop.sh" '[ -n "$d" ] && [ "$alive" = 0 ]'
check "B2 no lock, no process file and no flag file are left" '[ -z "$(ls -d "$T"/LOCK_* "$T"/box_*.pid "$T"/box_*.raw "$T"/queue.*.run "$T"/PAUSE 2>/dev/null)" ]'
check "B3 each stopped box has a checkpoint with refuted jobs, and no record that says PROVED" '[ "$(jl "$T/box_12_22_22.ck")" -ge 2 ] && [ "$(jl "$T/box_12_21_22.ck")" -ge 2 ] && ! grep -q ": PROVED" "$T"/box_12_2*.log 2>/dev/null'
check "B4 the times name the two stopped processes" '[ "$(grep -c "the box starts again from its checkpoint" "$T/times.txt")" -eq 2 ]'
bash "$R/status.sh"
bash "$R/start.sh" 2 4 4
wait_for "$both_proved" 1800
check "B5 the two boxes are PROVED WITH A CHECKPOINT after the new start" 'grep -q "): PROVED WITH A CHECKPOINT: " "$T/box_12_22_22.log" && grep -q "): PROVED WITH A CHECKPOINT: " "$T/box_12_21_22.log"'
check "B6 the counts of 12,22,22 are those of the committed record" 'grep -q "$REF" "$T/box_12_22_22.log"'
check "B7 the checkpoints stay as records, with two processes each" '[ "$(grep -c "^P " "$T/box_12_22_22.ck")" -eq 2 ] && [ "$(grep -c "^P " "$T/box_12_21_22.ck")" -eq 2 ] && [ "$(jl "$T/box_12_22_22.ck")" -eq 2 ]'
wait_for "$no_copy" 120
bash "$R/start.sh" 1 4 4
sleep 3
wait_for "$no_copy" 120
last=$(ls -t "$T"/queue_*.out | head -1)
check "B8 a start when all boxes are PROVED runs no box" 'grep -q "QUEUE DONE" "$last" && ! grep -q "^box_.*: start " "$last"'
check "B9 no copy took the lock of a copy that runs" '! grep -q "taken over" "$T"/queue_*.out'

echo "== C: the lock of a copy that no longer runs"
mkdir "$T/LOCK_box_11_22_22"
echo "99999 Thu Jan 1 00:00:00 1970" > "$T/LOCK_box_11_22_22/owner"
BOXES="11,22,22" bash "$R/start.sh" 1 8 4
wait_for 'grep -q ": PROVED" "$T/box_11_22_22.log" 2>/dev/null' 900
wait_for "$no_copy" 120
last=$(ls -t "$T"/queue_*.out | head -1)
check "C1 the lock is taken over and the box is PROVED" 'grep -q "taken over" "$last" && grep -q ": PROVED" "$T/box_11_22_22.log"'
check "C2 no lock is left" '[ -z "$(ls -d "$T"/LOCK_* 2>/dev/null)" ]'

echo "== D: without the file DRIVER a box is one call"
rm -f "$T/DRIVER"
BOXES="11,21,22" M="$P/verus_ckern/target/release/examples/main_v" bash "$R/queue_case2.sh" 8 4 > "$T/queue_one_call.out" 2>&1
check "D1 the box is PROVED, and no checkpoint was written" 'grep -q "): PROVED: " "$T/box_11_21_22.log" && ! grep -q "job by job" "$T/box_11_21_22.log" && [ ! -e "$T/box_11_21_22.ck" ]'

echo "== E: a stopped box goes on with the driver of its checkpoint"
if [ -n "${B2:-}" ] && [ -x "$B2" ]; then
  rm -f "$T"/box_12_22_22.* "$T"/box_12_21_22.*
  BOXES="12,22,22" bash "$R/start.sh" 1 4 4
  wait_for '[ "$(ls "$T"/box_*.pid 2>/dev/null | wc -l)" -eq 1 ]' 60; wait_for '[ "$(jl "$T/box_12_22_22.ck")" -ge 2 ]' 600
  bash "$R/stop.sh"
  da=$(cat "$T/DRIVER")
  check "E1 the stopped box names the driver of its checkpoint, $da" '[ "$(cat "$T/box_12_22_22.driver" 2>/dev/null)" = "$da" ]'
  B="$B2" BOXES="12,22,22 12,21,22" bash "$R/start.sh" 1 4 4
  db=$(cat "$T/DRIVER")
  wait_for "$both_proved" 1800
  wait_for "$no_copy" 120
  check "E2 DRIVER names the second build, $db" '[ "$db" != "$da" ]'
  check "E3 the stopped box went on with the driver of its checkpoint" 'grep "^box_12_22_22: start " "$T/times.txt" | tail -1 | grep -q "driver $da, from its checkpoint"'
  check "E4 the new box ran with the second build" 'grep "^box_12_21_22: start " "$T/times.txt" | tail -1 | grep -q "driver $db"'
  check "E5 the stopped box is PROVED WITH A CHECKPOINT, with the counts REF of the first build" 'grep -q "): PROVED WITH A CHECKPOINT: " "$T/box_12_22_22.log" && grep -q "$REF" "$T/box_12_22_22.log"'
  check "E6 its checkpoint was not left out" '[ ! -e "$T/box_12_22_22.ck.other" ] && ! grep -q "checkpoint: the file is left out" "$T/box_12_22_22.log"'
  check "E7 the name of the driver stays with the checkpoint; a box proved in one process leaves none" '[ "$(cat "$T/box_12_22_22.driver")" = "$da" ] && [ ! -e "$T/box_12_21_22.driver" ]'
else
  echo "no second build (B2): E is left out"
fi

echo "== the control log of the test"
cat "$T/control.log"
echo "== the times of the test"
grep -E 'start |^real|paused|checkpoint|DONE' "$T/times.txt"
echo "== the checkpoint of 12,22,22 after phase B"
cut -c1-160 "$T/box_12_22_22.ck"
[ "$fail" = 0 ] && echo "ALL PASSED" || echo "SOME FAILED"
