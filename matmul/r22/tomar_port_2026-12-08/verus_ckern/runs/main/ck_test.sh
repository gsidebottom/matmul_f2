#!/bin/bash
# Stage R5: tests of the checkpoint of a box (main_v box ... --ck FILE, src/box_run.rs) on the box 12,22,22
# (case I: 626 jobs at depth 4).  DRIVER: the main_v binary; ROOT: the folder of the port.
# A: no stop.  B: stopped by TERM and started again.  C: stopped two times by KILL, with a torn line.
# D: the checkpoint of another box.  E: a job in two lines.  F: a line that lists every job.
#   bash ck_test.sh DRIVER ROOT DIR > ck_test.txt      DIR: a new, empty folder
set -u
M=$1; P=$2; T=$3
[ -d "$T" ] && [ -z "$(ls -A "$T")" ] || { echo "the folder must be there and empty"; exit 1; }
# REF: the counts of the record of case I.  The search with the two-row bound (2026-12-18) visits 4551745 nodes, and
# its test gives REF with that number.
REF=${REF:-"nodes 6975195 leaves 20880 check value a9f3f102d933ed9d; 20880 refuted, 0 SATISFIABLE, 0 over the node limit; 248948 kernel nodes"}
fail=0
check() { if eval "$2"; then echo "PASS $1"; else echo "FAIL $1"; fail=1; fi; }
counts_ok() { grep -q "$REF" "$1"; }
jl() { local c; c=$(grep -c '^J ' "$1" 2>/dev/null); echo "${c:-0}"; }
# start the box in the background on the checkpoint $1, output $2; wait until the checkpoint has $3 lines of jobs more
start_wait() {
  local base; base=$(jl "$1")
  "$M" box "$P" 12 22 22 --threads 6 --split 4 --ck "$1" --flush 2 > "$2" 2>&1 &
  pid=$!
  local k=0
  while [ "$(jl "$1")" -lt $((base + $3)) ]; do k=$((k + 1)); [ "$k" -gt 600 ] && return 1; kill -0 $pid 2>/dev/null || return 1; sleep 1; done
  return 0
}
run_end() { "$M" box "$P" 12 22 22 --threads 6 --split 4 --ck "$1" --flush 2 > "$2" 2>&1; }

echo "== A: one process, no stop"
run_end $T/a.ck $T/a.out; rc=$?
check "A1 PROVED, with the counts of the record of case I" '[ $rc = 0 ] && grep -q "): PROVED: " $T/a.out && counts_ok $T/a.out'
check "A2 the checkpoint of a box proved in one process is removed" '[ ! -e $T/a.ck ] && [ ! -e $T/a.ck.progress ]'

echo "== B: stopped by the signal TERM, then started again"
start_wait $T/b.ck $T/b1.out 5; w=$?
cat $T/b.ck.progress 2>/dev/null
kill -TERM $pid; wait $pid 2>/dev/null
check "B1 the stopped process left a checkpoint with lines of refuted jobs" '[ $w = 0 ] && [ "$(jl $T/b.ck)" -ge 5 ] && ! grep -q "PROVED" $T/b1.out'
run_end $T/b.ck $T/b2.out; rc=$?
grep -h 'job by job' $T/b2.out
tail -1 $T/b2.out | cut -c1-150
check "B2 PROVED WITH A CHECKPOINT, with the counts of the record of case I" '[ $rc = 0 ] && grep -q "): PROVED WITH A CHECKPOINT: " $T/b2.out && counts_ok $T/b2.out'
check "B3 the checkpoint stays, in its short form: one line of jobs for each of the two processes" '[ "$(jl $T/b.ck)" -eq 2 ] && [ "$(grep -c "^P " $T/b.ck)" -eq 2 ]'
echo "the checkpoint: $(wc -c < $T/b.ck) bytes"; cut -c1-150 $T/b.ck

echo "== C: stopped two times by the signal KILL, a torn line at the end, then to the end"
start_wait $T/c.ck $T/c1.out 3; kill -KILL $pid; wait $pid 2>/dev/null
start_wait $T/c.ck $T/c2.out 3; kill -KILL $pid; wait $pid 2>/dev/null
printf 'J 600-625 | 1 2 3 4 5 6 7 00' >> $T/c.ck
run_end $T/c.ck $T/c3.out; rc=$?
grep -h 'job by job' $T/c2.out $T/c3.out
check "C1 PROVED WITH A CHECKPOINT from two earlier processes, with the counts of the record" '[ $rc = 0 ] && grep -q "record of 2 earlier processes" $T/c3.out && counts_ok $T/c3.out'
check "C2 the torn line is not in the checkpoint" '! grep -q "J 600-625 | 1 2 3" $T/c.ck && [ "$(grep -c "^P " $T/c.ck)" -eq 3 ]'

echo "== D: a checkpoint of another box is left out"
cp $T/b.ck $T/d.ck
"$M" box "$P" 11 22 22 --threads 6 --split 4 --ck $T/d.ck --flush 2 > $T/d.out 2>&1; rc=$?
grep -h '^checkpoint' $T/d.out | cut -c1-150
check "D1 the file is put aside and the box is PROVED with no job from it" '[ $rc = 0 ] && [ -e $T/d.ck.other ] && grep -q "): PROVED: " $T/d.out && grep -q "; 0 come from the record of 0 earlier" $T/d.out'

echo "== E: a job in two lines: the file is left out"
head -3 $T/b.ck > $T/e.ck; sed -n 3p $T/b.ck >> $T/e.ck
run_end $T/e.ck $T/e.out; rc=$?
grep -h '^checkpoint' $T/e.out | cut -c1-150
check "E1 the file is put aside and the box is PROVED with no job from it" '[ $rc = 0 ] && [ -e $T/e.ck.other ] && grep -q "): PROVED: " $T/e.out && counts_ok $T/e.out'

echo "== F: the driver trusts a checkpoint: a line that lists every job"
head -2 $T/b.ck > $T/f.ck; echo "J 0-625 | 1 2 3 4 5 6 7 00000000000000ff | 1.0 1.0 ;" >> $T/f.ck
run_end $T/f.ck $T/f.out; rc=$?
tail -1 $T/f.out | cut -c1-150
check "F1 the record says PROVED WITH A CHECKPOINT for all 626 jobs, and never PROVED alone" '[ $rc = 0 ] && grep -q "): PROVED WITH A CHECKPOINT: 626 of 626 jobs" $T/f.out && ! grep -q "): PROVED: " $T/f.out'
[ "$fail" = 0 ] && echo "ALL PASSED" || echo "SOME FAILED"
