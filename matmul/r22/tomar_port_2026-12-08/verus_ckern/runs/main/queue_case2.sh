#!/bin/bash
# Stage R5: the 28 exact types of case II through the verified main search, each box with its own record (run.sh).
# With the box 13,22,22 of cases I and I', the 28 boxes hold every open type (main_v cover).
#   bash queue_case2.sh [TH] [SPLIT]      TH threads (default 7), SPLIT the depth of the jobs (default 7)
# start.sh starts copies of this script (two by default, each with half of the threads of the machine: a box ends
# with a few long jobs on few threads, and then the other box keeps the cores busy).  Each copy takes the next box
# that has no record and that no other copy has taken.  A folder LOCK_<box> marks a taken box; its file owner names
# the copy.  A box whose record says PROVED is left out, and the lock of a copy that no longer runs is taken over,
# so the queue can start again after a stop or after a restart of the machine.  A box that was stopped starts from
# its beginning: the proof of a box is one verified call.
# While the file PAUSE is there (pause.sh), no copy starts a new box.
# M names the driver (start.sh gives a private copy, so that a new build cannot replace the binary in use).
# BOXES and OUT replace the list of boxes and the folder of the records (the test of the scripts uses them).
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
OUT=${OUT:-$R}
export OUT
TH=${1:-7}
SP=${2:-7}
export M=${M:-$P/verus_ckern/target/release/examples/main_v}
BOXES=${BOXES:-"18,0,4 17,2,3 17,1,4 17,0,5 16,6,0 16,5,1 16,4,2 16,3,3 16,2,4 16,1,5 16,0,6 15,7,0 15,6,1 15,5,2 15,4,3 \
15,3,4 15,2,5 15,1,6 15,0,7 14,8,0 14,7,1 14,6,2 14,5,3 14,4,4 14,3,5 14,2,6 14,1,7 14,0,8"}
[ -x "$M" ] || { echo "no driver at $(basename "$M")"; exit 1; }
# the start time of a process, with single spaces (ps pads it): with the process number it names one process
pstart() { ps -o lstart= -p "$1" 2>/dev/null | awk '{$1 = $1; print}'; }
me="$$ $(pstart $$)"
echo "$me" > "$OUT/queue.$$.run"
echo "queue copy $$: start $(date '+%Y-%m-%d %H:%M:%S'), $TH threads, jobs at depth $SP, driver $(basename "$M") sha256 $(shasum -a 256 "$M" | cut -c1-16)"

take() {   # take the box $1 for this copy; 1 when a copy that runs has it
  local d="$OUT/LOCK_$1" op ost
  if mkdir "$d" 2>/dev/null; then echo "$me" > "$d/owner"; return 0; fi
  read -r op ost < "$d/owner" 2>/dev/null || return 1
  if [ -n "$op" ] && kill -0 "$op" 2>/dev/null && [ "$(pstart "$op")" = "$ost" ]; then return 1; fi
  # a second test, apart from the first: no driver of this box may run
  if [ -f "$OUT/$1.pid" ]; then
    read -r dp _ < "$OUT/$1.pid"
    case "$(ps -o comm= -p "${dp:-0}" 2>/dev/null)" in *main_v*) return 1;; esac
  fi
  # the copy that took it no longer runs
  mv "$d" "$d.stale.$$" 2>/dev/null || return 1
  rm -rf "$d.stale.$$"
  mkdir "$d" 2>/dev/null || return 1
  echo "$me" > "$d/owner"
  echo "$1: the lock of a copy that no longer runs is taken over"
  return 0
}

tried=" "
while :; do
  ran=0
  for bx in $BOXES; do
    name=box_$(echo "$bx" | tr , _)
    case "$tried" in *" $name "*) continue;; esac
    if grep -q ': PROVED' "$OUT/$name.log" 2>/dev/null; then continue; fi
    while [ -e "$OUT/PAUSE" ]; do sleep 5; done
    take "$name" || continue
    # the other copy can have proved the box between the look and the lock
    if grep -q ': PROVED' "$OUT/$name.log" 2>/dev/null; then rm -rf "$OUT/LOCK_$name"; continue; fi
    [ -x "$M" ] || { echo "the driver is gone: $(basename "$M")"; rm -rf "$OUT/LOCK_$name" "$OUT/queue.$$.run"; exit 1; }
    tried="$tried$name "
    ran=1
    echo "$name: start $(date '+%Y-%m-%d %H:%M:%S')"
    bash "$R/run.sh" "$bx" "$TH" "$SP"
    rm -rf "$OUT/LOCK_$name"
  done
  # another pass finds a box whose copy was stopped meanwhile; each copy tries a box one time
  [ "$ran" = 0 ] && break
done
left=0
for bx in $BOXES; do
  grep -q ': PROVED' "$OUT/box_$(echo "$bx" | tr , _).log" 2>/dev/null || left=$((left + 1))
done
echo "QUEUE DONE $(date '+%Y-%m-%d %H:%M:%S'): copy $$ ends; $left boxes of the list have no record that says PROVED (the boxes of another copy that runs are among them)"
python3 "$R/summary.py" "$OUT" > "$OUT/summary.txt"
tail -3 "$OUT/summary.txt"
rm -f "$OUT/queue.$$.run"
