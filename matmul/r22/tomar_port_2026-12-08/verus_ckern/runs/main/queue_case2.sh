#!/bin/bash
# Stage R5: the 28 exact types of case II through the verified main search, each box with its own record (run.sh).
# With the box 13,22,22 of cases I and I', the 28 boxes hold every open type (main_v cover).
#   bash queue_case2.sh [TH] [SPLIT]      TH threads (default 7), SPLIT the depth of the jobs (default 7)
# Start the script two times, each with half of the threads of the machine: a box ends with a few long jobs on few
# threads, and then the other box keeps the cores busy.  Each copy takes the next box that has no record and that
# no other copy has taken (a folder LOCK_<box> marks a taken box).  A box whose record says PROVED is left out, so
# the script can start again after a stop; remove the LOCK folders of the stopped boxes first.
# M names the driver (default: the build in target/).  For a long run give a private copy of it, so that a new
# build cannot replace the binary in use.
set -u
R=$(cd "$(dirname "$0")" && pwd)
TH=${1:-7}
SP=${2:-7}
for bx in 18,0,4 17,2,3 17,1,4 17,0,5 16,6,0 16,5,1 16,4,2 16,3,3 16,2,4 16,1,5 16,0,6 15,7,0 15,6,1 15,5,2 15,4,3 \
    15,3,4 15,2,5 15,1,6 15,0,7 14,8,0 14,7,1 14,6,2 14,5,3 14,4,4 14,3,5 14,2,6 14,1,7 14,0,8; do
  name=box_$(echo "$bx" | tr , _)
  if grep -q ': PROVED' "$R/$name.log" 2>/dev/null; then
    echo "$name: already PROVED"
    continue
  fi
  mkdir "$R/LOCK_$name" 2>/dev/null || { echo "$name: taken by another copy"; continue; }
  bash "$R/run.sh" "$bx" "$TH" "$SP"
  rmdir "$R/LOCK_$name"
done
echo "QUEUE DONE $(date '+%Y-%m-%d %H:%M:%S')"
python3 "$R/summary.py" > "$R/summary.txt"
tail -3 "$R/summary.txt"
