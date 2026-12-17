#!/bin/bash
# Stage R5: start the queue of the 28 types of case II (queue_case2.sh), apart from the terminal, under caffeinate
# (the machine does not sleep) and at the low priority nice 10 (other work on the machine goes first).
#   bash start.sh [COPIES] [TH] [SPLIT]     COPIES of the queue (default 2), each with TH threads (default 7) and
#                                           the jobs at depth SPLIT (default 7)
# The copies use a private copy of the driver, target/main_v_run_<first digits of its sha256>, so that a new build
# cannot replace the binary in use.  The file DRIVER names it: run.sh then proves a box job by job with a
# checkpoint, and a box that was stopped starts again from its checkpoint.  Each copy writes
# queue_<date>_<time>_<i>.out.
# The run can start again at any time: a box with a record that says PROVED is left out.  More copies can be
# added while others run.  See pause.sh, continue.sh, stop.sh and status.sh.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
export OUT=${OUT:-$R}
N=${1:-2}
TH=${2:-7}
SP=${3:-7}
B=${B:-$P/verus_ckern/target/release/examples/main_v}
[ -x "$B" ] || { echo "no driver: cargo build --release --features wide --example main_v"; exit 1; }
h=$(shasum -a 256 "$B" | cut -c1-12)
export M=$P/verus_ckern/target/main_v_run_$h
[ -x "$M" ] || cp "$B" "$M"
echo "main_v_run_$h" > "$OUT/DRIVER.tmp" && mv "$OUT/DRIVER.tmp" "$OUT/DRIVER"
[ -n "${BOXES:-}" ] && export BOXES
[ -n "${CKFLUSH:-}" ] && export CKFLUSH
if [ -e "$OUT/PAUSE" ]; then echo "the run is paused (the file PAUSE): continue.sh first"; exit 1; fi
for i in $(seq "$N"); do
  log="$OUT/queue_$(date '+%m%d_%H%M%S')_$i.out"
  ( nohup caffeinate -i nice -n 10 bash "$R/queue_case2.sh" "$TH" "$SP" > "$log" 2>&1 & )
  echo "copy $i started: $(basename "$log")"
  sleep 1
done
