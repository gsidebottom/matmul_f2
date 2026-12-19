#!/bin/bash
# Stop the run of stage R6 (the signal TERM, after a CONT for a paused driver).  The record keeps the finished steps
# and boxes: start.sh starts again from them, and loses only the step or box in progress.
set -u
. "$(dirname "$0")/ctl_lib.sh"
pid=$(driver_pid) || { echo "no run is going"; exit 1; }
kill -CONT "$pid" 2>/dev/null
kill -TERM "$pid" && echo "$(date '+%Y-%m-%d %H:%M:%S') stopped process $pid" | tee -a "$R/control.log"
for _ in 1 2 3 4 5 6 7 8 9 10; do kill -0 "$pid" 2>/dev/null || break; sleep 1; done
kill -0 "$pid" 2>/dev/null && echo "process $pid still runs"
exit 0
