#!/bin/bash
# End a pause of the run of stage R6 (the signal CONT).
set -u
. "$(dirname "$0")/ctl_lib.sh"
pid=$(driver_pid) || { echo "no run is going"; exit 1; }
kill -CONT "$pid" && echo "$(date '+%Y-%m-%d %H:%M:%S') continued process $pid" | tee -a "$R/control.log"
