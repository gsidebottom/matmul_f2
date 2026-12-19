#!/bin/bash
# Pause the run of stage R6 with the signal STOP: the driver keeps its memory and loses no work; continue.sh ends the
# pause.  A pause does not outlive a restart of the machine.
set -u
. "$(dirname "$0")/ctl_lib.sh"
pid=$(driver_pid) || { echo "no run is going"; exit 1; }
kill -STOP "$pid" && echo "$(date '+%Y-%m-%d %H:%M:%S') paused process $pid (CPU time $(ps -o time= -p "$pid" | tr -d ' '))" | tee -a "$R/control.log"
