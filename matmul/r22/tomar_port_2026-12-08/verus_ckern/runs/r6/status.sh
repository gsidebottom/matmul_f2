#!/bin/bash
# The state of the run of stage R6: the process, the record, and the last lines of the output.
set -u
. "$(dirname "$0")/ctl_lib.sh"
REC=${REC:-$R/record.txt}
date '+%Y-%m-%d %H:%M:%S'
if pid=$(driver_pid); then
  st=$(ps -o state= -p "$pid" | cut -c1)
  echo "process $pid $( [ "$st" = T ] && echo PAUSED || echo runs ); elapsed $(ps -o etime= -p "$pid" | tr -d ' '); CPU time $(ps -o time= -p "$pid" | tr -d ' '); memory $(ps -o rss= -p "$pid" | awk '{printf "%.1f GB", $1 / 1048576}')"
else
  echo "no run is going"
fi
if [ -f "$REC" ]; then
  ns=$(grep -c '^step ' "$REC"); nb=$(grep -c '^box ' "$REC")
  echo "record: $ns of $(tr ',' '\n' < "${STEPS:-$R/steps_full.txt}" | grep -c .) steps of the ladder, $nb of $(tr ';' '\n' < "$R/boxes_29.txt" | grep -c .) boxes; last: $(grep -E '^(step|box) ' "$REC" | tail -1 | cut -c1-60)"
fi
o=$(ls -t "$R"/run_*.out 2>/dev/null | head -1)
[ -n "$o" ] && { echo "output $(basename "$o"), last lines:"; tail -3 "$o" | cut -c1-240; }
exit 0
