#!/bin/bash
# start_after_chain.sh: waits until the chain of runs after the search without the line cap (runs_after_nocap.sh, chain
# PID 14710: point, class raises, small cases) has written its exit line, then starts run.sh here.
# Greg, 2026-12-11 at about 06:55: "Yes, start it when the class run ends".
# It gives up after 20 hours, and it starts nothing if the chain is gone without its exit line.
# Start it with caffeinate -i, detached; it writes start_after_chain.log here.
# For a test: CHAIN_PID, CHAIN_LAUNCHES, RUN_SH and START_LOG replace the chain's PID, its launch record, run.sh and
# the log.
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
L=${CHAIN_LAUNCHES:-$P/runs_after_nocap.launches.txt}
CHAIN=${CHAIN_PID:-14710}
RUN=${RUN_SH:-$R/run.sh}
LOGF=${START_LOG:-$R/start_after_chain.log}
end=$(( $(date +%s) + 72000 ))
log() { echo "$(date '+%Y-%m-%d %H:%M:%S') $*" >> "$LOGF"; }
log "waiting for the exit line in $L (chain PID $CHAIN); own PID $$"
while :; do
  if grep -q '^exit' "$L"; then break; fi
  if ! kill -0 "$CHAIN" 2>/dev/null; then
    sleep 10
    if grep -q '^exit' "$L"; then break; fi
    log "the chain is gone without an exit line: run.sh NOT started"; exit 1
  fi
  if [ "$(date +%s)" -ge "$end" ]; then log "20 hours passed: run.sh NOT started"; exit 1; fi
  sleep 60
done
log "chain ended: $(grep '^exit' "$L" | tail -1)"
log "load: $(sysctl -n vm.loadavg); processes over 50% CPU:"
ps -Ao pid,%cpu,etime,comm -r | awk 'NR > 1 && $2 > 50' | head -10 >> "$LOGF"
log "starting $RUN"
"$RUN"
log "$RUN ended with exit $?"
