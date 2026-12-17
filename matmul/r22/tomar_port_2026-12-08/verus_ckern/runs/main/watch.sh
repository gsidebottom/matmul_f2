#!/bin/bash
# Stage R5: wait until the run needs a look, then say why and end.  The run needs a look when a box ended without
# PROVED in its record, or when no copy of the queue runs and the run is not paused.
#   bash watch.sh [SECONDS]     the time between two looks (default 60)
set -u
. "$(dirname "$0")/ctl_lib.sh"
W=${1:-60}
while :; do
  for f in "$OUT"/box_*.log; do
    [ -f "$f" ] || continue
    if ! grep -q ': PROVED' "$f"; then
      echo "$(now) $(basename "$f" .log): its record does not say PROVED"
      tail -3 "$f"
      exit 1
    fi
  done
  if [ -z "$(copies)" ] && [ ! -e "$OUT/PAUSE" ]; then
    echo "$(now) no copy of the queue runs"
    bash "$R/status.sh"
    tail -4 "$OUT/summary.txt" 2>/dev/null
    exit 0
  fi
  sleep "$W"
done
