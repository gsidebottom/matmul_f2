#!/bin/bash
# Stage R5: end a pause (pause.sh).  The drivers go on from where they stopped.
#   bash continue.sh
set -u
. "$(dirname "$0")/ctl_lib.sh"
n=0
while read -r name dp tp rp; do
  [ -n "$name" ] || continue
  if ! is_driver "$dp"; then echo "$name: process $dp is not the driver; left alone"; continue; fi
  [ "$(ps -o state= -p "$dp" | cut -c1)" = "T" ] || continue
  kill -CONT "$dp" || continue
  echo "continued $(date +%s) $(now)" >> "$OUT/$name.pauses"
  echo "$name: continued (process $dp)"
  n=$((n + 1))
done < <(running)
rm -f "$OUT/PAUSE"
echo "$(now) continue: $n drivers continued" >> "$OUT/control.log"
echo "$n drivers continued"
