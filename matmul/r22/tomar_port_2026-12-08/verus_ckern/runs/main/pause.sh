#!/bin/bash
# Stage R5: pause the run.  The drivers stop where they are (the signal STOP) and keep their memory; no work is
# lost, and the cores are free in a second.  No copy of the queue starts a new box while the file PAUSE is there.
# continue.sh ends the pause.  A pause does not outlive a restart of the machine: then the boxes that ran start
# from their beginning (start.sh).
#   bash pause.sh
set -u
. "$(dirname "$0")/ctl_lib.sh"
touch "$OUT/PAUSE"
n=0
for pass in 1 2; do
  while read -r name dp tp rp; do
    [ -n "$name" ] || continue
    if ! is_driver "$dp"; then echo "$name: process $dp is not the driver; left alone"; continue; fi
    [ "$(ps -o state= -p "$dp" | cut -c1)" = "T" ] && continue
    kill -STOP "$dp" || continue
    echo "paused $(date +%s) $(now)" >> "$OUT/$name.pauses"
    echo "$name: paused (process $dp, CPU time $(ps -o time= -p "$dp" | tr -d ' '))"
    n=$((n + 1))
  done < <(running)
  # a box that started while the first pass ran
  [ "$pass" = 1 ] && sleep 1
done
echo "$(now) pause: $n drivers stopped" >> "$OUT/control.log"
echo "$n drivers paused; continue.sh ends the pause"
