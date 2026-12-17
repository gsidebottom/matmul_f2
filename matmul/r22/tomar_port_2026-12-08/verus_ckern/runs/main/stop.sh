#!/bin/bash
# Stage R5: stop the run for good (to restart the machine, for example).  The copies of the queue and the drivers
# end.  The boxes with a record that says PROVED keep it.  A box that ran job by job (run.sh with the file DRIVER)
# keeps its checkpoint, and the next start.sh takes its refuted jobs from it; a box that ran as one call starts
# from its beginning.  To free the cores for a while, use pause.sh: it loses nothing.
#   bash stop.sh
set -u
. "$(dirname "$0")/ctl_lib.sh"
touch "$OUT/PAUSE"
gone() {   # wait until the process $1 has ended, at most $2 seconds
  local k=0
  while kill -0 "$1" 2>/dev/null; do k=$((k + 1)); [ "$k" -gt $(($2 * 5)) ] && return 1; sleep 0.2; done
  return 0
}
for qp in $(copies); do
  kill -TERM "$qp" && echo "copy $qp of the queue: stopped"
  gone "$qp" 5 || echo "copy $qp of the queue still runs"
done
while read -r name dp tp rp; do
  [ -n "$name" ] || continue
  used="elapsed $(ps -o etime= -p "$dp" 2>/dev/null | tr -d ' '), CPU time $(ps -o time= -p "$dp" 2>/dev/null | tr -d ' ')"
  if is_driver "$dp"; then
    kill -TERM "$dp"
    kill -CONT "$dp" 2>/dev/null     # a paused driver takes the signal when it continues
    if ! gone "$dp" 20; then kill -KILL "$dp"; gone "$dp" 5; fi
    # run.sh writes the times of the stopped process and ends
    if is_script "$rp" run.sh; then gone "$rp" 20 || kill -TERM "$rp"; fi
    if [ -f "$OUT/$name.ck" ]; then
      what="it starts again from its checkpoint ($(grep -c '^J ' "$OUT/$name.ck") lines of refuted jobs)"
    else
      what="its work is lost, it starts from its beginning"
    fi
    echo "$name: stopped (process $dp; $used); $what"
    echo "$(now) stop: $name stopped; $used; $what" >> "$OUT/control.log"
  else
    echo "$name: process $dp is not the driver; left alone"
  fi
  rm -f "$OUT/$name.pid" "$OUT/$name.raw" "$OUT/$name.time" "$OUT/$name.tm" "$OUT/$name.pauses" "$OUT/$name.ck.progress"
  rm -rf "$OUT/LOCK_$name"
done < <(running)
# what a copy left when it ended between two boxes
for f in "$OUT"/queue.*.run; do
  [ -f "$f" ] || continue
  read -r qp qst < "$f"
  if kill -0 "$qp" 2>/dev/null && [ "$(pstart "$qp")" = "$qst" ]; then continue; fi
  rm -f "$f"
done
for d in "$OUT"/LOCK_box_*; do
  [ -d "$d" ] || continue
  read -r op ost < "$d/owner" 2>/dev/null || { rm -rf "$d"; continue; }
  if kill -0 "$op" 2>/dev/null && [ "$(pstart "$op")" = "$ost" ]; then continue; fi
  rm -rf "$d"
done
rm -f "$OUT/PAUSE"
echo "$(now) stop: done" >> "$OUT/control.log"
echo "stopped; start.sh starts the boxes without a record again"
