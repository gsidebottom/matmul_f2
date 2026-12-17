#!/bin/bash
# Stage R5: the state of the run of the 28 types of case II.
#   bash status.sh
set -u
. "$(dirname "$0")/ctl_lib.sh"
ALL="18,0,4 17,2,3 17,1,4 17,0,5 16,6,0 16,5,1 16,4,2 16,3,3 16,2,4 16,1,5 16,0,6 15,7,0 15,6,1 15,5,2 15,4,3 \
15,3,4 15,2,5 15,1,6 15,0,7 14,8,0 14,7,1 14,6,2 14,5,3 14,4,4 14,3,5 14,2,6 14,1,7 14,0,8"
BOXES=${BOXES:-$ALL}
echo "$(now)"
np=0; nt=0; todo=""
for bx in $BOXES; do
  nt=$((nt + 1))
  name=box_$(echo "$bx" | tr , _)
  if grep -q ': PROVED' "$OUT/$name.log" 2>/dev/null; then
    np=$((np + 1))
  elif [ ! -f "$OUT/$name.pid" ]; then
    if [ -f "$OUT/$name.ck" ]; then todo="$todo $bx(checkpoint)"; else todo="$todo $bx"; fi
  fi
done
echo "PROVED: $np of $nt boxes of the list"
[ -e "$OUT/PAUSE" ] && echo "the run is PAUSED (continue.sh ends the pause)"
nr=0
while read -r name dp tp rp; do
  [ -n "$name" ] || continue
  nr=$((nr + 1))
  if is_driver "$dp"; then
    st=$(ps -o state= -p "$dp" | cut -c1)
    [ "$st" = "T" ] && st="paused" || st="runs"
    echo "$name: $st; process $dp; since $(head -1 "$OUT/$name.tm" 2>/dev/null | sed -E 's/^.*start ([0-9-]+ [0-9:]+).*$/\1/'); elapsed $(ps -o etime= -p "$dp" | tr -d ' '); CPU time $(ps -o time= -p "$dp" | tr -d ' '); memory $(ps -o rss= -p "$dp" | awk '{printf "%.1f GB", $1 / 1048576}')"
    if [ -f "$OUT/$name.ck.progress" ]; then
      echo "    $(cat "$OUT/$name.ck.progress")"
    elif [ -f "$OUT/$name.ck" ]; then
      echo "    job by job with a checkpoint; no progress line yet"
    else
      echo "    one call: a stop loses the work of this box"
    fi
  else
    echo "$name: its process $dp has ended, and its files are left (stop.sh removes them)"
  fi
done < <(running)
[ "$nr" = 0 ] && echo "no box runs"
echo "copies of the queue that run: $(copies | wc -l | tr -d ' ')"
echo "boxes that wait:${todo:- none}"
# the CPU time of the boxes of the list in times.txt: every process of a box counts
for bx in $BOXES; do echo "box_$(echo "$bx" | tr , _)"; done > "$OUT/.status_names"
awk 'NR == FNR {want[$1] = 1; next}
  /: start / {n = $1; sub(":", "", n)}
  $1 == "real" && (n in want) {s += $4 + $6; w += $2; c[n] = 1}
  END {for (k in c) m++; printf "CPU time of the %d boxes of the list with a time record: %.1f hours (the real times of their processes add to %.1f hours)\n", m, s / 3600, w / 3600}' "$OUT/.status_names" "$OUT/times.txt" 2>/dev/null
rm -f "$OUT/.status_names"
