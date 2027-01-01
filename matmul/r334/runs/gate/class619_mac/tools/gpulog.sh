#!/bin/bash
# gpulog.sh : one line a minute with the load of the GPU (ioreg, IOAccelerator, "Device Utilization %"), so that the
# GPU-hours of the rest of the raise of class 619 are measured and not estimated.  It ends when the file STOP exists
# in its folder or after 14 days.  Each line: date, time, device %, renderer %, tiler %.
G=$(cd "$(dirname "$0")/../../../.." && pwd)/runs/raise4/gpulog
end=$(( $(date +%s) + 14 * 86400 ))
while [ ! -e "$G/STOP" ] && [ "$(date +%s)" -lt "$end" ]; do
  u=$(ioreg -r -d 1 -w 0 -c IOAccelerator 2> /dev/null | grep -o -E '"(Device|Renderer|Tiler) Utilization %"=[0-9]+' | tr '\n' ' ')
  d=$(echo "$u" | sed -n -E 's/.*"Device Utilization %"=([0-9]+).*/\1/p')
  r=$(echo "$u" | sed -n -E 's/.*"Renderer Utilization %"=([0-9]+).*/\1/p')
  t=$(echo "$u" | sed -n -E 's/.*"Tiler Utilization %"=([0-9]+).*/\1/p')
  echo "$(date '+%F %T') ${d:--1} ${r:--1} ${t:--1}" >> "$G/gpu.log"
  sleep 60
done
echo "$(date '+%F %T') end" >> "$G/gpu.log"
