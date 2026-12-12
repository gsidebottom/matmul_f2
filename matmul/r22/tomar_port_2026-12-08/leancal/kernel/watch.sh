#!/bin/bash
# watch.sh LIMIT_GB LIMIT_S CMD..: run CMD, stop it (by its PID) when its resident memory passes LIMIT_GB or its time LIMIT_S;
# prints the peak resident memory seen (sampled every second)
lim_kb=$(($1 * 1024 * 1024)); lim_s=$2; shift 2
"$@" &
pid=$!
peak=0; t=0
while kill -0 $pid 2>/dev/null; do
  rss=$(ps -o rss= -p $(pgrep -P $pid -n 2>/dev/null || echo $pid) 2>/dev/null | tr -d ' ')
  for c in $(pgrep -P $pid) $(pgrep -P $(pgrep -P $pid | head -1) 2>/dev/null); do
    r=$(ps -o rss= -p $c 2>/dev/null | tr -d ' '); [ -n "$r" ] && [ "$r" -gt "${rss:-0}" ] && rss=$r
  done
  [ -n "$rss" ] && [ "$rss" -gt "$peak" ] && peak=$rss
  if [ "${rss:-0}" -gt $lim_kb ] || [ $t -ge $lim_s ]; then
    echo "watch: stopping at ${t} s, resident ${rss} kB"
    for c in $(pgrep -P $(pgrep -P $pid | head -1) 2>/dev/null) $(pgrep -P $pid); do kill $c 2>/dev/null; done; kill $pid 2>/dev/null
    break
  fi
  sleep 1; t=$((t + 1))
done
wait $pid 2>/dev/null; echo "watch: exit $? after about ${t} s, peak resident ${peak} kB"
