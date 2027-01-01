#!/bin/bash
# watch.sh [HOURS]: watches the raise of class 619 (queue q7) and its end phase (endphase.sh, pid in run1/endphase.pid);
# ends at the first of: the queue ends, the end phase ends, a SAT line in completions.txt or open_leaves/decided.txt,
# open_decided.txt starting with SAT, or after HOURS (default 12); then prints what it saw.
Q=$(cd "$(dirname "$0")/../../../.." && pwd)/runs/raise4; D=$Q/c619_L24; E=$Q/q7end
QP=$(head -1 $Q/q7.pid); EP=$(cat $E/run1/endphase.pid); H=${1:-12}
echo "$(date '+%F %T') watching q7 pid $QP and the end phase pid $EP for $H h"
why="BOUND ($H h)"
for i in $(seq 1 $((H * 720))); do
  kill -0 $QP 2> /dev/null || { why="q7 ENDED"; break; }
  kill -0 $EP 2> /dev/null || { why="the end phase ENDED"; break; }
  awk '$1=="SAT"{f=1} END{exit !f}' $D/completions.txt 2> /dev/null && { why="a SAT LINE in completions.txt"; break; }
  awk '$1=="SAT"{f=1} END{exit !f}' $D/open_leaves/decided.txt 2> /dev/null && { why="a SAT LINE in open_leaves/decided.txt"; break; }
  grep -q '^SAT' $D/open_decided.txt 2> /dev/null && { why="open_decided.txt starts with SAT"; break; }
  sleep 5
done
echo "$(date '+%F %T') $why"
kill -0 $QP 2> /dev/null && echo "q7 runs" || echo "q7 has ended"
kill -0 $EP 2> /dev/null && echo "the end phase runs" || echo "the end phase has ended"
grep -E '^t=' $D/search.log | tail -1 | cut -c1-200
tail -1 $D/leafcheck.log | cut -c1-200
[ -s $D/result.txt ] && echo "result.txt: $(head -1 $D/result.txt | cut -c1-250)"
[ -s $D/open_decided.txt ] && echo "open_decided.txt: $(head -1 $D/open_decided.txt | cut -c1-250)"
tail -3 $D/open_leaves/endphase/endphase.log 2> /dev/null | cut -c1-200
tail -2 $D/open_leaves/mopup.log | cut -c1-160
