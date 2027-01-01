#!/bin/bash
# stop619.sh : stop the Mac's raise of class 619 (queue q7) with its helpers, on Greg's word of 2027-01-01
# ("let's stop the run as we found out that our result is not new").  Order: the waiting end phase, the leaf script
# and its one-leaf search, then the search and the leaf checker at the same moment, so that the frozen run script
# and the queue write their own last lines (times.txt with the CPU time, result.txt, queue.log) and end by themselves.
# Every pid is checked against its command before a signal goes out.  Nothing is deleted.
set -u
R=$(cd "$(dirname "$0")/../../../.." && pwd); Q=$R/runs/raise4; D=$Q/c619_L24
K=$R/runs/scratch_keep_2027-01-01/stop619
EP=17404; MP=28130; QP=50092; RP=50101; LP=50128; TP=50129; SP=50131; GP=80222
chk() { ps -o command= -p "$1" 2> /dev/null | grep -q -- "$2" || { echo "pid $1 is not $2: nothing stopped"; exit 1; }; }
chk $EP 'q7end/run1/endphase.sh'; chk $MP 'q7/mop/mopup_open.sh'; chk $QP 'q7/tools/raise_queue.sh q7'
chk $RP 'q7/tools/run_plane4.sh 619'; chk $LP 'c619_L24/bin/leafcheck'; chk $TP 'timeout 777600'; chk $SP 'c619_L24/bin/enum'
ek=$(pgrep -P $EP | tr '\n' ' '); mk=$(pgrep -P $MP | tr '\n' ' ')
for k in $mk; do chk "$k" 'q7/mop/oneleaf'; done
{
  echo "== before the stop: $(date '+%F %T')"
  ps -o pid,ppid,pgid,stat,nice,etime,time,rss,command -p $EP,$MP,$QP,$RP,$LP,$TP,$SP,$GP$(for k in $mk; do printf ',%s' "$k"; done) | cut -c1-210
  echo "-- search.log, last progress line"; grep -E '^t=' "$D/search.log" | tail -1
  echo "-- leafcheck.log, last line"; tail -1 "$D/leafcheck.log"
  echo "-- state.txt: $(grep -c . "$D/state.txt") lines; frontier3.txt: $(grep -c . "$D/frontier3.txt") jobs"
  echo "-- completions.txt: SAT $(grep -c '^SAT' "$D/completions.txt"), ABORT lines $(grep -c '^ABORT' "$D/completions.txt"), distinct $(grep '^ABORT' "$D/completions.txt" | sort -u | grep -c .)"
  echo "-- decided.txt: $(grep -c . "$D/open_leaves/decided.txt") lines, UNSAT $(grep -c '^UNSAT' "$D/open_leaves/decided.txt"), SAT $(grep -c '^SAT' "$D/open_leaves/decided.txt")"
  echo "-- mopup.log, last lines"; tail -2 "$D/open_leaves/mopup.log"
  echo "-- gpu.log: $(grep -c . "$Q/gpulog/gpu.log") lines; last: $(tail -1 "$Q/gpulog/gpu.log")"
} > "$K/before_stop.txt" 2>&1
t0=$(date '+%F %T')
# 1. the end phase, which only waits
kill $EP; for k in $ek; do kill "$k" 2> /dev/null; done
# 2. the leaf script, then its one-leaf search (the order of endphase.sh, so that no "no verdict" line is written)
kill $MP; sleep 1; for k in $mk; do kill "$k" 2> /dev/null; done
# 3. the search (its time-limit process and the program) and the leaf checker at the same moment
t1=$(date '+%F %T'); kill $TP $SP $LP
n=0; while { kill -0 $RP 2> /dev/null || kill -0 $QP 2> /dev/null; } && [ $n -lt 40 ]; do sleep 1; n=$((n + 1)); done
sleep 2
{
  echo "== the stop: end phase and leaf script from $t0, the search and the leaf checker at $t1 (SIGTERM)"
  echo "== after the stop: $(date '+%F %T') (the run script and the queue ended by themselves after $n s)"
  for p in $EP $MP $QP $RP $LP $TP $SP $ek $mk; do kill -0 "$p" 2> /dev/null && echo "pid $p STILL ALIVE: $(ps -o command= -p "$p" | cut -c1-120)"; done
  echo "-- processes left with the run's names (none expected but the GPU logger)"
  ps -Ao pid,ppid,stat,etime,time,command | grep -E 'raise4|bin/enum|leafcheck|oneleaf|mopup|endphase|run_plane4|raise_queue' | grep -v -E 'grep -E|stop619' | cut -c1-200
  echo "-- times.txt, last 3 lines"; tail -3 "$D/times.txt" | cut -c1-400
  echo "-- result.txt"; cat "$D/result.txt" 2>&1
  echo "-- q7 queue.log, last 3 lines"; tail -3 "$Q/q7/queue.log"
  echo "-- state.txt: $(grep -c . "$D/state.txt") lines; last line: $(tail -1 "$D/state.txt" | cut -c1-120)"
  echo "-- files left: $(ls "$D" | grep -c .) in the folder; leaves.fifo: $(ls "$D/leaves.fifo" 2>&1 | sed "s#$D/##")"
} > "$K/after_stop.txt" 2>&1
cat "$K/after_stop.txt"
