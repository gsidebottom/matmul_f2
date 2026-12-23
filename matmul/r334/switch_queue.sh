#!/bin/bash
# switch_queue.sh R FROM TO THREADS "LIST": new tools for a queue of raise_queue.sh at the end of the running raise.
# R: this folder.  It waits for the end of the queue FROM (runs/raise4/FROM.pid); when that queue has ended by QSTOP
# before a class of LIST, it starts the queue TO with the classes of LIST from that class on.  In every other case (a
# raise that failed, a class that is not in LIST, no tools folder of TO, a log of TO that is there already) it starts
# nothing.  Its log: runs/raise4/switch_TO.log.
# Use: make runs/raise4/TO/tools (the files that raise_queue.sh copies, with tools.sha256), start this script
# detached, then touch runs/raise4/FROM/QSTOP.  A stop mark with no script waiting would leave the machine idle.
# (2026-12-23: q1 -> q2 with the same tools after class 679, q2 -> q3 with the faster search after class 659; the
# copies that ran are runs/raise4/switch_q.sh.)
R=${1:?}; FROM=${2:?}; TO=${3:?}; TH=${4:?}; LIST=${5:?}
Q=$R/runs/raise4; LOG=$Q/switch_$TO.log
P=$(head -1 "$Q/$FROM.pid")
echo "$(date '+%F %T') waiting for the end of the queue $FROM (pid $P); classes still to run: $LIST" >> "$LOG"
while kill -0 "$P" 2> /dev/null; do sleep 5; done
sleep 2
prev=$(tail -2 "$Q/$FROM/queue.log" | head -1); last=$(tail -1 "$Q/$FROM/queue.log")
case "$prev" in
  *"QSTOP: the queue ends before class "*) next=${prev##*before class };;
  *) echo "$(date '+%F %T') the queue $FROM did not end by QSTOP: nothing started | $prev | $last" >> "$LOG"; exit 1;;
esac
case "$last" in *"queue $FROM ends") ;; *) echo "$(date '+%F %T') no end line of the queue $FROM: nothing started | $last" >> "$LOG"; exit 1;; esac
rest=""; seen=0; for c in $LIST; do [ "$c" = "$next" ] && seen=1; [ $seen = 1 ] && rest="$rest $c"; done
[ -n "$rest" ] || { echo "$(date '+%F %T') class $next is not in the list: nothing started" >> "$LOG"; exit 1; }
[ -d "$Q/$TO/tools/lp" ] || { echo "$(date '+%F %T') no tools folder of the queue $TO: nothing started" >> "$LOG"; exit 1; }
[ -e "$Q/$TO/queue.log" ] && { echo "$(date '+%F %T') the queue $TO has a log already: nothing started" >> "$LOG"; exit 1; }
cd "$R" || exit 1
nohup bash "$R/raise_queue.sh" "$TO" "$TH" $rest > "$Q/$TO.out" 2>&1 &
echo $! > "$Q/$TO.pid"
echo "$(date '+%F %T') the queue $TO started (pid $!) with the classes$rest; tools: $(cat "$Q/$TO/MODE" 2> /dev/null)" >> "$LOG"
