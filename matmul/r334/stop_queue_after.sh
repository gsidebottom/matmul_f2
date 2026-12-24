#!/bin/bash
# stop_queue_after.sh RAISE4 NAME CLASS : sets the stop mark of the queue NAME of raise_queue.sh (RAISE4/NAME/QSTOP) as
# soon as the raise of CLASS has started, so that the queue ends after that raise and starts no further one.  It does
# nothing else; it ends without the mark when the queue is no longer running before that raise starts, or when the
# mark is there already.  Start it with nohup, from a copy outside the tools of a queue, e.g.
#   cp stop_queue_after.sh runs/raise4/stop_after.sh; nohup bash runs/raise4/stop_after.sh "$PWD/runs/raise4" q3 685 > /dev/null 2>&1 &
# RAISE4: the folder runs/raise4 (full path).  The pid of the queue is read from RAISE4/NAME.pid at every look, so a
# queue that was started again under the same name is followed.  Log: RAISE4/stop_after_NAME_CLASS.log.
set -u
Q=${1:?the folder runs/raise4}; N=${2:?name of the queue}; C=${3:?class}; LOG=$Q/stop_after_${N}_$C.log
echo "$(date '+%F %T') waiting for the start of class $C in the queue $N" >> "$LOG"
while :; do
  [ -e "$Q/$N/QSTOP" ] && { echo "$(date '+%F %T') the stop mark is there already; nothing done" >> "$LOG"; exit 0; }
  if grep -q " class $C L=[0-9]* start " "$Q/$N/queue.log" 2> /dev/null; then
    touch "$Q/$N/QSTOP"; echo "$(date '+%F %T') class $C has started: stop mark set, the queue $N ends after it" >> "$LOG"; exit 0
  fi
  kill -0 "$(head -1 "$Q/$N.pid" 2> /dev/null)" 2> /dev/null || { echo "$(date '+%F %T') the queue $N is not running; no mark set" >> "$LOG"; exit 1; }
  sleep ${STOPWAIT:-20}
done
