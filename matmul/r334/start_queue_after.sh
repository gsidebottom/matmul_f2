#!/bin/bash
# start_queue_after.sh R334 FROM TO THREADS CLASS... : when the queue FROM of raise_queue.sh has ended (however it
# ended), start the queue TO with the classes of the list: raise_queue.sh TO THREADS CLASS..., with the environment of
# this call (QL, CTH, GAUGE, GPU, ..).  Detached (nohup), from a copy outside the tools of a queue.  Nothing starts
# when the file R334/runs/raise4/TO.hold exists or the queue TO has a log already.  If R334/runs/raise4/TO/tools
# exists, the queue takes those tools; otherwise raise_queue.sh copies the tools of R334 at that moment.
# Log: R334/runs/raise4/start_queue_after_TO.log.  DRYRUN=1: the command only printed.
set -u
R=${1:?the folder r334}; FROM=${2:?queue to wait for}; TO=${3:?queue to start}; TH=${4:?threads}; shift 4
[ $# -ge 1 ] || { echo "no classes" >&2; exit 2; }
Q=$R/runs/raise4; LOG=$Q/start_queue_after_$TO.log
say() { echo "$(date '+%F %T') $*" >> "$LOG"; }
say "waiting for the end of the queue $FROM (then: the queue $TO with the classes $*; CTH=${CTH:-default} GAUGE=${GAUGE:-default} QL=${QL:-24})"
t0=$(date +%s)
while kill -0 "$(head -1 "$Q/$FROM.pid" 2> /dev/null)" 2> /dev/null; do
  [ $(( $(date +%s) - t0 )) -gt ${MAXWAIT:-691200} ] && { say "waited too long; nothing started"; exit 1; }
  sleep ${POLL:-20}
done
sleep ${SETTLE:-5}
say "the queue $FROM has ended: $(tail -1 "$Q/$FROM/queue.log" 2> /dev/null | cut -c1-160)"
[ -e "$Q/$TO.hold" ] && { say "the file $TO.hold exists; nothing started"; exit 1; }
[ -e "$Q/$TO/queue.log" ] && { say "the queue $TO has a log already; nothing started"; exit 1; }
say "starting the queue $TO ($([ -d "$Q/$TO/tools" ] && echo "tools of $Q/$TO/tools" || echo "tools copied from $R now"))"
if [ "${DRYRUN:-0}" = 1 ]; then say "DRYRUN: cd $R && nohup bash raise_queue.sh $TO $TH $*"; exit 0; fi
cd "$R" || { say "no folder $R"; exit 1; }
nohup bash "$R/raise_queue.sh" "$TO" "$TH" "$@" > "$Q/$TO.out" 2>&1 &
echo $! > "$Q/$TO.pid"
say "the queue $TO started (pid $!)"
