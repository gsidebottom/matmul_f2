#!/bin/bash
# start_points_after.sh R334 FROM TO THREADS "PLANES" [POINTS] : when the queue FROM of raise_queue.sh has ended (at its
# stop mark, or at the end of its list), start the queue TO of the point searches at L = 26 (default POINTS: 707 708)
# with the planes of the list taken at 25.  Detached (nohup), from a copy outside the tools of a queue.
#   R334    this folder (full path); FROM, TO: names of queues in R334/runs/raise4; THREADS: search threads
#   PLANES  the classes whose raise to 25 the point searches assume, comma-separated, as ASSUME of run_plane4.sh takes
#           them (the transpose class of each is added there)
# It starts the point searches only when
#   - FROM's queue.log ends with the line of the stop mark, or with "queue FROM ends" after a raise that ended with
#     rc 0 (the queue did not end by a failure), and
#   - every class of PLANES has a result.  A class is taken as raised when the first line of
#     runs/raise4/c<C>_L24/result.txt says "RAISED to 25", or says "OPEN" (leaves over the time limit) and the file
#     open_decided.txt in that folder (written when those leaves are decided apart, see exp/oneleaf.rs) begins with
#     UNSAT, or the class is named in the environment variable RAISED_BEFORE (comma-separated: raises with records
#     elsewhere, such as plane 658).  A class that is OPEN without that file is taken too, with a line in the log:
#     the result of the point searches then holds only when those leaves have no completion.  A class with any other
#     result, or without one, stops this script: nothing is started.
# PTGAUGE=1 in the environment: the point searches run leafcheck --gauge (GAUGE=1 of run_plane4.sh; the premise at
# L = 26 is Tomar's raise of both points to 26).  Default: without.
# The point searches: QL=26 GPU=0 ASSUME=PLANES raise_queue.sh TO THREADS POINTS (the GPU kernel of leafcheck is for
# quotients by planes; run_plane4.sh sets the LP modes of a point IP).  If R334/runs/raise4/TO/tools exists, the
# queue takes those tools; otherwise raise_queue.sh copies the tools of R334 at that moment.
# WAITSTART=1 in the environment: first wait until the queue FROM has started (its pid file exists): for a queue that
# start_queue_after.sh starts later.
# Log: R334/runs/raise4/start_points_after.log.  DRYRUN=1 in the environment: all checks, the command only printed.
set -u
R=${1:?the folder r334}; FROM=${2:?queue to wait for}; TO=${3:?queue to start}; TH=${4:?threads}; A=${5:?planes}; PTS=${6:-707 708}
Q=$R/runs/raise4; LOG=$Q/start_points_after.log
say() { echo "$(date '+%F %T') $*" >> "$LOG"; }
say "waiting for the end of the queue $FROM (then: the queue $TO, points $PTS at L = 26, planes $A; raised before: ${RAISED_BEFORE:-none})"
t0=$(date +%s)
if [ "${WAITSTART:-0}" = 1 ]; then
  while [ ! -s "$Q/$FROM.pid" ]; do
    [ $(( $(date +%s) - t0 )) -gt ${MAXWAIT:-691200} ] && { say "the queue $FROM did not start; nothing started"; exit 1; }
    sleep ${POLL:-20}
  done
  say "the queue $FROM has started (pid $(head -1 "$Q/$FROM.pid"))"
fi
while kill -0 "$(head -1 "$Q/$FROM.pid" 2> /dev/null)" 2> /dev/null; do
  [ $(( $(date +%s) - t0 )) -gt ${MAXWAIT:-691200} ] && { say "waited too long; nothing started"; exit 1; }
  sleep ${POLL:-20}
done
sleep ${SETTLE:-5}
last=$(tail -1 "$Q/$FROM/queue.log" 2> /dev/null)
prev=$(tail -2 "$Q/$FROM/queue.log" 2> /dev/null | head -1)
case "$last" in
  *"QSTOP: the queue ends before class"*) ;;
  *"queue $FROM ends") case "$prev" in *" end rc 0: "*) ;; *) say "the queue $FROM ended after a failure (line before the last: $(echo "$prev" | cut -c1-160)); nothing started"; exit 1;; esac ;;
  *) say "the queue $FROM did not end at its stop mark or at the end of its list (last line: $(echo "$last" | cut -c1-160)); nothing started"; exit 1;;
esac
[ -e "$Q/$TO" ] && [ -e "$Q/$TO/queue.log" ] && { say "the queue $TO has a log already; nothing started"; exit 1; }
open=""
for C in $(echo "$A" | tr ',' ' '); do
  case ",${RAISED_BEFORE:-}," in *",$C,"*) continue;; esac
  f=$Q/c${C}_L24/result.txt; r=$(head -1 "$f" 2> /dev/null)
  case "$r" in
    "c$C L=24 RAISED to 25"*) ;;
    "c$C L=24 OPEN"*) if head -1 "$Q/c${C}_L24/open_decided.txt" 2> /dev/null | grep -q '^UNSAT'; then :; else open="$open $C"; fi ;;
    *) say "class $C is not raised (result: $(echo "$r" | cut -c1-120)); nothing started"; exit 1;;
  esac
done
[ -n "$open" ] && say "WARNING: leaves over the time limit are not decided yet in the raises of:$open; the point searches start, and their result holds only when those leaves have no completion"
say "$([ -n "$open" ] && echo "the other planes of the list are raised" || echo "all planes of the list are raised"); starting the queue $TO ($([ -d "$Q/$TO/tools" ] && echo "tools of $Q/$TO/tools" || echo "tools copied from $R now"))"
GA=0; [ "${PTGAUGE:-0}" = 1 ] && GA=1
if [ "${DRYRUN:-0}" = 1 ]; then say "DRYRUN: cd $R && QL=26 GPU=0 GAUGE=$GA ASSUME=$A nohup bash raise_queue.sh $TO $TH $PTS"; exit 0; fi
cd "$R" || { say "no folder $R"; exit 1; }
QL=26 GPU=0 GAUGE=$GA ASSUME=$A nohup bash "$R/raise_queue.sh" "$TO" "$TH" $PTS > "$Q/$TO.out" 2>&1 &
echo $! > "$Q/$TO.pid"
say "the queue $TO started (pid $!)"
