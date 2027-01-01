#!/bin/bash
# resume619.sh : the raise of class 619 (L = 24) goes on in the queue q7 with its frozen tools (q7/tools).  The first
# run of q7 (2026-12-25 22:56:42 to 2026-12-28 21:31:28) stopped cleanly at the time limit of run_plane4.sh (SECS,
# default 172800 s: after it no new job starts, the started jobs end, then the search stops; "DRAINED" in search.log):
# 22,950 of the 40,666 jobs done, 17,716 not started, no job lost.  This script starts the same queue again, which
# resumes the raise (run_plane4.sh skips the jobs of state.txt and keeps ip.txt and frontier3.txt), with the settings
# of the first run (LEVELS3=1, CTH=12, GPU=1, LEAFSECS=900, 12 search threads), no SPLIT (the job list stays as it
# is), and SECS=259200 (72 h, a hard limit at 3 SECS), so that the expected end comes before the next stop.
# result.txt goes to result.stop1.txt first: mopup_open.sh (WATCH=1) watches on only while result.txt is empty, and
# the end phase (q7end/run1/endphase.sh) waits on until the final result line comes.
set -u
R=$(cd "$(dirname "$0")/../../../.." && pwd); Q=$R/runs/raise4; D=$Q/c619_L24; F=$Q/q7; W=$Q/resume619
log() { echo "$(date '+%F %T') $*" | tee -a "$W/resume.log"; }
old=$(head -1 $Q/q7.pid)
kill -0 "$old" 2> /dev/null && { log "the queue q7 (pid $old) still runs: nothing done"; exit 1; }
ps -Ao command | grep -q -E '[c]619_L24/bin/(enum|leafcheck)' && { log "a search or checker of class 619 runs: nothing done"; exit 1; }
grep -q 'search stopped cleanly' $D/result.txt 2> /dev/null || { log "result.txt is not the clean stop: $(head -1 $D/result.txt 2> /dev/null | cut -c1-200)"; exit 1; }
tail -3 $D/search.log | grep -q '^DRAINED' || { log "search.log does not end with DRAINED: nothing done"; exit 1; }
grep -q '^FINAL' $D/leafcheck.out || { log "leafcheck did not end with a FINAL line: nothing done"; exit 1; }
[ "$(grep -c -v '^ABORT' $D/completions.txt)" = 0 ] || { log "completions.txt has a line that is not an ABORT line: nothing done"; exit 1; }
for f in STOP SPLITTING leaves.fifo search.pid leafcheck.pid; do [ -e "$D/$f" ] && { log "$D/$f exists: nothing done"; exit 1; }; done
( cd $F/tools && grep -v -E 'mopup_open.sh|oneleaf' ../tools.sha256 | shasum -a 256 -c --quiet - > /dev/null 2>&1 ) || { log "the frozen tools of q7 differ from tools.sha256: nothing done"; exit 1; }
nd=$(awk '{print $1}' $D/state.txt | sort -u | grep -c .); nj=$(grep -c . $D/frontier3.txt)
log "checks passed: $nd of $nj jobs in state.txt, $(grep -c . $D/completions.txt) ABORT lines, no other line; $(head -1 $D/result.txt | cut -c1-160)"
mv $D/result.txt $D/result.stop1.txt || exit 1
cp $Q/q7.pid $W/q7.run1.pid; cp $Q/q7.out $W/q7.run1.out; cp $F/c619_L24.out $W/c619_L24.run1.out
cd $R || exit 1
LEVELS3=1 CTH=12 GPU=1 LEAFSECS=900 SECS=259200 RQ_HERE=$R nohup bash $F/tools/raise_queue.sh q7 12 619 > $Q/q7.out 2>&1 &
echo $! > $Q/q7.pid
log "the queue q7 started again (pid $(cat $Q/q7.pid)): LEVELS3=1 CTH=12 GPU=1 LEAFSECS=900 SECS=259200, 12 search threads, no SPLIT"
for i in $(seq 1 60); do [ -s $D/search.pid ] && [ -s $D/leafcheck.pid ] && break; sleep 2; done
sleep 20
log "search pid $(cat $D/search.pid 2> /dev/null), leafcheck pid $(cat $D/leafcheck.pid 2> /dev/null)"
tail -3 $D/times.txt | cut -c1-200 | tee -a "$W/resume.log"
grep -E '^t=' $D/search.log | tail -1 | cut -c1-200 | tee -a "$W/resume.log"
tail -1 $D/leafcheck.log | cut -c1-200 | tee -a "$W/resume.log"
tail -2 $F/queue.log | cut -c1-200 | tee -a "$W/resume.log"
