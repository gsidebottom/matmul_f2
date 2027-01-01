#!/bin/bash
# launch.sh: starts endphase.sh for the raise of class 619 at L = 24 (queue q7) detached, at normal priority (a job
# started with & in zsh runs at nice 5), from frozen copies of the scripts and programs in run1/ (a script that runs
# must not change).  endphase.sh waits for the final result line of the raise and the end of its leaf checker, then
# stops mopup_open.sh (pid 28130) and decides the leaves over the time limit without a verdict: 16 at a time with
# leafcheck on one thread and the GPU, limit 5,400 s a leaf; the leaves over that limit with exp/oneleaf on 14 threads.
set -u
E=$(cd "$(dirname "$0")" && pwd)
D=$(cd "$(dirname "$0")/../../../.." && pwd)/runs/raise4/c619_L24
MP=28130
F=$E/run1
[ -e "$F" ] && { echo "$F exists: one run only"; exit 1; }
a=$(ps -o args= -p $MP 2> /dev/null)
case "$a" in *mopup_open.sh*"$D"*) ;; *) echo "pid $MP is not mopup_open.sh of $D: $a"; exit 1;; esac
mkdir -p "$F" && cp "$E/endphase.sh" "$E/endphase_leaf.sh" "$E/leafcheck" "$E/oneleaf" "$F/" || exit 1
( cd "$F" && shasum -a 256 endphase.sh endphase_leaf.sh leafcheck oneleaf ) > "$F/tools.sha256"
echo "$(date '+%F %T') launch.sh: endphase.sh for $D, class 619, mopup_open.sh $MP, 16 leaves at a time, limit 5400 s, exp/oneleaf on 14 threads" > "$F/LAUNCH"
RAW=1 NT=14 POLL=60 nohup bash "$F/endphase.sh" "$D" 619 $MP 16 5400 > "$F/endphase.out" 2>&1 < /dev/null &
echo $! > "$F/endphase.pid"
echo "started endphase.sh, pid $(cat "$F/endphase.pid")"
