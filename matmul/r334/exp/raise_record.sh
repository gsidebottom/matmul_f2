#!/bin/bash
# raise_record.sh QUEUEFOLDER : the record of the finished raises of a queue of raise_queue.sh, from each raise's folder
F=${1:?queue folder}; RUNS=$(dirname "$F")
echo "# The plane raises of <3,3,4> at L = 24 by raise_queue.sh (queue $(basename "$F")): one after another, each run_plane4.sh C 24"
echo "# with the search on 12 threads, leafcheck on up to 6 threads and the GPU, from a frozen copy of the tools (their"
echo "# SHA-256 below).  For each finished raise: the lines of its times.txt, the counts line of leafcheck, the result"
echo "# line, and a check of state.txt (every job once; the sums; the three largest jobs with the seconds of the thread"
echo "# that began the job)."
echo "#"
echo "# the tools:"; awk '{print "#   " $1 "  " $2}' "$F/tools.sha256"
grep ' end rc ' "$F/queue.log" | while read -r d t cls C rest; do
  D=$RUNS/c${C}_L24
  # a raise that did not end with rc 0 (stopped or failed) has only its line of the queue log here
  case "$rest" in *"end rc 0:"*) ;; *) echo; echo "== class $C: not finished in this queue ($d $t: $(echo "$rest" | cut -c1-70))"; continue;; esac
  echo; echo "== class $C"
  sed 's/^/  /' "$D/times.txt"
  echo "  leafcheck: $(head -1 "$D/leafcheck.out")"
  echo "  result: $(cat "$D/result.txt")"
  nj=$(grep -c . "$D/frontier3.txt"); nu=$(awk '{print $1}' "$D/state.txt" | sort -n | uniq | grep -c .)
  awk -v nj="$nj" -v nu="$nu" '{n+=$2; l+=$3} END{printf "  state.txt: %d lines for %d jobs, %d different jobs; %.0f nodes, %d leaves\n", NR, nj, nu, n, l}' "$D/state.txt"
  sort -k2,2 -n -r "$D/state.txt" | head -3 | awk '{printf "  job %d: %.0f nodes, %d leaves, %.0f s\n", $1, $2, $3, $4}'
  echo "  completions.txt: $(grep -c . "$D/completions.txt") lines"
done
