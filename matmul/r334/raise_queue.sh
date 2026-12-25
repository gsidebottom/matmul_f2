#!/bin/bash
# raise_queue.sh NAME THREADS CLASS... : class raises one after another (run_plane4.sh C L THREADS for each class of
# the list, L = 24 or the value of QL), from a frozen copy of the tools.
# The copy is runs/raise4/NAME/ (made at the first call with that name: run_plane4.sh, iptr.py, leafq.py, ip334,
# leafcheck, the three search programs of lp/ and exp/split_jobs.sh for SPLIT), so a later edit or build in this folder does not touch a queue that
# runs, and a second call with the same name goes on with the same tools.  This script too runs from its copy there.
# Each raise has its folder runs/raise4/c<C>_L<L> (run_plane4.sh resumes a raise that was stopped), and
# runs/raise4/NAME/queue.log gets a line at the start and at the end of each.
# To stop: touch runs/raise4/NAME/QSTOP (no further raise starts; the running one goes on), and for a clean stop of
# the running raise touch STOP in its folder.  The environment of run_plane4.sh passes through (CTH, GPU, LEAFSECS, ..).
set -u
N=${1:?name of the queue}; TH=${2:?threads}; shift 2
if [ -z "${RQ_HERE:-}" ]; then
  HERE=$(cd "$(dirname "$0")" && pwd); F=$HERE/runs/raise4/$N
  if [ ! -d "$F/tools" ]; then
    mkdir -p "$F/tools/lp" || exit 2
    cp "$HERE"/run_plane4.sh "$HERE"/iptr.py "$HERE"/leafq.py "$HERE"/ip334 "$HERE"/leafcheck "$0" "$F/tools/" || exit 2
    cp "$HERE"/lp/lineenum9vrf "$HERE"/lp/lineenum9m4f "$HERE"/lp/lineenum9vrf4 "$F/tools/lp/" || exit 2
    mkdir -p "$F/tools/exp" && cp "$HERE"/exp/split_jobs.sh "$F/tools/exp/" || exit 2
    # (shasum is a Perl script that a Linux system may not have; sha256sum writes the same lines)
    ( cd "$F/tools" && if command -v shasum > /dev/null; then shasum -a 256 run_plane4.sh iptr.py leafq.py ip334 leafcheck lp/* exp/*; else sha256sum run_plane4.sh iptr.py leafq.py ip334 leafcheck lp/* exp/*; fi ) > "$F/tools.sha256"
  fi
  RQ_HERE=$HERE exec bash "$F/tools/$(basename "$0")" "$N" "$TH" "$@"
fi
HERE=$RQ_HERE; F=$HERE/runs/raise4/$N; L=${QL:-24}
for C in "$@"; do
  [ -e "$F/QSTOP" ] && { echo "$(date '+%F %T') QSTOP: the queue ends before class $C" >> "$F/queue.log"; break; }
  D=$HERE/runs/raise4/c${C}_L$L; mkdir -p "$D/bin" || exit 2
  echo "$(date '+%F %T') class $C L=$L start ($TH threads)" >> "$F/queue.log"
  RP4_HERE=$F/tools RP4_DIR=$D bash "$F/tools/run_plane4.sh" "$C" "$L" "$TH" > "$F/c${C}_L$L.out" 2>&1; rc=$?
  echo "$(date '+%F %T') class $C L=$L end rc $rc: $(cut -c1-300 "$D/result.txt" 2> /dev/null)" >> "$F/queue.log"
  # a raise that was stopped (rc 3) or failed: the queue stops, so that the cause is seen before more hours are spent
  [ $rc -eq 0 ] || { echo "$(date '+%F %T') the queue stops after class $C (rc $rc)" >> "$F/queue.log"; break; }
done
echo "$(date '+%F %T') queue $N ends" >> "$F/queue.log"
