#!/bin/bash
# regate_ab.sh: the new ipenum (ipenum_bin here, with the scheme print) against the binary built from ipenum.rs
# before the print (ipenum_old_bin), on parts of the runs of the classes and the point, with the flags of
# ../../run_classes.sh, ../../run_small_classes.sh and ../../../point/run_point_complete.sh.  compare_jobs.py then
# compares each job line with the line of the same job in the job log of the full run.  The new binary writes the
# schemes it finds to schemes_found.txt, which must stay empty.
#   c460   class 460 in full: 3,201 jobs, 2,037,189 solutions (his number), all refuted inside
#   c420   class 420, jobs 6756 to 6758: 3 of their solutions pass the node limit and go to the hard file
#   e159   the small class e159 in full: 113 jobs, 986 solutions, 1 over the node limit
#   point  the point, jobs 0 to 99: 10,553 solutions
# Timing: class 460 runs new, old, new, old; the others once each.  THREADS threads (default 10).  Each run writes
# its job log (*.jobs), its hard file (*.hard), and its output with the lines of /usr/bin/time -l (*.log).
# Beside a timed run of other work:  THREADS=4 taskpolicy -b ./regate_ab.sh  (then on the 4 efficiency cores only).
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
IN=$P/inputs/e1g/ip
SM=$P/inputs/small_classes/ip
NEW=$R/ipenum_bin
TH=${THREADS:-10}
OLD=$R/ipenum_old_bin
C460="$IN/hcap/run/c460/ipns --order $IN/hcap/run/c460/o_tighta --split 6 --complete --E 161,68,10 --maxnodes 1000000"
C420="$IN/hcap/run/c420/ipns --order $P/classes/orders/order_420.txt --split 6 --complete --E 68,10,1 --maxnodes 1000000 --job-range 6756,6758"
E159="$SM/c159/ipns --order $SM/c159/o_tighta --split 5 --complete --E 160,68,20,10,1 --maxnodes 1000000"
POINT="$IN/ipns --orbit-order 0,3,2,4,5 --split 4 --complete --E 1 --maxnodes 1000000 --job-range 0,99"
run() {  # run NAME BINARY ARGS...
  local name=$1 bin=$2; shift 2
  rm -f "$R/$name.jobs" "$R/$name.hard"
  echo "$(date '+%H:%M:%S') $name: threads $TH, load $(sysctl -n vm.loadavg)" >> "$R/regate_ab.launches.txt"
  ps -Ao pid,%cpu,comm -r | awk 'NR > 1 && $2 > 30' | head -5 >> "$R/regate_ab.launches.txt"
  IPENUM_THREADS=$TH /usr/bin/time -l "$bin" search "$@" --time-limit 900 --job-stats "$R/$name.jobs" \
      --hard-out "$R/$name.hard" > "$R/$name.log" 2>&1
  echo "$(date '+%H:%M:%S') $name: exit $?" >> "$R/regate_ab.launches.txt"
}
S="--schemes-out $R/schemes_found.txt"
run c460_new1 "$NEW" $C460 $S
run c460_old1 "$OLD" $C460
run c460_new2 "$NEW" $C460 $S
run c460_old2 "$OLD" $C460
run c420_new "$NEW" $C420 $S
run c420_old "$OLD" $C420
run e159_new "$NEW" $E159 $S
run e159_old "$OLD" $E159
run point_new "$NEW" $POINT $S
run point_old "$OLD" $POINT
echo "$(date '+%H:%M:%S') all done" >> "$R/regate_ab.launches.txt"
