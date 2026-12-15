#!/bin/bash
# run.sh: job 639 of class 487 run again in parts, on 13 threads.
#
# The class run (../c487.jobs, split 5) ran job 639 on one thread for hours while the other jobs were done.
# This run takes the 6,050 nodes of depth 9 below job 639 (j639_d9.txt, written by ipenum_dump.rs of this folder,
# a copy of ../../../ipenum.rs with --dump-job/--dump-depth/--dump-out) as starting points (--prefixes) of the
# binary of the class run, with the options of the class run.  The node count of job 639 is the sum of the node
# counts of the parts plus the 785 nodes of depths 5 to 8 (dump.txt); the other counts are sums.
# splice.sh checks the sums and writes the line of job 639 into ../c487.jobs.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../../.." && pwd)
F=$P/classes/runs/full
IPD=$P/inputs/e1g/ip/hcap/run/c487
# order_487.chosen holds the path of the order file on the machine of the class run.  The part of that path after
# the folder of this port names the same file in any copy of the repository.  (The run itself read the path as it
# stands, with ORD=$(cat "$F/order_487.chosen"); this line is of 2026-12-15.)
ORD=$P/$(sed 's|.*tomar_port_2026-12-08/||' "$F/order_487.chosen")
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads 13" >> "$R/launches.txt"
IPENUM_THREADS=13 caffeinate -i /usr/bin/time -l "$F/ipenum_bin" search "$IPD/ipns" --order "$ORD" --prefixes "$R/j639_d9.txt" \
    --complete --E 84,10 --maxnodes 1000000 --hard-out "$R/c487_j639.hard" --job-stats "$R/c487_j639.jobs" \
    --time-limit 14400 > "$R/c487_j639.$(date +%m%d_%H%M%S).log" 2>&1
echo "exit $? $(date '+%Y-%m-%d %H:%M:%S')" >> "$R/launches.txt"
