#!/bin/bash
# Stage R6: the rank bound in one verified call (examples/rank_v.rs, src/main_theorem.rs), one process at nice 10 on
# TH threads, with the record runs/r6/record.txt.  A process that finds the record starts from it (a restart: its
# result then rests also on the record).  The driver is a copy in target/, so a new build does not change the program
# that runs.
#   bash start.sh [TH]   TH threads (default 14).  WIT: the witness files (default ../inputs/rowcls_r6/wit, from
#                        ../classes/run_rowcls.sh); STEPS: the steps of the ladder (default steps_full.txt); BOXES:
#                        "r1,r2,r3;..." (default boxes_29.txt); REC: the record (default record.txt); START=table: a test
#                        from the bounds of Tomar's table.
set -u
. "$(dirname "$0")/ctl_lib.sh"
TH=${1:-14}
WIT=${WIT:-$P/inputs/rowcls_r6/wit}
STEPS=${STEPS:-$R/steps_full.txt}
BOXES=${BOXES:-$(cat "$R/boxes_29.txt")}
REC=${REC:-$R/record.txt}
B=${B:-$P/verus_ckern/target/release/examples/rank_v}
[ -x "$B" ] || { echo "no driver: cargo build --release --features wide --example rank_v"; exit 1; }
if pid=$(driver_pid); then echo "a run is going: process $pid"; exit 1; fi
h=$(shasum -a 256 "$B" | cut -c1-12)
D=$P/verus_ckern/target/rank_v_run_$h
[ -x "$D" ] || cp "$B" "$D"
echo "rank_v_run_$h" > "$R/DRIVER"
ts=$(date '+%m%d_%H%M%S')
extra=""
[ "${START:-}" = table ] && extra="--start table"
( nohup caffeinate -i nice -n 10 /usr/bin/time -l "$D" "$P" "$WIT" "$STEPS" "$BOXES" --threads "$TH" --record "$REC" $extra \
    > "$R/run_$ts.out" 2> "$R/run_$ts.time" & )
pid=""
for _ in 1 2 3 4 5 6 7 8 9 10; do
  sleep 1
  pid=$(ps -Ao pid=,comm= | awk -v d="$D" '$2 == d {print $1}' | tail -1)
  [ -n "$pid" ] && break
done
[ -n "$pid" ] || { echo "the driver did not start; see run_$ts.out and run_$ts.time"; exit 1; }
echo "$pid" > "$R/PID"
echo "$(date '+%Y-%m-%d %H:%M:%S') started rank_v_run_$h: process $pid, $TH threads, output run_$ts.out" | tee -a "$R/control.log"
