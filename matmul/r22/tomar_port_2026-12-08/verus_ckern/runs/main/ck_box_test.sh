#!/bin/bash
# Stage R5: an end-to-end check of the checkpoint on one box.  The box runs job by job through run.sh and is
# stopped by the signal TERM when its progress file says STOPAT jobs; then it starts again from its checkpoint.
# Its counts must be those of the record of the box proved in one call (box_R1_R2_R3.log of this folder).
#   bash ck_box_test.sh R1,R2,R3 STOPAT DRIVER DIR [TH] [SPLIT] > ck_R1_R2_R3.txt
# DRIVER: the name of a driver in verus_ckern/target (main_v_run_...); DIR: a new, empty folder for the records;
# TH threads (default 8), the jobs at depth SPLIT (default 7).  The driver writes to the checkpoint every 30 s.
set -u
R=$(cd "$(dirname "$0")" && pwd)
bx=$1; STOPAT=$2; DRV=$3; T=$4; TH=${5:-8}; SP=${6:-7}
name=box_$(echo "$bx" | tr , _)
REC=$R/$name.log
[ -d "$T" ] && [ -z "$(ls -A "$T")" ] || { echo "the folder must be there and empty"; exit 1; }
[ -f "$REC" ] || { echo "no record of the box in one call: $name.log"; exit 1; }
export OUT=$T
echo "$DRV" > "$OUT/DRIVER"
export CKFLUSH=30
nice -n 5 bash "$R/run.sh" "$bx" "$TH" "$SP" > "$OUT/run1.out" 2>&1 &
rp=$!
k=0
while :; do
  n=$(sed -E 's/^([0-9]+) of .*/\1/' "$OUT/$name.ck.progress" 2>/dev/null)
  [ -n "$n" ] && [ "$n" -ge "$STOPAT" ] && break
  k=$((k + 1)); [ $k -gt 7200 ] && { echo "no progress"; break; }
  kill -0 $rp 2>/dev/null || { echo "the first process ended early"; break; }
  sleep 2
done
echo "progress at the stop: $(cat "$OUT/$name.ck.progress" 2>/dev/null)"
read -r dp tp sp < "$OUT/$name.pid"
kill -TERM "$dp"
wait $rp
echo "after the stop: lines of jobs in the checkpoint: $(grep -c '^J ' "$OUT/$name.ck")"
nice -n 5 bash "$R/run.sh" "$bx" "$TH" "$SP" > "$OUT/run2.out" 2>&1
cat "$OUT/times.txt"
one() { grep -h 'verified search' "$1" | sed -E 's/on [0-9]+ threads/on N threads/'; }
echo "== the record of the box in one call:"
one "$REC"
echo "== this run:"
one "$OUT/$name.log"
tail -1 "$OUT/$name.log" | cut -c1-170
if [ "$(one "$REC")" = "$(one "$OUT/$name.log")" ] && grep -q 'PROVED WITH A CHECKPOINT' "$OUT/$name.log"; then
  echo "VALIDATION: EQUAL COUNTS, PROVED WITH A CHECKPOINT"
else
  echo "VALIDATION: FAILED"
fi
cut -c1-200 "$OUT/$name.ck"
