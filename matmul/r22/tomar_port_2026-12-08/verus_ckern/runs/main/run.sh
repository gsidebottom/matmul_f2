#!/bin/bash
# Stage R5 of PLAN_reduction.md: the search at rank 22 as IPs of the zero subspace, through the verified code of
# src/main_search.rs and src/box_run.rs (driver examples/main_v.rs).  For each box R1,R2,R3 of the list: the
# theorem of the box, PROVED when no decomposition of <3,3,3> into 22 terms with distinct first factors that
# respect the kept table has at most R1, R2 and R3 first factors of rank one, two and three.
#   bash run.sh "12,22,22 13,22,22" [TH] [SPLIT]     TH threads (default 12), SPLIT the depth of the jobs (default 5)
# The driver is built with the feature wide (sets of 512 elements):
#   cargo build --release --features wide --example main_v
# Records: box_R1_R2_R3.log, without the times; times.txt has the times.
#
# The file DRIVER (start.sh writes it) names the driver of the boxes that start from now on, a file in target/.
# With it, a box is proved job by job (--ck): the driver writes the refuted jobs to the checkpoint
# box_R1_R2_R3.ck, and a box that was stopped starts again from that file.  Its record then says PROVED WITH A
# CHECKPOINT, and the file stays as a part of the record.  box_R1_R2_R3.ck.progress has the state of a box that
# runs.  CKFLUSH: the seconds between two writes to the checkpoint (the driver's default is 60).
# Without the file DRIVER, the driver is M (default: the build in target/), and a box is one call.
# A box keeps the driver of its checkpoint: box_R1_R2_R3.driver names it while the checkpoint is there.  Another build
# can make other jobs (the two-row bound of 2026-12-18 cuts while the jobs are made), and then its driver would leave
# the checkpoint out.  So a new DRIVER applies to the boxes that start from then on, and a stopped box goes on with
# the driver that started it.
#
# While a box runs, box_R1_R2_R3.pid names three processes: the driver, /usr/bin/time and this script.  pause.sh,
# continue.sh and stop.sh read it.  OUT names the folder of the records (default: this folder; the test of the
# scripts gives another).
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
OUT=${OUT:-$R}
M=${M:-$P/verus_ckern/target/release/examples/main_v}
CK=0
if [ -f "$OUT/DRIVER" ]; then
  d="$P/verus_ckern/target/$(cat "$OUT/DRIVER")"
  if [ -x "$d" ]; then
    M=$d
    CK=1
  fi
fi
TH=${2:-12}
SP=${3:-5}
for bx in $1; do
  IFS=, read -r r1 r2 r3 <<< "$bx"
  name=box_${r1}_${r2}_${r3}
  # the driver of this box: that of its checkpoint, else the one that DRIVER names
  Mb=$M
  gone=""
  if [ "$CK" = 1 ] && [ -f "$OUT/$name.ck" ] && [ -f "$OUT/$name.driver" ]; then
    d="$P/verus_ckern/target/$(cat "$OUT/$name.driver")"
    if [ -x "$d" ]; then Mb=$d; else gone=" (the driver of its checkpoint, $(cat "$OUT/$name.driver"), is gone)"; fi
  fi
  [ "$CK" = 1 ] && basename "$Mb" > "$OUT/$name.driver"
  # the lines of a box go to times.txt in one piece, so that two boxes can run at the same time
  from=""
  [ "$CK" = 1 ] && [ -f "$OUT/$name.ck" ] && from=", from its checkpoint"
  echo "$name: start $(date '+%Y-%m-%d %H:%M:%S') threads $TH split $SP, driver $(basename "$Mb")$from$gone" > "$OUT/$name.tm"
  rm -f "$OUT/$name.pauses"
  if [ "$CK" = 1 ]; then
    /usr/bin/time -l "$Mb" box "$P" "$r1" "$r2" "$r3" --threads "$TH" --split "$SP" --ck "$OUT/$name.ck" --flush "${CKFLUSH:-60}" > "$OUT/$name.raw" 2> "$OUT/$name.time" &
  else
    /usr/bin/time -l "$Mb" box "$P" "$r1" "$r2" "$r3" --threads "$TH" --split "$SP" > "$OUT/$name.raw" 2> "$OUT/$name.time" &
  fi
  tp=$!
  dp=""
  for _ in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do
    dp=$(pgrep -P "$tp" | head -1)
    [ -n "$dp" ] && break
    sleep 0.1
  done
  echo "$dp $tp $$" > "$OUT/$name.pid"
  wait "$tp"
  rc=$?
  rm -f "$OUT/$name.pid"
  sed -E 's/ \([0-9.]+ s\)$//; s/ \([0-9.]+ s to read\)$//' "$OUT/$name.raw" > "$OUT/$name.log"
  # the output of the driver is never lost: without a log from it, the log is the output as it is
  [ -s "$OUT/$name.log" ] || cp "$OUT/$name.raw" "$OUT/$name.log"
  grep -E '^(group:|kept table:|model:|job by job|checkpoint:|box )' "$OUT/$name.raw" \
    | sed -E 's/: PROVED WITH A CHECKPOINT: ([0-9]+ of [0-9]+ jobs) rest on the record of ([0-9]+ earlier processes) of this box \(CPU ([0-9]+ s)\).*\(([0-9.]+ s)\)$/: PROVED WITH A CHECKPOINT: \1 from \2, CPU \3 (\4)/; s/: PROVED: .*\(([0-9.]+ s)\)$/: PROVED (\1)/' >> "$OUT/$name.tm"
  awk '/ real / {print "real", $1, "user", $3, "sys", $5} /maximum resident set size/ {printf "peak memory %.1f GB\n", $1 / 1e9}' "$OUT/$name.time" >> "$OUT/$name.tm"
  if [ -f "$OUT/$name.pauses" ]; then
    # pause.sh and continue.sh wrote the times; the driver's seconds and the real time above include the pauses
    awk -v n="$name" '$1 == "paused" {t = $2; k++} $1 == "continued" && t > 0 {s += $2 - t; t = 0}
      END {printf "%s: paused %d times, %d s in all; the real time and the seconds of the driver include them\n", n, k, s}' "$OUT/$name.pauses" >> "$OUT/$name.tm"
    rm -f "$OUT/$name.pauses"
  fi
  if [ "$rc" != 0 ] && [ "$CK" = 1 ] && [ -f "$OUT/$name.ck" ]; then
    echo "$name: the process ended before the end of the box; the box starts again from its checkpoint" >> "$OUT/$name.tm"
  fi
  # the name of the driver stays while the checkpoint stays (a stopped box, or a box PROVED WITH A CHECKPOINT)
  [ -f "$OUT/$name.ck" ] || rm -f "$OUT/$name.driver"
  echo "$name: DONE $(date '+%Y-%m-%d %H:%M:%S') exit $rc" >> "$OUT/$name.tm"
  cat "$OUT/$name.tm" >> "$OUT/times.txt"
  rm -f "$OUT/$name.raw" "$OUT/$name.time" "$OUT/$name.tm"
  tail -2 "$OUT/$name.log"
done
