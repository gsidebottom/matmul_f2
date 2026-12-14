#!/bin/bash
# run.sh PLAIN OLD OUTDIR: the kernel on three files of theorems for the first 100 leaves of family A, in turn,
# 2 rounds, one process at a time, each under kernel/watch.sh (24 GB, 1200 s):
#   cheap: kernel/KPer_0_100.lean of this folder (the hints with the cheapest dead terms);
#   plain: the file PLAIN, checked in this folder (the hints of the scans: GenKLeaves.lean 0 100 plain);
#   old:   kernel/KPer_0_100.lean of OLD, a copy of commit 6ae33b2 (the scans, with the killer tables), built.
# Writes OUTDIR/V_R.out and OUTDIR/run.log.
set -u
L=$(cd "$(dirname "$0")/../../.." && pwd); PLAIN=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); OLD=$(cd "$2" && pwd)
OUT=$(mkdir -p "$3" && cd "$3" && pwd)
for r in 1 2; do
  for v in cheap plain old; do
    d=$L; f=kernel/KPer_0_100.lean; [ $v = plain ] && f=$PLAIN; [ $v = old ] && d=$OLD
    echo "$v $r start $(date +%T); other busy: $(ps -Ao pcpu,comm -r | awk 'NR>1 && $1>50 {printf "%s(%s) ", $2, $1}')" >> "$OUT/run.log"
    (cd "$d" && /usr/bin/time -l "$L/kernel/watch.sh" 24 1200 lake env lean "$f" > "$OUT/${v}_$r.out" 2>&1)
    echo "$v $r end $(date +%T); $(grep -E 'watch: exit|watch: stop' "$OUT/${v}_$r.out")" >> "$OUT/run.log"
  done
done
