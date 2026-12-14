#!/bin/bash
# run.sh STEP1 OLD OUTDIR: the kernel check of kernel/KPer_0_100.lean in this leancal folder (new), in STEP1 (a copy of
# this version with the first form of `spaces` and `oddAll`) and in OLD (commit 3b4c3c5, pairSet), in turn, 2 rounds,
# one process at a time, each under kernel/watch.sh (24 GB, 1200 s).  STEP1 and OLD are built (lake build Leancal)
# and hold the same kernel/K460.lean and kernel/KPer_0_100.lean.  Writes OUTDIR/V_R.out and OUTDIR/run.log.
set -u
L=$(cd "$(dirname "$0")/../../.." && pwd); S1=$(cd "$1" && pwd); OLD=$(cd "$2" && pwd)
OUT=$(mkdir -p "$3" && cd "$3" && pwd)
for r in 1 2; do
  for v in new step1 old; do
    d=$L; [ $v = step1 ] && d=$S1; [ $v = old ] && d=$OLD
    echo "$v $r start $(date +%T); other busy: $(ps -Ao pcpu,comm -r | awk 'NR>1 && $1>50 {printf "%s(%s) ", $2, $1}')" >> "$OUT/run.log"
    (cd "$d" && /usr/bin/time -l "$L/kernel/watch.sh" 24 1200 lake env lean kernel/KPer_0_100.lean > "$OUT/${v}_$r.out" 2>&1)
    echo "$v $r end $(date +%T); $(grep -E 'watch: exit|watch: stop' "$OUT/${v}_$r.out")" >> "$OUT/run.log"
  done
done
