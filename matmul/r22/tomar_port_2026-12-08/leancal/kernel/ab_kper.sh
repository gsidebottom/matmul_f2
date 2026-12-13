#!/bin/bash
# ab_kper.sh OLD FILE OUTDIR [ROUNDS]: the kernel check of kernel/FILE in this folder (new) and in OLD (old), one at a
# time, interleaved, ROUNDS rounds (default 2), each under watch.sh (24 GB, 1200 s).  OLD is a copy of this folder at
# an older commit, built (lake build Leancal), with its own kernel/FILE from its own generators.  Writes
# OUTDIR/FILE_new_R.out, OUTDIR/FILE_old_R.out and OUTDIR/FILE_ab.log.
# Example (2026-12-12): kernel/ab_kper.sh ../leancal_2af64fa KPer_0_100.lean kernel/runs
set -u
L=$(cd "$(dirname "$0")/.." && pwd); OLD=$(cd "$1" && pwd); F=$2; OUT=$(mkdir -p "$3" && cd "$3" && pwd); N=${4:-2}
b=${F%.lean}
for r in $(seq 1 "$N"); do
  for v in new old; do
    d=$L; [ $v = old ] && d=$OLD
    echo "$v $r start $(date +%T); other busy: $(ps -Ao pcpu,comm -r | awk 'NR>1 && $1>50 {printf "%s(%s) ", $2, $1}')" >> "$OUT/${b}_ab.log"
    (cd "$d" && /usr/bin/time -l "$L/kernel/watch.sh" 24 1200 lake env lean "kernel/$F" > "$OUT/${b}_${v}_$r.out" 2>&1)
    echo "$v $r end $(date +%T); $(grep -E 'watch: exit|watch: stop' "$OUT/${b}_${v}_$r.out")" >> "$OUT/${b}_ab.log"
  done
done
