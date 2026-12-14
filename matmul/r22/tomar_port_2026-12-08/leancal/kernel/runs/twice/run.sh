#!/bin/bash
# run.sh VARIANTS OUTDIR: the kernel on kernel/KPer_0_100.lean in this leancal folder (base) and in the three copies
# of make_variants.py in VARIANTS (dinfo, dpair, delim), in turn, 2 rounds, one process at a time, each under
# kernel/watch.sh (24 GB, 1200 s).  Writes OUTDIR/V_R.out and OUTDIR/run.log.
set -u
L=$(cd "$(dirname "$0")/../../.." && pwd); V=$(cd "$1" && pwd); OUT=$(mkdir -p "$2" && cd "$2" && pwd)
for r in 1 2; do
  for v in base dinfo dpair delim; do
    d=$V/$v; [ $v = base ] && d=$L
    echo "$v $r start $(date +%T); other busy: $(ps -Ao pcpu,comm -r | awk 'NR>1 && $1>50 {printf "%s(%s) ", $2, $1}')" >> "$OUT/run.log"
    (cd "$d" && /usr/bin/time -l "$L/kernel/watch.sh" 24 1200 lake env lean kernel/KPer_0_100.lean > "$OUT/${v}_$r.out" 2>&1)
    echo "$v $r end $(date +%T); $(grep -E 'watch: exit|watch: stop' "$OUT/${v}_$r.out")" >> "$OUT/run.log"
  done
done
