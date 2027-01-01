#!/bin/bash
# run.sh VARIANTS CERTS OUTDIR: the kernel on CERTS (kernel/KCert_0_100.lean) with this version and with the built
# variants in VARIANTS (make_variants.py), in turn, 2 rounds, one process at a time, under kernel/watch.sh.
# Writes OUTDIR/V_R.out and OUTDIR/run.log; keeps only the summary lines of the outputs.
set -u
L=$(cd "$(dirname "$0")/../../.." && pwd); V=$(cd "$1" && pwd); CERTS=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
OUT=$(mkdir -p "$3" && cd "$3" && pwd)
for r in 1 2; do
  for v in normal skip nocount funcs2 excl2 groups2 tests2; do
    d=$L; [ $v != normal ] && d=$V/lc_$v
    echo "$v $r start $(date +%T); other busy: $(ps -Ao pcpu,comm -r | awk 'NR>1 && $1>50 {printf "%s(%s) ", $2, $1}')" >> "$OUT/run.log"
    (cd "$d" && "$L/kernel/watch.sh" 24 1200 lake env lean "$CERTS" > "$OUT/tmp.out" 2>&1)
    echo "$v $r end $(date +%T); $(grep -E 'watch: exit|watch: stop' "$OUT/tmp.out"); $(grep -E '^\s+type checking' "$OUT/tmp.out")" >> "$OUT/run.log"
    grep -c 'error' "$OUT/tmp.out" | sed "s/^/$v $r errors: /" >> "$OUT/run.log"
  done
done
rm -f "$OUT/tmp.out"
cat "$OUT/run.log"
