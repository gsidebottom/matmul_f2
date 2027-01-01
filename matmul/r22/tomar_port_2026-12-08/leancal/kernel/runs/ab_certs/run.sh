#!/bin/bash
# run.sh HEAD CERTS OUTDIR: the kernel on the first 100 leaves of family A, three checks in turn, 2 rounds, one
# process at a time, each under kernel/watch.sh (24 GB, 1200 s):
#   head:     kernel/KPer_0_100.lean (the hints of ckern) with HEAD, a built copy of commit 0956f9e;
#   newhints: the same file with this version;
#   certs:    CERTS (lake env lean --run kernel/GenKLeaves.lean 0 100 certs) with this version.
# Writes OUTDIR/V_R.out and OUTDIR/run.log.
set -u
L=$(cd "$(dirname "$0")/../../.." && pwd); HEAD=$(cd "$1" && pwd); CERTS=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
OUT=$(mkdir -p "$3" && cd "$3" && pwd)
for r in 1 2; do
  for v in head newhints certs; do
    d=$L; f=$L/kernel/KPer_0_100.lean
    [ $v = head ] && d=$HEAD
    [ $v = certs ] && f=$CERTS
    echo "$v $r start $(date +%T); other busy: $(ps -Ao pcpu,comm -r | awk 'NR>1 && $1>50 {printf "%s(%s) ", $2, $1}')" >> "$OUT/run.log"
    (cd "$d" && "$L/kernel/watch.sh" 24 1200 lake env lean "$f" > "$OUT/${v}_$r.out" 2>&1)
    echo "$v $r end $(date +%T); $(grep -E 'watch: exit|watch: stop' "$OUT/${v}_$r.out"); $(grep -E '^\s+type checking' "$OUT/${v}_$r.out")" >> "$OUT/run.log"
  done
done
cat "$OUT/run.log"
