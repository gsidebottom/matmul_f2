#!/bin/bash
# time_long.sh OUTDIR FILE: ckern and leancal, one thread each, interleaved, three rounds, on the instances of FILE
# (q460.a: the 306,094 leaves of the first 4 jobs of Tomar's class 460), with the load sampler of time_pass.sh.
# OLD=binary adds a second Lean binary to every round (leancal_old).
set -u
L=$(cd "$(dirname "$0")" && pwd); OUT=$1; F=$2; mkdir -p "$OUT"
LN=$L/.lake/build/bin/leancal; CK=$L/bin/ckern; T460=$L/inputs/q460.t
( while true; do echo "$(date +%T) $(ps -Ao pcpu,comm -r | sed -n '2,5p' | awk '{printf "%s:%s  ", $1, $NF}')"; sleep 2; done ) > "$OUT/load.txt" &
SAMPLER=$!
for r in 1 2 3; do
  CKERN_THREADS=1 /usr/bin/time -l "$CK" --target "$T460" "$F" > "$OUT/C_ckern_r$r.out" 2>&1
  if [ -n "${OLD:-}" ]; then /usr/bin/time -l "$OLD" --target "$T460" "$F" > "$OUT/C_leancal_old_r$r.out" 2>&1; fi
  /usr/bin/time -l "$LN" --target "$T460" "$F" > "$OUT/C_leancal_r$r.out" 2>&1
done
kill $SAMPLER
"$L/summarize.sh" "$OUT"
