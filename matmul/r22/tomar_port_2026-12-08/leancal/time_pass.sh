#!/bin/bash
# time_pass.sh OUTDIR: one thread each, interleaved, three rounds.  Family A, the 20,000 leaves of plane class 460:
# ckern (Rust), leancal (compiled Lean) and the native_decide theorem of NativeCheck.lean.  Family B, the 3,000
# full-tensor sets: ckern and leancal.  A sampler writes the four busiest processes every 2 s to load.txt.
# Needs bin/ckern and the lake build (run gate.sh first).  OLD=binary adds a second Lean binary to every round
# (leancal_old), for example the build of an earlier commit.
set -u
L=$(cd "$(dirname "$0")" && pwd); OUT=$1; mkdir -p "$OUT"
LN=$L/.lake/build/bin/leancal; CK=$L/bin/ckern; T460=$L/inputs/q460.t
LEAN=$(cd "$L" && lake env which lean)
( while true; do echo "$(date +%T) $(ps -Ao pcpu,comm -r | sed -n '2,5p' | awk '{printf "%s:%s  ", $1, $NF}')"; sleep 2; done ) > "$OUT/load.txt" &
SAMPLER=$!
for r in 1 2 3; do
  CKERN_THREADS=1 /usr/bin/time -l "$CK" --target "$T460" "$L/inputs/q460_20k.a" > "$OUT/A_ckern_r$r.out" 2>&1
  if [ -n "${OLD:-}" ]; then /usr/bin/time -l "$OLD" --target "$T460" "$L/inputs/q460_20k.a" > "$OUT/A_leancal_old_r$r.out" 2>&1; fi
  /usr/bin/time -l "$LN" --target "$T460" "$L/inputs/q460_20k.a" > "$OUT/A_leancal_r$r.out" 2>&1
  (cd "$L" && LEAN_PATH=$L/.lake/build/lib/lean /usr/bin/time -l "$LEAN" "$L/NativeCheck.lean" --setup "$L/.lake/build/ir/NativeCheck.setup.json") > "$OUT/A_native_decide_r$r.out" 2>&1
done
for r in 1 2 3; do
  CKERN_THREADS=1 /usr/bin/time -l "$CK" "$L/inputs/ts3k.txt" > "$OUT/B_ckern_r$r.out" 2>&1
  if [ -n "${OLD:-}" ]; then /usr/bin/time -l "$OLD" "$L/inputs/ts3k.txt" > "$OUT/B_leancal_old_r$r.out" 2>&1; fi
  /usr/bin/time -l "$LN" "$L/inputs/ts3k.txt" > "$OUT/B_leancal_r$r.out" 2>&1
done
kill $SAMPLER
"$L/summarize.sh" "$OUT"
