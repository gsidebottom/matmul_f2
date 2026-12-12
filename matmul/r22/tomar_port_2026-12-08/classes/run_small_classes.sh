#!/bin/bash
# run_small_classes.sh [name ...]: the 66 small class enumerations, each with the completion search on every leaf.
#
# The classes: 57 e-classes (21 of dimension 5, 36 of dimension 4) and the 9 plane classes that are not among the
# 21 large ones.  Their instances are decoded from the Lean constants of rank333-f2 by decode_lean_ip.py, which
# needs the slot and group tables of his data archive (rank333-f2-v1.0-data-lean.tar.zst, Zenodo record 23236154):
# LEAN_DATA names a directory that holds the archive's members data/lean/<md5>/{slot_e*,h*_g_sl,h*_g_gp}.bin.
#
# For each class, with his order of the labels:
#   1. ipenum --complete: every solution goes to the completion kernel; one over the node limit goes to a file;
#   2. the standalone kernel on that file, with a much higher limit;
#   3. one line in runs/small/results.txt.
# THE GATES (runs/small/gates.txt, written when every class has its line): his number of leaves is known by
# dimension only (Table 2 of arXiv:2610.11823): 349,120 for the 21 classes of dimension 5, 15,998,835 for the 36 of
# dimension 4, and 180,973 for the 9 planes (his 969,245,867 for dimension 3 less the 969,064,894 of the 18 large
# plane classes, runs/his_totals_per_class.txt).  Each sum of solutions must equal its number, and every solution
# must be refuted, none completed.
# It can be stopped and started again: a class with a result line is skipped, a class that was interrupted goes on
# from its job log.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
PORT=$(dirname "$HERE")
CLONE=${CLONE:-$HOME/projects/rank333-f2}
LEAN_DATA=${LEAN_DATA:-$CLONE/zenodo_23236154/unpacked}
IN=$PORT/inputs/small_classes/ip
OUT=${OUT_DIR:-$HERE/runs/small}
TH=${THREADS:-14}
MAXN=${MAXN:-1000000}            # node limit of the completion search inside the enumeration
HARDMAX=${HARDMAX:-2000000000}   # node limit of the kernel on the solutions over that limit
SPLIT=${SPLIT:-5}
TLIM=${TLIM:-0}                  # seconds a class, 0 = none
E5="e150 e159 e185 e202 e203 e204 e205 e206 e207 e212 e213 e218 e232 e234 e236 e237 e239 e242 e244 e245 e246"
E4="e267 e279 e281 e284 e291 e292 e295 e297 e303 e304 e311 e313 e321 e324 e334 e335 e336 e339 e343 e361 e378 e379 e382 e384 e386 e387 e390 e392 e394 e395 e401 e402 e404 e406 e407 e408"
H3="h422 h435 h436 h438 h439 h441 h443 h445 h446"
ALL="$E5 $E4 $H3"
mkdir -p "$OUT" "$IN"
if [ ! -f "$OUT/decode_66_small_classes.log" ] || [ "$(ls "$IN" | wc -l)" -lt 66 ]; then
  python3 -I "$HERE/decode_lean_ip.py" --clone "$CLONE" --data "$LEAN_DATA" --out "$IN" $ALL \
      > "$OUT/decode_66_small_classes.log" 2>&1 || { echo "the decoder failed, see $OUT/decode_66_small_classes.log"; exit 1; }
fi
# the two programs, built once from the sources of this repository; the binaries stay beside the logs
[ -x "$OUT/ipenum_bin" ] || (cd "$HERE" && rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o "$OUT/ipenum_bin") || exit 1
[ -x "$OUT/ckern_bin" ] || (cd "$PORT/kernel" && rustc --edition 2021 -O -C target-cpu=native ckern.rs -o "$OUT/ckern_bin") || exit 1
NAMES=${*:-$ALL}
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH classes: $NAMES" >> "$OUT/launches.txt"
for nm in $NAMES; do
  c=${nm#?}
  grep -q "^$nm " "$OUT/results.txt" 2>/dev/null && continue
  ipd=$IN/c$c
  E=$(awk '{print $1}' "$ipd/eb")
  dim=$(echo "$E" | awk -F, '{print NF}')
  R=$(awk '{print $2}' "$ipd/eb")
  # 1. the whole class
  IPENUM_THREADS=$TH /usr/bin/time -l "$OUT/ipenum_bin" search "$ipd/ipns" --order "$ipd/o_tighta" --split $SPLIT \
      --complete --E "$E" --maxnodes $MAXN --hard-out "$OUT/$nm.hard" --job-stats "$OUT/$nm.jobs" \
      $( [ "$TLIM" != 0 ] && echo --time-limit $TLIM ) > "$OUT/$nm.$(date +%m%d_%H%M%S).log" 2>&1
  log=$(ls -t "$OUT"/$nm.*.log | grep -v hard | head -1)
  if grep -q INCOMPLETE "$log" || ! grep -q '^TOTAL' "$log"; then echo "$nm: stopped before the end, see $log" >> "$OUT/launches.txt"; continue; fi
  njobs=$(grep '^top:' "$log" | awk '{print $2}')
  # 2. the solutions over the node limit
  hu=0; hs=0; ho=0; nh=0
  if [ -s "$OUT/$nm.hard" ]; then
    sort -u "$OUT/$nm.hard" > "$OUT/$nm.hard.uniq"
    nh=$(grep -c . "$OUT/$nm.hard.uniq")
    CKERN_THREADS=$TH /usr/bin/time -l "$OUT/ckern_bin" --E "$E" --maxnodes $HARDMAX "$OUT/$nm.hard.uniq" > "$OUT/$nm.hard.log" 2>&1
    line=$(grep '^instances' "$OUT/$nm.hard.log")
    hu=$(echo "$line" | sed -E 's/.*UNSAT ([0-9]+).*/\1/')
    hs=$(echo "$line" | sed -E 's/.*, SAT ([0-9]+).*/\1/')
    ho=$(echo "$line" | sed -E 's/.*over the node limit ([0-9]+).*/\1/')
  fi
  # CPU seconds of every launch of this class that ran to its end (user + system, enumeration and kernel)
  cpu=$(cat "$OUT"/$nm.*.log 2>/dev/null | awk '$2 == "real" && $4 == "user" { s += $3 + $5 } END { printf "%.1f", s }')
  # 3. the result line, from the job log
  awk -v nm=$nm -v dim=$dim -v R=$R -v njobs="$njobs" -v nh=$nh -v hu="$hu" -v hs="$hs" -v ho="$ho" -v cpu="$cpu" '
    $7 == 1 { jobs++; nodes += $3; sol += $4; ref += $8; sat += $9; over += $10; cn += $11; secs += $6 }
    END {
      ok = (jobs == njobs && sat == 0 && ref + over == sol && nh == over && hu == nh && hs == 0 && ho == 0)
      printf "%s dim %d R %d jobs %d of %d nodes %d solutions %d refuted-inside %d over-the-limit %d kernel-refuted %d kernel-sat %d kernel-over %d completion-nodes-inside %d thread-s %.1f cpu-s %s ALL-REFUTED %s\n",
             nm, dim, R, jobs, njobs, nodes, sol, ref, over, hu, hs + sat, ho, cn, secs, cpu, (ok ? "yes" : "NO")
    }' "$OUT/$nm.jobs" >> "$OUT/results.txt"
done
# the gates, once every class has its line
have=0; for nm in $ALL; do grep -q "^$nm " "$OUT/results.txt" 2>/dev/null && have=$((have + 1)); done
if [ $have -eq 66 ]; then
  awk '
    BEGIN { his[5] = 349120; his[4] = 15998835; his[3] = 180973; want[5] = 21; want[4] = 36; want[3] = 9 }
    !seen[$1]++ { d = $3; n[d]++; sol[d] += $13; cn[d] += $25; cpu[d] += $29; if ($31 != "yes") bad[d]++ }
    END {
      for (d = 5; d >= 3; d--)
        printf "dimension %d: %d classes of %d, solutions %d, his leaves %d, classes not all refuted %d, completion nodes inside %d, CPU-s %.1f, GATE %s\n",
               d, n[d], want[d], sol[d], his[d], bad[d] + 0, cn[d], cpu[d], (n[d] == want[d] && sol[d] == his[d] && bad[d] + 0 == 0 ? "ok" : "FAIL")
    }' "$OUT/results.txt" > "$OUT/gates.txt"
fi
echo "end $(date '+%Y-%m-%d %H:%M:%S') classes with a result line: $have of 66" >> "$OUT/launches.txt"
