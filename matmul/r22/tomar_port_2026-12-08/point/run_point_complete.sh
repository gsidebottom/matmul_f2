#!/bin/bash
# run_point_complete.sh: the point (Tomar's Theorem 3.1) with the completion search on every coset profile.
#
# The enumeration is that of the gate run of this directory (the big orbits first, 5,693 jobs at depth 4); here
# every solution goes to the completion kernel on the spot.  A solution over the node limit goes to a file, and the
# standalone kernel takes that file with a much higher limit.  THE GATE: 7,409,768 solutions, his number of
# leaves, every one refuted, none completed.  Resumable through the job log.
# Inputs: rank333-f2-kernel, inputs/e1g/ip_core.tar.zst (ip/ipns), unpacked once.  JOBRANGE=a,b runs a part (tests).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
PORT=$(dirname "$HERE")
KREPO=${KREPO:-$HOME/projects/rank333-f2-kernel}
IN=$PORT/inputs/e1g
OUT=${OUT_DIR:-$HERE/runs/full}
TH=${THREADS:-14}
MAXN=${MAXN:-1000000}
HARDMAX=${HARDMAX:-2000000000}
HIS=7409768
mkdir -p "$OUT" "$IN"
[ -f "$IN/ip/ipns" ] || tar --zstd -xf "$KREPO/inputs/e1g/ip_core.tar.zst" -C "$IN"
[ -x "$OUT/ipenum_bin" ] || (cd "$PORT/classes" && rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o "$OUT/ipenum_bin") || exit 1
[ -x "$OUT/ckern_bin" ] || (cd "$PORT/kernel" && rustc --edition 2021 -O -C target-cpu=native ckern.rs -o "$OUT/ckern_bin") || exit 1
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH ${JOBRANGE:+job range $JOBRANGE}" >> "$OUT/launches.txt"
IPENUM_THREADS=$TH /usr/bin/time -l "$OUT/ipenum_bin" search "$IN/ip/ipns" --orbit-order 0,3,2,4,5 --split 4 \
    ${JOBRANGE:+--job-range $JOBRANGE} --complete --E 1 --maxnodes $MAXN \
    --hard-out "$OUT/point.hard" --job-stats "$OUT/point.jobs" > "$OUT/point.$(date +%m%d_%H%M%S).log" 2>&1
log=$(ls -t "$OUT"/point.*.log | head -1)
if grep -q INCOMPLETE "$log"; then echo "stopped before the end, see $log" >> "$OUT/launches.txt"; exit 1; fi
njobs=$(grep '^top:' "$log" | awk '{print $2}')
hu=0; hs=0; ho=0; nh=0
if [ -s "$OUT/point.hard" ]; then
  sort -u "$OUT/point.hard" > "$OUT/point.hard.uniq"
  nh=$(grep -c . "$OUT/point.hard.uniq")
  CKERN_THREADS=$TH /usr/bin/time -l "$OUT/ckern_bin" --E 1 --maxnodes $HARDMAX "$OUT/point.hard.uniq" > "$OUT/point.hard.log" 2>&1
  line=$(grep '^instances' "$OUT/point.hard.log")
  hu=$(echo "$line" | sed -E 's/.*UNSAT ([0-9]+).*/\1/')
  hs=$(echo "$line" | sed -E 's/.*, SAT ([0-9]+).*/\1/')
  ho=$(echo "$line" | sed -E 's/.*over the node limit ([0-9]+).*/\1/')
fi
awk -v his=$HIS -v njobs="$njobs" -v nh=$nh -v hu="$hu" -v hs="$hs" -v ho="$ho" -v part="${JOBRANGE:-all}" '
  $7 == 1 { jobs++; nodes += $3; sol += $4; ref += $8; sat += $9; over += $10; cn += $11; secs += $6 }
  END {
    ok = (jobs == njobs && sol == his && sat == 0 && ref + over == sol && nh == over && hu == nh && hs == 0 && ho == 0)
    printf "point (%s) jobs %d of %d nodes %d solutions %d his %d refuted-inside %d over-the-limit %d kernel-refuted %d kernel-sat %d kernel-over %d completion-nodes-inside %d thread-s %.0f GATE %s\n",
           part, jobs, njobs, nodes, sol, his, ref, over, hu, hs + sat, ho, cn, secs, (ok ? "ok" : "FAIL")
  }' "$OUT/point.jobs" >> "$OUT/results.txt"
echo "end $(date '+%Y-%m-%d %H:%M:%S')" >> "$OUT/launches.txt"
