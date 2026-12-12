#!/bin/bash
# run_classes.sh [class ...]: the 21 large class enumerations, each with the completion search on every leaf.
#
# For each class:
#   1. a short pilot of each label order, enumeration only; the order with the least CPU time a solution is kept;
#   2. the whole class with that order: ipenum --complete; a solution whose completion search passes the node
#      limit goes to a file;
#   3. the standalone kernel on that file, with a much higher limit;
#   4. one line in runs/full/results.txt.  THE GATE: the number of solutions is his number of leaves
#      (runs/his_totals_per_class.txt), every solution is refuted, none is completed.
# It can be stopped and started again: a class with a result line is skipped, a class that was interrupted goes on
# from its job log.  Inputs: the instance files of rank333-f2-kernel (inputs/e1g/ip_classes.tar.zst), unpacked once.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
PORT=$(dirname "$HERE")
KREPO=${KREPO:-$HOME/projects/rank333-f2-kernel}
IN=$PORT/inputs/e1g
OUT=${OUT_DIR:-$HERE/runs/full}
TH=${THREADS:-14}
MAXN=${MAXN:-1000000}            # node limit of the completion search inside the enumeration
HARDMAX=${HARDMAX:-2000000000}   # node limit of the kernel on the solutions over that limit
mkdir -p "$OUT" "$IN"
[ -d "$IN/ip/hcap/run" ] || tar --zstd -xf "$KREPO/inputs/e1g/ip_classes.tar.zst" -C "$IN"
# the two programs, built once from the sources of this repository; the binaries stay beside the logs
[ -x "$OUT/ipenum_bin" ] || (cd "$HERE" && rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o "$OUT/ipenum_bin") || exit 1
[ -x "$OUT/ckern_bin" ] || (cd "$PORT/kernel" && rustc --edition 2021 -O -C target-cpu=native ckern.rs -o "$OUT/ckern_bin") || exit 1
CLASSES=${*:-460 420 463 469 450 451 472 475 464 455 465 471 458 473 456 470 476 454 485 490 487}
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH classes: $CLASSES" >> "$OUT/launches.txt"
for c in $CLASSES; do
  grep -q "^$c " "$OUT/results.txt" 2>/dev/null && continue
  ipd=$IN/ip/hcap/run/c$c
  E=$(awk '{print $1}' "$ipd/eb")
  his=$(awk -v c=$c '$1==c{print $4}' "$HERE/runs/his_totals_per_class.txt")
  case $c in 485|487|490) split=5; pilot=30;; *) split=6; pilot=8;; esac
  # 1. the pilot, unless an order was chosen in an earlier launch
  if [ ! -s "$OUT/order_$c.chosen" ]; then
    best=""; bestv=""
    for o in his freq freq_big; do
      case $o in
        his) of=$ipd/o_tighta;;
        freq) of=$HERE/orders/order_$c.txt;;
        freq_big) of=$HERE/runs/order${c}_freq.txt;;     # an order from a larger sample, where there is one
      esac
      [ -s "$of" ] || continue
      IPENUM_THREADS=$TH /usr/bin/time -l "$OUT/ipenum_bin" search "$ipd/ipns" --order "$of" --split $split \
          --sample 600 --seed 1 --shuffle --time-limit $pilot > "$OUT/pilot_${c}_$o.log" 2>&1
      sol=$(grep '^search:' "$OUT/pilot_${c}_$o.log" | awk '{print $5}')
      usr=$(grep ' user' "$OUT/pilot_${c}_$o.log" | awk '{print $3}')
      v=$(awk -v u="${usr:-0}" -v s="${sol:-0}" 'BEGIN{ if (s > 0) printf "%.6f", 1e6 * u / s; else print "inf" }')
      echo "$c $o cpu-us-a-solution $v solutions ${sol:-0} cpu-s ${usr:-0} order $of" >> "$OUT/pilots.txt"
      if [ "$v" != inf ] && { [ -z "$bestv" ] || awk -v a="$v" -v b="$bestv" 'BEGIN{exit !(a < b)}'; }; then best=$of; bestv=$v; fi
    done
    [ -n "$best" ] || { echo "$c: no order gave a solution in the pilot" >> "$OUT/launches.txt"; continue; }
    echo "$best" > "$OUT/order_$c.chosen"
  fi
  ord=$(cat "$OUT/order_$c.chosen")
  # 2. the whole class
  IPENUM_THREADS=$TH /usr/bin/time -l "$OUT/ipenum_bin" search "$ipd/ipns" --order "$ord" --split $split \
      --complete --E "$E" --maxnodes $MAXN --hard-out "$OUT/c$c.hard" --job-stats "$OUT/c$c.jobs" \
      > "$OUT/c$c.$(date +%m%d_%H%M%S).log" 2>&1
  log=$(ls -t "$OUT"/c$c.*.log | head -1)
  if grep -q INCOMPLETE "$log"; then echo "$c: stopped before the end, see $log" >> "$OUT/launches.txt"; continue; fi
  njobs=$(grep '^top:' "$log" | awk '{print $2}')
  # 3. the solutions over the node limit
  hu=0; hs=0; ho=0; nh=0
  if [ -s "$OUT/c$c.hard" ]; then
    sort -u "$OUT/c$c.hard" > "$OUT/c$c.hard.uniq"
    nh=$(grep -c . "$OUT/c$c.hard.uniq")
    CKERN_THREADS=$TH /usr/bin/time -l "$OUT/ckern_bin" --E "$E" --maxnodes $HARDMAX "$OUT/c$c.hard.uniq" > "$OUT/c$c.hard.log" 2>&1
    line=$(grep '^instances' "$OUT/c$c.hard.log")
    hu=$(echo "$line" | sed -E 's/.*UNSAT ([0-9]+).*/\1/')
    hs=$(echo "$line" | sed -E 's/.*, SAT ([0-9]+).*/\1/')
    ho=$(echo "$line" | sed -E 's/.*over the node limit ([0-9]+).*/\1/')
  fi
  # 4. the result line, from the job log
  awk -v c=$c -v his="$his" -v njobs="$njobs" -v nh=$nh -v hu="$hu" -v hs="$hs" -v ho="$ho" -v ord="$ord" '
    $7 == 1 { jobs++; nodes += $3; sol += $4; ref += $8; sat += $9; over += $10; cn += $11; secs += $6 }
    END {
      ok = (jobs == njobs && sol == his && sat == 0 && ref + over == sol && nh == over && hu == nh && hs == 0 && ho == 0)
      printf "%s jobs %d of %d nodes %d solutions %d his %d refuted-inside %d over-the-limit %d kernel-refuted %d kernel-sat %d kernel-over %d completion-nodes-inside %d thread-s %.0f GATE %s order %s\n",
             c, jobs, njobs, nodes, sol, his, ref, over, hu, hs + sat, ho, cn, secs, (ok ? "ok" : "FAIL"), ord
    }' "$OUT/c$c.jobs" >> "$OUT/results.txt"
done
echo "end $(date '+%Y-%m-%d %H:%M:%S')" >> "$OUT/launches.txt"
