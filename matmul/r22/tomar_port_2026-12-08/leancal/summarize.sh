#!/bin/bash
# summarize.sh OUTDIR: the table of a timing pass (time_pass.sh): search seconds, user seconds, cycles, instructions
OUT=$1
printf "%-22s %10s %8s %14s %16s\n" run search_s user_s cycles instructions
for f in "$OUT"/[ABC]_*_r*.out; do
  n=$(basename "$f" .out)
  s=$(grep -oE "[0-9.]+ s on 1 threads" "$f" | awk '{print $1}')
  [ -z "$s" ] && s=$(grep -oE "search ns per pass #\[[0-9]+\]" "$f" | grep -oE "[0-9]+" | awk '{printf "%.4f", $1/1e9}')
  [ -z "$s" ] && s=$(grep -oE "native_decide.decl_1_1 took [0-9.]+m?s" "$f" | awk '{v=$NF; if (v ~ /ms$/) {sub("ms","",v); v=v/1000} else sub("s","",v); print v}')
  u=$(awk '/ user /{print $3}' "$f"); c=$(awk '/cycles elapsed/{print $1}' "$f"); i=$(awk '/instructions retired/{print $1}' "$f")
  printf "%-22s %10s %8s %14s %16s\n" "$n" "$s" "$u" "$c" "$i"
done
echo "busiest other processes during the pass (load.txt, samples with more than 50% CPU outside the timed programs):"
grep -vE "^$" "$OUT/load.txt" | awk '{for (i=2;i<=NF;i++) {split($i,a,":"); if (a[1]+0 > 50 && a[2] !~ /ckern|leancal|bin\/lean$/) print $1, $i}}' | head -20
