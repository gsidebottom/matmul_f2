#!/bin/bash
# Stage R5 of PLAN_reduction.md: the search at rank 22 as IPs of the zero subspace, through the verified box_prove
# (src/main_search.rs, examples/main_v.rs).  For each box R1,R2,R3 of the list: the theorem of the box, PROVED when
# no decomposition of <3,3,3> into 22 terms with distinct first factors that respect the kept table has at most
# R1, R2 and R3 first factors of rank one, two and three.
#   bash run.sh "12,22,22 13,22,22" [TH] [SPLIT]     TH threads (default 12), SPLIT the depth of the jobs (default 5)
# The driver is built with the feature wide (sets of 512 elements):
#   cargo build --release --features wide --example main_v
# Records: box_R1_R2_R3.log, without the times; times.txt has the times.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
M=${M:-$P/verus_ckern/target/release/examples/main_v}
TH=${2:-12}
SP=${3:-5}
for bx in $1; do
  IFS=, read -r r1 r2 r3 <<< "$bx"
  name=box_${r1}_${r2}_${r3}
  # the lines of a box go to times.txt in one piece, so that two boxes can run at the same time
  echo "$name: start $(date '+%Y-%m-%d %H:%M:%S') threads $TH split $SP" > "$R/$name.tm"
  /usr/bin/time -l "$M" box "$P" "$r1" "$r2" "$r3" --threads "$TH" --split "$SP" > "$R/$name.raw" 2> "$R/$name.time"
  rc=$?
  sed -E 's/ \([0-9.]+ s\)$//; s/ \([0-9.]+ s to read\)$//' "$R/$name.raw" > "$R/$name.log"
  grep -E '^(group:|kept table:|model:|box )' "$R/$name.raw" | sed -E 's/: PROVED.*\(([0-9.]+ s)\)$/: PROVED (\1)/' >> "$R/$name.tm"
  awk '/ real / {print "real", $1, "user", $3, "sys", $5} /maximum resident set size/ {printf "peak memory %.1f GB\n", $1 / 1e9}' "$R/$name.time" >> "$R/$name.tm"
  echo "$name: DONE $(date '+%Y-%m-%d %H:%M:%S') exit $rc" >> "$R/$name.tm"
  cat "$R/$name.tm" >> "$R/times.txt"
  rm -f "$R/$name.raw" "$R/$name.time" "$R/$name.tm"
  tail -2 "$R/$name.log"
done
