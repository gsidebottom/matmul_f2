#!/bin/bash
# small_cases_complete.sh: cases I (at most 12 rank-one matrices) and I' (exactly 13) of the search at rank 22,
# with the root test and the completion search on every final set.
# THE GATES: 3,580 and 146,319 sets pass the root test, his numbers; every one is refuted, none completed.
# Inputs: rank333-f2, data/tables/kept_C3eDc4d.txt.zst, unpacked once.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
ADM=$(dirname "$HERE")
PORT=$(dirname "$ADM")
NREPO=${NREPO:-$HOME/projects/rank333-f2}
IN=$PORT/inputs/tables
OUT=${OUT_DIR:-$HERE/small_cases}
TH=${THREADS:-14}
mkdir -p "$OUT" "$IN"
[ -f "$IN/kept_C3eDc4d.txt" ] || zstd -d -q "$NREPO/data/tables/kept_C3eDc4d.txt.zst" -o "$IN/kept_C3eDc4d.txt"
[ -x "$OUT/admis_bin" ] || (cd "$ADM" && rustc --edition 2021 -O -C target-cpu=native admis.rs -o "$OUT/admis_bin") || exit 1
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH" >> "$OUT/launches.txt"
ADMIS_THREADS=$TH /usr/bin/time -l "$OUT/admis_bin" search "$IN/kept_C3eDc4d.txt" --order 321 --kmax 12 --complete > "$OUT/caseI.log" 2>&1
ADMIS_THREADS=$TH /usr/bin/time -l "$OUT/admis_bin" search "$IN/kept_C3eDc4d.txt" --order 321 --kmin 13 --kmax 13 --complete > "$OUT/caseI13.log" 2>&1
for f in caseI caseI13; do
  echo "== $f"; grep -E "^search|^sets|^completion| user" "$OUT/$f.log" | cut -c1-260
done > "$OUT/results.txt"
echo "end $(date '+%Y-%m-%d %H:%M:%S')" >> "$OUT/launches.txt"
