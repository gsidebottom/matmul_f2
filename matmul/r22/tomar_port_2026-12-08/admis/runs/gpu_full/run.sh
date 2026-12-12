#!/bin/bash
# The rank-22 search of case II WITHOUT the 441 line-cap rows, as ../nocap_full/run.sh, with the rank-one phase on
# the GPU (--gpu): the root test and the completion search on every final set, and the count of the final sets that
# respect the 441 rows (must be 75,177,701).  The gate is gate.sh here.
# Binary: admis_bin here is binary 4 of ../gpu_2026-12-11 (sha256 4b69117b22f510c8...), built from
# admis_source_of_this_run.rs with gpu_lib_of_this_run.rs and ckern_lib_of_this_run.rs (copies of ../../admis.rs,
# ../../gpu_lib.rs and ../../ckern_lib.rs; in ../../:  rustc --edition 2021 -O -C target-cpu=native admis.rs -o admis_gpu4).
# Resumable: finished jobs are read back from gpu_full.jobs.
# A test that writes to another directory:  GPU_OUT=DIR ADMIS_THREADS=2 ./run.sh --jobs 5357
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
OUT=${GPU_OUT:-$R}
mkdir -p "$OUT"
KEPT=$P/inputs/tables/kept_C3eDc4d.txt
[ -f "$KEPT" ] || { echo "missing $KEPT (zstd -d of rank333-f2/data/tables/kept_C3eDc4d.txt.zst)" >&2; exit 1; }
TH=${ADMIS_THREADS:-14}
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH $*" >> "$OUT/launches.txt"
ADMIS_THREADS=$TH caffeinate -i /usr/bin/time -l "$R/admis_bin" search "$KEPT" --order 321 --kmin 14 --typecut \
  --split 5 --complete --dual2 --count-rows "$P/admis/runs/lines441.txt" --time-limit 259200 --gpu \
  --job-stats "$OUT/gpu_full.jobs" "$@" > "$OUT/gpu_full.$(date +%m%d_%H%M).log" 2>&1
echo "exit $? $(date '+%Y-%m-%d %H:%M:%S')" >> "$OUT/launches.txt"
