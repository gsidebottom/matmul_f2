#!/bin/bash
# compare.sh OUT DUMP...: for each dump, the CPU reference on one thread and the GPU versions 4 and 5, each with its
# gate (nodes, sets and, where computed, the check value of the sets, subproblem by subproblem); then all dumps
# together on the GPU (version 5) and, with CPU_THREADS=N, the CPU reference on N threads.  The output is a record.
P=/Users/greg/projects/matmul_f2/matmul/r22/tomar_port_2026-12-08/gpu
T=${TAILGPU:-$P/runs/bin/tailgpu10_bin}
OUT=$1
shift
{
  echo "compare.sh $(date '+%Y-%m-%d %H:%M:%S'), binary $T"
  echo "load: $(uptime | sed 's/.*load averages: //')"
  ps -axo pcpu,comm | awk 'NR>1 && $1 > 100 {n=split($2,a,"/"); print "  busy process:", $1 "% CPU", a[n]}'
  for d in "$@"; do
    echo "=== $(basename $d)"
    $T cpu "$d" 2>&1 | grep -E "^subproblems|^cpu|^gate"
    $T gpu4 "$d" --arena-mb 8000 --chunk 1048576 2>&1 | grep -E "^gpu4 \(|^gate|error"
    $T gpu5 "$d" --arena-mb 8000 --chunk 1048576 2>&1 | grep -E "^gpu5|^gate|error"
  done
  if [ $# -gt 1 ]; then
    cat "$@" > $P/runs/all.dump.tmp
    echo "=== all $# dumps together"
    $T gpu5 $P/runs/all.dump.tmp --arena-mb 12000 --chunk 1048576 2>&1 | grep -E "^subproblems|^gpu5|^gate|error"
    if [ -n "$CPU_THREADS" ]; then
      $T cpu $P/runs/all.dump.tmp --threads $CPU_THREADS 2>&1 | grep -E "^cpu|^gate"
    fi
    rm -f $P/runs/all.dump.tmp
  fi
  echo "end $(date '+%H:%M:%S')"
} > "$OUT" 2>&1
