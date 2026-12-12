#!/bin/bash
# regate_ab.sh: the binary with the scheme print (admis_bin here) against the binary of the GPU run
# (../gpu_full/admis_bin, built from admis.rs before the print).  Job 515 without the GPU, new and old in turn,
# twice each; then jobs 515 and 5357 with the GPU, new and old.  The flags are those of ../nocap_full/run.sh.
# Each run writes its job log (*.jobs) and its stderr with the lines of /usr/bin/time -l (*.log).
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
KEPT=$P/inputs/tables/kept_C3eDc4d.txt
NEW=$R/admis_bin
OLD=$R/../gpu_full/admis_bin
FLAGS="--order 321 --kmin 14 --typecut --split 5 --complete --dual2 --count-rows $P/admis/runs/lines441.txt --time-limit 900"
run() {  # run NAME BINARY JOBS [EXTRA...]
  local name=$1 bin=$2 jobs=$3; shift 3
  echo "$(date '+%H:%M:%S') $name: load $(sysctl -n vm.loadavg)" >> "$R/regate_ab.launches.txt"
  ps -Ao pid,%cpu,comm -r | awk 'NR > 1 && $2 > 30' | head -5 >> "$R/regate_ab.launches.txt"
  ADMIS_THREADS=2 /usr/bin/time -l "$bin" search "$KEPT" $FLAGS --jobs "$jobs" --job-stats "$R/$name.jobs" "$@" > "$R/$name.log" 2>&1
  echo "$(date '+%H:%M:%S') $name: exit $?" >> "$R/regate_ab.launches.txt"
}
run cpu515_new1 "$NEW" 515 --schemes-out "$R/schemes_found.txt"
run cpu515_old1 "$OLD" 515
run cpu515_new2 "$NEW" 515 --schemes-out "$R/schemes_found.txt"
run cpu515_old2 "$OLD" 515
run gpu_new "$NEW" 515,5357 --gpu --schemes-out "$R/schemes_found.txt"
run gpu_old "$OLD" 515,5357 --gpu
echo "$(date '+%H:%M:%S') all done" >> "$R/regate_ab.launches.txt"
