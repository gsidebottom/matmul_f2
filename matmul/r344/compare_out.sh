#!/bin/bash
# compare_out.sh NEW COMMITTED : compare the outputs of a new run (folder NEW) with the outputs of a commit (folder
# COMMITTED), file by file.  Dates and durations are taken out first.  A file of COMMITTED that is missing or empty
# in NEW is an error, and so is a file that differs.  The exit status is 0 only if there is no error.
#
# Its use for a run from a clean copy of a commit (see ANALYSIS.md, section 11):
#   git archive COMMIT matmul/r344 matmul/r334/exp/wupeng/wp_lp.py matmul/r334/runs/gate/wupeng_counting/test_ours.out \
#       matmul/r334/gate/low_planes.txt matmul/r334/runs/ub matmul/r334/runs/gate/point708_completions_2026-12-25.txt \
#       | tar -xf - -C CLEAN
#   cd CLEAN/matmul/r344 && mv out out_committed      # every output must be made again
#   ./run_all.sh WP IN ; ./run_cert.sh WP IN
#   ./compare_out.sh out out_committed
set -u
NEW=${1:?the folder of the new outputs}; OLD=${2:?the folder of the committed outputs}
[ -d "$NEW" ] && [ -d "$OLD" ] || { echo "no such folder"; exit 2; }
norm() {
  sed -E 's/20[0-9]{2}-[0-9]{2}-[0-9]{2} [0-9]{2}:[0-9]{2}:[0-9]{2}/DATE/g; s/[0-9]+(\.[0-9]+)? s([^a-zA-Z0-9]|$)/N s\2/g' "$1"
}
bad=0; same=0; bytes=0; total=0
for f in $(ls "$OLD"); do
  total=$((total+1))
  a="$OLD/$f"; b="$NEW/$f"
  if [ ! -s "$b" ]; then echo "MISSING OR EMPTY in the new run: $f"; bad=1; continue; fi
  if cmp -s "$a" "$b"; then bytes=$((bytes+1)); continue; fi
  if diff <(norm "$a") <(norm "$b") > /dev/null; then same=$((same+1))
  else
    echo "DIFFERENT: $f ($(diff <(norm "$a") <(norm "$b") | grep -c '^[<>]') lines; < committed, > new)"
    diff <(norm "$a") <(norm "$b") | grep '^[<>]' | head -8 | cut -c1-230
    bad=1
  fi
done
for f in $(ls "$NEW"); do [ -e "$OLD/$f" ] || echo "in the new run only: $f"; done
echo "$total committed outputs: $bytes equal byte for byte, $same equal but for dates and durations, $((total-bytes-same)) missing or different"
exit $bad
