#!/bin/bash
# run.sh NAME SCRIPT [ARGS...] : one script of this folder at nice 10, without network access where sandbox-exec
# exists (macOS), with a time limit of 20 minutes; the output goes to out/NAME.out.
# The scripts take the folders of the other repositories as arguments:
#   WP   the unpacked repository of Wu and Peng (verify_rectangular_bootstrap.py)
#   IN   the folder with seeded334.tsv and table_v2.tsv of Tomar's search archive
# Plain Python scripts run with -I.  lp344.py needs numpy and scipy and runs with -E (set PYFLAG=-E).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
NAME=${1:?name}; SCRIPT=${2:?script}; shift; shift
PYFLAG=${PYFLAG:--I}
mkdir -p "$HERE/out"
run() {
  if command -v sandbox-exec > /dev/null 2>&1; then
    sandbox-exec -p '(version 1) (allow default) (deny network*)' "$@"
  else "$@"; fi
}
{ date '+%Y-%m-%d %H:%M:%S'
  if command -v timeout > /dev/null 2>&1; then
    run nice -n 10 timeout 1200 python3 "$PYFLAG" -u "$HERE/$SCRIPT" "$@"
  else
    run nice -n 10 python3 "$PYFLAG" -u "$HERE/$SCRIPT" "$@"
  fi
  echo "rc $?"; date '+%Y-%m-%d %H:%M:%S'; } > "$HERE/out/$NAME.out" 2>&1
tail -3 "$HERE/out/$NAME.out"
