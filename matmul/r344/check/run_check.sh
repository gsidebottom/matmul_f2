#!/bin/bash
# run_check.sh IN ROUTE : the independent check of S22 and S27 of ../ANALYSIS.md (about 2 minutes on one thread,
# each step at nice 10 with a time limit of 5 minutes); the output goes to out/check.out.
#   IN     the folder with seeded334.tsv and table_v2.tsv of Tomar's search archive
#   ROUTE  the route file of the verified <3,3,4> run (lines "raise C .._L<l>.txt" and "tr A B");
#          matmul/r334/verus334/runs/route/make_route.sh writes it as route.txt
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
IN=${1:?the folder of Tomar inputs}; ROUTE=${2:?the route file}
mkdir -p "$HERE/out"
lim() { perl -e 'alarm shift; exec @ARGV' "$@"; }
one() { echo; echo "##### caps_check.py $*"; lim 300 nice -n 10 python3 -E -u "$HERE/caps_check.py" "$IN" "$ROUTE" "$@"; echo "rc $?"; }
{ date '+%Y-%m-%d %H:%M:%S'
  one 706 24 v23 --sat 21,22,24
  one 706 24 v22 --sat 23,24
  one 706 24 tomar
  one 706 24 tomar --set 412=22 --sat 23,24
  one 689 22 tomar
  one 689 22 tomar --set 594=19,602=19 --sat 15,16,22
  one 690 22 tomar
  one 690 22 tomar --set 594=19,602=19 --sat 15,16,22
  for over in 706=25,594=20,602=20 594=20,602=20; do
    echo; echo "##### weights_check.py $over"
    lim 300 nice -n 10 python3 -E -u "$HERE/weights_check.py" "$IN" "$ROUTE" "$over"; echo "rc $?"
  done
  date '+%Y-%m-%d %H:%M:%S'; } > "$HERE/out/check.out" 2>&1
grep -E "^#####|^HiGHS|^my formula|^possible weights|^caps:|^limits|^rc " "$HERE/out/check.out" | cut -c1-200
