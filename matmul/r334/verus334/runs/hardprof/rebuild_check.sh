#!/bin/bash
# rebuild_check.sh OUTDIR : builds symtest.rs and symtest3.rs again with their build lines into OUTDIR (a folder
# outside the repository; it is created), as symtest2 and symtest3, and compares each with the program of that name
# here.  The two must have the same size and differ only in the build identifier (LC_UUID) and in the code signature
# (machocmp.py).  It writes nothing into this folder.  Its output of 2027-01-01 is rebuild_check.txt.
cd "$(dirname "$0")" || exit 2
O=$1; [ -n "$O" ] || { echo "usage: rebuild_check.sh OUTDIR"; exit 2; }
mkdir -p "$O" || exit 2
echo "# bash rebuild_check.sh OUTDIR ($(date '+%F'); $(rustc --version))"
bad=0
for p in "symtest.rs symtest2" "symtest3.rs symtest3"; do
  set -- $p
  nice -n 10 timeout 600 rustc --edition 2021 -O -C target-cpu=native $1 -o "$O/$2" 2> "$O/$2.err"
  echo "$1 -> $2: rustc code $?, $(grep -c -E '^(warning|error)' "$O/$2.err") warnings or errors; sha256 of the program here $(shasum -a 256 $2 | cut -c1-64)"
  python3 machocmp.py $2 "$O/$2" | sed 's/^/  /'
  [ ${PIPESTATUS[0]} = 0 ] || bad=$((bad + 1))
done
echo "programs that differ outside the build identifier and the code signature: $bad"
exit $bad
