#!/bin/bash
# <2,2,3> through the verified entry point (src/ip_entry.rs, ip_prove), with no change to the verified code.
#
# <2,2,3> is the quotient of <3,3,3> by E, the span of the five matrix units outside the upper left 2x2 block of the
# first factor.  make_ip.py writes an IP for each number of terms R from 1 to 11: the 15 nonzero 2x2 matrices as
# labels, no rows, no group.  Every multiset of R labels is a solution, C(14 + R, R) in all.  For each R the entry
# point lists every solution and gives its instance to the verified kernel.
# - PROVED for R: no multiset of R first factors has a completion on the quotient.  PROVED for every R from 1 to 10
#   says that <2,2,3> has no scheme with 10 terms or fewer, when each term has a nonzero first factor.
# - NOT proved for R = 11: some solutions have a scheme.  The known rank of <2,2,3> is 11.  A run that is not
#   proved keeps no counts, so the script then runs the verified search without --theorem: it counts the solutions
#   with a scheme and writes their first factors to $WORK/rR.hard.
#   bash run.sh [TH]     TH threads (default 4); WORK=<a folder for the IP files and the logs>
# Output: one line for each R, then DONE.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
TH=${1:-4}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/mm223.XXXXXX")}
mkdir -p "$WORK" || exit 1
python3 "$R/make_ip.py" "$WORK" || exit 1
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH"
for r in 1 2 3 4 5 6 7 8 9 10 11; do
  sp=3
  [ "$r" -le 3 ] && sp=1
  /usr/bin/time -p "$V" "$WORK/r$r.ip" --order "$WORK/order.txt" --complete --E 4,32,64,128,256 --maxnodes 1000000 \
      --theorem --split "$sp" --threads "$TH" > "$WORK/r$r.log" 2>&1
  thm=$(grep '^theorem:' "$WORK/r$r.log" | sed 's/^theorem: //; s/ ([0-9.]* s)//')
  src=$WORK/r$r.log
  pat='^verified search on'
  if ! echo "$thm" | grep -q '^PROVED'; then
    /usr/bin/time -p "$V" "$WORK/r$r.ip" --order "$WORK/order.txt" --complete --E 4,32,64,128,256 --maxnodes 1000000 \
        --split "$sp" --threads "$TH" --hard-out "$WORK/r$r.hard" > "$WORK/r$r.search.log" 2>&1
    src=$WORK/r$r.search.log
    pat='^verified completion search'
  fi
  cnt=$(grep "$pat" "$src" | sed 's/[;,()]//g' | awk '{for (i = 1; i <= NF; i++) { if ($i == "refuted" && u == "") u = $(i - 1); if ($i == "SATISFIABLE") s = $(i - 1); if ($i == "over") o = $(i - 1); if ($i == "nodes" && k == "" && $(i - 1) ~ /^[0-9]+$/ && $(i - 2) == "limit") k = $(i - 1) } print u, s, o, k}')
  set -- $cnt
  leaves=$(( ${1:-0} + ${2:-0} + ${3:-0} ))
  want=$(python3 -c 'import math, sys; print(math.comb(14 + int(sys.argv[1]), int(sys.argv[1])))' "$r")
  same="equal to C(14 + R, R)"
  [ "$leaves" = "$want" ] || same="DIFFERENT from C(14 + R, R) = $want"
  echo "R = $r: $leaves solutions, $same | ${1:-?} refuted, ${2:-?} with a scheme, ${3:-?} over the node limit, ${4:-?} nodes of the kernel | $thm | real $(awk '/^real/ {print $2}' "$src") s user $(awk '/^user/ {print $2}' "$src") s"
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
