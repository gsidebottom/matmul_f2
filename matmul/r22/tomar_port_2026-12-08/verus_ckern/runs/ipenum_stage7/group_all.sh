#!/bin/bash
# Stage 7: the verified check of the group (src/ip_orbit.rs, GroupCheck::check) on all 88 IP files of the route: the
# point (E = <1>, --orbit-order 0,3,2,4,5), the 21 large classes (the order of their route run) and the 66 small classes
# (his order o_tighta).  examples/ipenum_v.rs --theorem --group-only finds the witnesses of every group element of the
# model and the verified check tests them: the element is the lift of a permutation of the file that keeps the rows
# with their capacities, and a symmetry of the quotient target maps the value of each element to that of its image.
# Output: one line a file, then DONE.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
one() {  # one NAME IPNS E ORDER-OPTIONS...
  local nm=$1 ipns=$2 e=$3
  shift 3
  local out
  out=$(/usr/bin/time -p "$V" "$ipns" "$@" --complete --E "$e" --theorem --group-only 2>&1)
  local rc=$?
  echo "$nm: $(echo "$out" | grep '^group:' | sed 's/^group: //') | exit $rc | $(echo "$out" | awk '/^real/ {print "real " $2 " s"}')"
}
echo "start $(date '+%Y-%m-%d %H:%M:%S')"
one point "$P/inputs/e1g/ip/ipns" 1 --orbit-order 0,3,2,4,5
for d in "$P"/inputs/e1g/ip/hcap/run/c*; do
  c=$(basename "$d")
  one "large/$c" "$d/ipns" "$(awk '{print $1}' "$d/eb")" --order "$(cat "$P/classes/runs/full/order_${c#c}.chosen")"
done
for d in "$P"/inputs/small_classes/ip/c*; do
  one "small/${d##*/}" "$d/ipns" "$(awk '{print $1}' "$d/eb")" --order "$d/o_tighta"
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
