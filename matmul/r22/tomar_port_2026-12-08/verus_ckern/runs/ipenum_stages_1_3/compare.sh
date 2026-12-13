#!/bin/bash
# The verified search of src/ip_search.rs (examples/ipenum_v.rs) against ipenum (../../../classes/ipenum.rs), on the
# 66 small classes and on plane class 460 (the gate: 10,989,005 nodes and 2,037,189 solutions).
#   bash compare.sh            the IPs as they are (stage 3: with the group)
#   bash compare.sh nogroup    the IPs with their group removed, "G 0" (stage 2)
# Each line: the class, ipenum's nodes and solutions, the verified search's, and whether they are equal.
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
T=${TMPDIR:-/tmp}/ipenum_compare.$$
mkdir -p "$T" || exit 1
(cd "$P/classes" && rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o "$T/ipenum_ref") || exit 1
one() {  # one NAME IPFILE ORDERFILE
  local ip=$2
  if [ "$MODE" = nogroup ]; then
    awk '/^G /{print "G 0"; exit} {print}' "$2" > "$T/$1.nog"
    ip=$T/$1.nog
  fi
  local ref ver same=DIFFERENT
  ref=$(IPENUM_THREADS=1 timeout 600 "$T/ipenum_ref" search "$ip" --order "$3" 2>&1 | grep '^search:' | awk '{print $2, $5}')
  ver=$(timeout 600 "$V" "$ip" --order "$3" 2>&1 | grep '^verified' | awk '{print $4, $6}')
  [ -n "$ref" ] && [ "$ref" = "$ver" ] && same=equal
  [ -z "$ref" ] && same=TIMEOUT
  echo "$1 ($(head -1 "$2")): ipenum $ref | verified $ver | $same"
}
MODE=$1
for d in "$P"/inputs/small_classes/ip/c*; do
  one "$(basename "$d")" "$d/ipns" "$d/o_tighta"
done
d=$P/inputs/e1g/ip/hcap/run/c460
[ "$MODE" = nogroup ] || one c460 "$d/ipns" "$d/o_tighta"
rm -rf "$T"
echo DONE
