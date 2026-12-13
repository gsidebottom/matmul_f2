#!/bin/bash
# Stage 4: the model of the search comes from the verified build (src/ip_build.rs) in examples/ipenum_v.rs.
#   bash compare.sh models    every IP of the route, with the order of the route's run: the verified build accepts
#                             it, and its model equals the one of ipenum's load_model (copied in the driver) in
#                             every field.  The point (--orbit-order 0,3,2,4,5), the 21 large classes (the order in
#                             ../../../classes/runs/full/order_C.chosen), the 66 small classes (o_tighta).
#   bash compare.sh search    the verified build and search against ipenum (../../../classes/ipenum.rs) on the 66
#                             small classes and on class 460, as in ../ipenum_stages_1_3/compare.sh.
#   bash compare.sh nogroup   the same on the 66 small classes with their group removed ("G 0").
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=$P/verus_ckern/target/release/examples/ipenum_v
MODE=$1
model() {  # model NAME IPFILE ORDER-ARGS...
  local name=$1 ip=$2
  shift 2
  local out
  out=$(timeout 600 "$V" "$ip" "$@" --check-model --build-only 2>&1)
  local m=$(echo "$out" | grep '^model:' | sed 's/; read .*//')
  local c=$(echo "$out" | grep '^model check:' | sed 's/ (.*//')
  local verdict=DIFFERENT
  echo "$c" | grep -q 'equal to ipenum' && verdict=equal
  echo "$name: $m | $verdict"
}
if [ "$MODE" = models ]; then
  model point "$P/inputs/e1g/ip/ipns" --orbit-order 0,3,2,4,5
  for f in "$P"/classes/runs/full/order_*.chosen; do
    c=$(basename "$f" .chosen | sed 's/order_//')
    o=$P/$(sed 's|.*tomar_port_2026-12-08/||' "$f")
    model "c$c" "$P/inputs/e1g/ip/hcap/run/c$c/ipns" --order "$o"
  done
  for d in "$P"/inputs/small_classes/ip/c*; do
    model "$(basename "$d")" "$d/ipns" --order "$d/o_tighta"
  done
  echo DONE
  exit 0
fi
T=${TMPDIR:-/tmp}/ipenum_compare4.$$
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
  ver=$(timeout 600 "$V" "$ip" --order "$3" --check-model 2>&1 | grep '^verified' | awk '{print $4, $6}')
  [ -n "$ref" ] && [ "$ref" = "$ver" ] && same=equal
  [ -z "$ref" ] && same=TIMEOUT
  echo "$1 ($(head -1 "$2")): ipenum $ref | verified $ver | $same"
}
for d in "$P"/inputs/small_classes/ip/c*; do
  one "$(basename "$d")" "$d/ipns" "$d/o_tighta"
done
d=$P/inputs/e1g/ip/hcap/run/c460
[ "$MODE" = nogroup ] || one c460 "$d/ipns" "$d/o_tighta"
rm -rf "$T"
echo DONE
