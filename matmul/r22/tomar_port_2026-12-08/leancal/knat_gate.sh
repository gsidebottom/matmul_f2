#!/bin/bash
# knat_gate.sh OUTDIR: the search of Leancal/KNat.lean (leancal --knat, compiled) on families A and B of gate.sh;
# its node files must equal those of ckern in runs/gate (made by gate.sh).  Keeps the outputs, and a node file only
# when it differs.
set -u
L=$(cd "$(dirname "$0")" && pwd); OUT=$1; mkdir -p "$OUT"; LN=$L/.lake/build/bin/leancal
fam() { # name ckern-node-file leancal-args..
  name=$1; ref=$2; shift 2
  "$LN" --knat "$@" --nodes-out "$OUT/$name.knat.nodes" > "$OUT/$name.knat.out" 2>&1
  r=FAIL; cmp -s "$ref" "$OUT/$name.knat.nodes" && r=ok && rm "$OUT/$name.knat.nodes"
  echo "$name: $(wc -l < "$ref") instances, $(awk '{s+=$2} END {print s}' "$ref") nodes (ckern), node files equal: $r"
}
{
fam class460_20k "$L/runs/gate/class460_20k.ckern.nodes" --target "$L/inputs/q460.t" "$L/inputs/q460_20k.a" &
fam full_tensor_3k "$L/runs/gate/full_tensor_3k.ckern.nodes" "$L/inputs/ts3k.txt" &
wait
} | tee "$OUT/gate.txt"
