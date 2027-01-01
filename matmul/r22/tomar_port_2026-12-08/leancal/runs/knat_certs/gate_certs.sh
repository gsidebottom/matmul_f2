#!/bin/bash
# gate_certs.sh TMP: the gate of the certificates of emptiness.  leancal --knat --improve --certs on families A
# (class 460, 20,000 leaves) and B (full tensor, 3,000 sets), 5 chunks each, all 10 at once.  For each chunk leancal
# checks that the search by the hints and by the hints with certificates gives the verdict and the node count of
# the scans, and that it reads every certificate.  The node files of the chunks, joined, must equal those of ckern
# (runs/gate).  The certificate files stay in TMP; summary.py counts their records.
set -u
L=$(cd "$(dirname "$0")/../.." && pwd); OUT=$(cd "$(dirname "$0")" && pwd); TMP=$(mkdir -p "$1" && cd "$1" && pwd)
LN=$L/.lake/build/bin/leancal
split -l 4000 -d -a 1 "$L/inputs/q460_20k.a" "$TMP/A_"
split -l 600 -d -a 1 "$L/inputs/ts3k.txt" "$TMP/B_"
for i in 0 1 2 3 4; do
  "$LN" --knat --improve --certs --certs-out "$TMP/A_$i.certs" --nodes-out "$TMP/A_$i.nodes" \
    --target "$L/inputs/q460.t" "$TMP/A_$i" > "$OUT/A_$i.out" 2>&1 &
  "$LN" --knat --improve --certs --certs-out "$TMP/B_$i.certs" --nodes-out "$TMP/B_$i.nodes" \
    "$TMP/B_$i" > "$OUT/B_$i.out" 2>&1 &
done
wait
{
for f in A B; do
  ref=$L/runs/gate/class460_20k.ckern.nodes; [ $f = B ] && ref=$L/runs/gate/full_tensor_3k.ckern.nodes
  cat "$TMP/${f}_0.nodes" "$TMP/${f}_1.nodes" "$TMP/${f}_2.nodes" "$TMP/${f}_3.nodes" "$TMP/${f}_4.nodes" > "$TMP/$f.nodes"
  r=FAIL; cmp -s "$ref" "$TMP/$f.nodes" && r=ok
  echo "family $f: $(wc -l < "$ref") instances, $(awk '{s+=$2} END {print s}' "$ref") nodes (ckern), node files equal: $r"
  grep -h 'search by the hints and certificates' "$OUT/${f}"_?.out | sed 's/^/  /'
done
python3 "$OUT/summary.py" "$TMP"/A_?.certs
python3 "$OUT/summary.py" "$TMP"/B_?.certs
(cd "$TMP" && shasum -a 256 A_?.certs B_?.certs) > "$OUT/certs.sha256"
} | tee "$OUT/gate.txt"
