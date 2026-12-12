#!/bin/bash
# gate.sh OUTDIR: build ckern (../kernel/ckern.rs), ckern_root (ref/ckern_root.rs) and leancal, run them on the
# instance families, and compare verdicts and node counts instance by instance (the node files must be equal).
# Extra family when Q460_ALL names the file q460.a of Tomar's class 460 (the leaves of the first 4 jobs).
set -u
L=$(cd "$(dirname "$0")" && pwd); OUT=$1; mkdir -p "$OUT" "$L/bin"
rustc --edition 2021 -O -C target-cpu=native "$L/../kernel/ckern.rs" -o "$L/bin/ckern" || exit 1
rustc --edition 2021 -O -C target-cpu=native "$L/ref/ckern_root.rs" -o "$L/bin/ckern_root" || exit 1
(cd "$L" && lake build leancal NativeCheck > "$OUT/lake_build.txt" 2>&1) || { echo "lake build failed"; exit 1; }
LN=$L/.lake/build/bin/leancal; CK=$L/bin/ckern; CR=$L/bin/ckern_root; T460=$L/inputs/q460.t
fam() { # name ckern-args.. -- instances
  name=$1; shift; args=(); while [ "$1" != "--" ]; do args+=("$1"); shift; done; inst=$2
  CKERN_THREADS=1 "$CK" ${args[@]+"${args[@]}"} --nodes-out "$OUT/$name.ckern.nodes" "$inst" > "$OUT/$name.ckern.out" 2>&1
  "$LN" ${args[@]+"${args[@]}"} --nodes-out "$OUT/$name.leancal.nodes" "$inst" > "$OUT/$name.leancal.out" 2>&1
  r=FAIL; cmp -s "$OUT/$name.ckern.nodes" "$OUT/$name.leancal.nodes" && r=ok
  echo "$name: $(wc -l < "$OUT/$name.ckern.nodes") instances, $(awk '{s+=$2} END {print s}' "$OUT/$name.ckern.nodes") nodes (ckern), node files equal: $r"
}
famroot() { # name target-args.. -- instances
  name=$1; shift; args=(); while [ "$1" != "--" ]; do args+=("$1"); shift; done; inst=$2
  "$CR" ${args[@]+"${args[@]}"} "$inst" > "$OUT/$name.ckern_root.nodes" 2> "$OUT/$name.ckern_root.out"
  "$LN" --root ${args[@]+"${args[@]}"} --nodes-out "$OUT/$name.leancal_root.nodes" "$inst" > "$OUT/$name.leancal_root.out" 2>&1
  r=FAIL; cmp -s "$OUT/$name.ckern_root.nodes" "$OUT/$name.leancal_root.nodes" && r=ok
  echo "$name (root test first): $(grep -c root "$OUT/$name.ckern_root.nodes") refuted by the root test, $(awk '{s+=$2} END {print s}' "$OUT/$name.ckern_root.nodes") nodes in the rest, node files equal: $r"
}
{
fam class460_20k --target "$T460" -- "$L/inputs/q460_20k.a"
fam full_tensor_3k -- "$L/inputs/ts3k.txt"
famroot class460_20k --target "$T460" -- "$L/inputs/q460_20k.a"
famroot full_tensor_3k -- "$L/inputs/ts3k.txt"
if [ -n "${Q460_ALL:-}" ]; then fam class460_all --target "$T460" -- "$Q460_ALL"; fi
} | tee "$OUT/gate.txt"
# keep one node file a family when the two are equal; for family C (2.5 MB a file) only the sha256 of both
cd "$OUT"
for f in *.leancal.nodes *.leancal_root.nodes; do
  r=${f/.leancal/.ckern}
  if [ -f "$r" ] && cmp -s "$f" "$r"; then rm "$f"; fi
done
if [ -f class460_all.ckern.nodes ] && [ ! -f class460_all.leancal.nodes ]; then
  shasum -a 256 class460_all.ckern.nodes > class460_all.nodes.sha256 && rm class460_all.ckern.nodes
fi
