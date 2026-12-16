#!/bin/bash
# The class and a group element for every row of the capacity tables of the route (rowcls.rs): the witnesses that
# the ladder of stage R3 checks (../verus_ckern/PLAN_reduction.md, ../verus_ckern/src/ladder.rs).
#   bash run_rowcls.sh [TH]      TH threads (default 10); WORK=<a folder for the binary and the witness files>
# Writes under WORK/wit: cNNN.wit and point.wit (the rows of the 88 IPs), kept.wit (the 3,781,613 rows of the kept
# table), mono.wit (the classes that lie in a class of larger dimension with at least their bound), points.wit
# (the 511 points) and closure.wit (the subspaces inside the closure classes).  The witness files of the IPs and
# of the kept table are not in the repository (58 MB).  The summaries go to runs/rowcls/: ip_summary.txt,
# kept_summary.txt, mono_summary.txt, points_summary.txt, closure_summary.txt, and copies of mono.wit, points.wit
# and closure.wit.
# Needs the unpacked inputs (../inputs) and class_table.tsv (decode_class_table.py).
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/.." && pwd)
TH=${1:-10}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/rowcls.XXXXXX")}
mkdir -p "$WORK/wit" "$R/runs/rowcls" || exit 1
B=$WORK/rowcls_bin
(cd "$R" && rustc --edition 2021 -O -C target-cpu=native rowcls.rs -o "$B") 2>/dev/null || { echo "cannot build rowcls"; exit 1; }
T=$R/class_table.tsv
O=$R/runs/rowcls
strip() { sed 's/; search [0-9.]* s on [0-9]* threads//'; }
: > "$O/ip_summary.txt"
for d in "$P"/inputs/small_classes/ip/c* "$P"/inputs/e1g/ip/hcap/run/c*; do
  c=$(basename "$d")
  echo "== $c" >> "$O/ip_summary.txt"
  "$B" ip "$T" "$d/ipns" "$(awk '{print $1}' "$d/eb")" "$WORK/wit/$c.wit" --threads "$TH" 2>/dev/null | strip >> "$O/ip_summary.txt"
done
echo "== point" >> "$O/ip_summary.txt"
"$B" ip "$T" "$P/inputs/e1g/ip/ipns" 1 "$WORK/wit/point.wit" --threads "$TH" 2>/dev/null | strip >> "$O/ip_summary.txt"
"$B" kept "$T" "$P/inputs/tables/kept_C3eDc4d.txt" "$WORK/wit/kept.wit" --threads "$TH" 2>/dev/null | strip > "$O/kept_summary.txt"
"$B" mono "$T" "$WORK/wit/mono.wit" 2>/dev/null > "$O/mono_summary.txt"
cp "$WORK/wit/mono.wit" "$O/mono.wit"
"$B" points "$T" "$WORK/wit/points.wit" 2>/dev/null > "$O/points_summary.txt"
"$B" closure "$T" "$P/inputs/tables/kept_C3eDc4d.txt" "$WORK/wit/kept.wit" "$WORK/wit/closure.wit" 2>/dev/null > "$O/closure_summary.txt"
cp "$WORK/wit/points.wit" "$WORK/wit/closure.wit" "$O/"
echo "witness files in $WORK/wit; summaries in $O"
grep -c '^ip:' "$O/ip_summary.txt"
cat "$O/kept_summary.txt" "$O/mono_summary.txt" "$O/points_summary.txt" "$O/closure_summary.txt"
