#!/bin/bash
# Class 406, one of the 66 small classes, as a worked example: its IP through the verified entry point, and its
# solutions listed by ipenum.
# 1. examples/ipenum_v.rs --theorem: the entry point ip_prove (src/ip_entry.rs) on the IP of class 406, with the
#    options of the route (order o_tighta, --E from the file eb, node limit 1,000,000, split 5).
# 2. ../classes/ipenum.rs (not verified), built here, with --out: the vectors of the labels of each solution that
#    the search lists, one line a solution.
# The instance files of the small classes are not in the repository: ../classes/decode_lean_ip.py writes them
# (see ../classes/README.md).
#   bash run.sh [TH]     TH threads (default 4); WORK=<a folder for the ipenum binary and the list of solutions>
# Output: the lines of the entry point, then the lines of ipenum without its orbit table, then the solutions.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
TH=${1:-4}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/c406.XXXXXX")}
D=$P/inputs/small_classes/ip/c406
mkdir -p "$WORK" || exit 1
echo "== the entry point (verified), $TH threads"
"$V" "$D/ipns" --order "$D/o_tighta" --complete --E "$(awk '{print $1}' "$D/eb")" --maxnodes 1000000 --theorem \
    --split 5 --threads "$TH" 2>&1 | sed 's/; read [0-9.]* s, verified build [0-9.]* s//; s/; [0-9.]* s$//; s/ ([0-9.]* s)//g'
echo "== ipenum (not verified): the solutions that the search lists"
(cd "$P/classes" && rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o "$WORK/ipenum_ref") 2>/dev/null || exit 1
IPENUM_THREADS=1 "$WORK/ipenum_ref" search "$D/ipns" --order "$D/o_tighta" --out "$WORK/solutions.txt" 2>&1 \
    | grep -E '^(model|search|TOTAL)' | sed 's/; loaded in [0-9.]* s//; s/, [0-9.]* s wall on 1 threads//'
echo "== the vectors of the labels of each listed solution"
cat "$WORK/solutions.txt"
