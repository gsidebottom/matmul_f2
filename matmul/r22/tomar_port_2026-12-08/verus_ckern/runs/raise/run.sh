#!/bin/bash
# Stage R2 of PLAN_reduction.md: the raise of a class through raise_prove (src/raise.rs), by the --raise mode of
# examples/ipenum_v.rs.  raise_prove runs the entry point ip_prove and then the three checks of the inputs of the
# raise; RAISED means: on the target <3,3,3>, the bounds R - cap of the rows' spaces give the bound R + 1 of E.
# 1. class 150 (dimension 5, R 16): RAISED to 17 under the bounds of its 65 rows (Tomar's table: 17);
# 2. class 406 (dimension 4, R 18): RAISED to 19 under the bounds of its 372 rows (his table: 19);
# 3. <2,2,3> as the quotient of <3,3,3> by five matrix units (runs/mm223/make_ip.py), R 10: RAISED to 11 with no
#    premise, as its IP has no rows: the rank of <2,2,3> is at least 11 for schemes with nonzero factors;
# 4. the same at R 11: NOT raised (the theorem of the IP fails: some multisets have a scheme).
#   bash run.sh [TH]     TH threads (default 4); WORK=<a folder for the IP files of <2,2,3>>
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
TH=${1:-4}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/raise.XXXXXX")}
mkdir -p "$WORK" || exit 1
python3 "$P/verus_ckern/runs/mm223/make_ip.py" "$WORK" || exit 1
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH"
for c in 150 406; do
  D=$P/inputs/small_classes/ip/c$c
  echo "== class $c"
  "$V" "$D/ipns" --order "$D/o_tighta" --complete --E "$(awk '{print $1}' "$D/eb")" --maxnodes 1000000 --raise \
      --split 5 --threads "$TH" 2>&1 | grep -E '^(verified search|raise:)' | sed 's/ ([0-9.]* s)$//'
done
for r in 10 11; do
  echo "== <2,2,3>, R $r"
  "$V" "$WORK/r$r.ip" --order "$WORK/order.txt" --complete --E 4,32,64,128,256 --maxnodes 1000000 --raise \
      --split 3 --threads "$TH" 2>&1 | grep -E '^(verified search|raise:)' | sed 's/ ([0-9.]* s)$//'
done
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
