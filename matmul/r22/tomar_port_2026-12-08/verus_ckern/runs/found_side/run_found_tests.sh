#!/bin/bash
# The found side of the verified kernel on instances with known schemes: the tests of ckern's scheme print
# (../../../kernel/runs/scheme_print_2026-12-12, run_tests.sh and regate.sh A) through examples/vs_ckern.rs.
# Each test runs ckern (../../../admis/ckern_lib.rs) and the verified kernel on the same instances; vs_ckern compares
# verdicts and node counts, checks each scheme of the verified kernel against the 729 entries of the target, and
# compares it with ckern's.
#   bash run_found_tests.sh          (from this folder; needs Tomar's repository rank333-f2 in $CLONE or ~/projects)
R=$(cd "$(dirname "$0")" && pwd)
cd "$R" || exit 1
VS=../../target/release/examples/vs_ckern
T=../../../kernel/runs/scheme_print_2026-12-12
C=${CLONE:-$HOME/projects/rank333-f2}/data/checks/controls
run() {  # run NAME INSTFILE [vs_ckern options]
  local name=$1 inst=$2
  shift 2
  local opts="$*"
  echo "== $name: $(basename "$inst") ${opts//$C/\$C}"
  timeout 900 "$VS" "$@" "$inst" > "$name.out" 2>&1
  echo "   exit $?"
  grep -E "^(verdicts|distinct|instances with|schemes of|instance )" "$name.out" | sed 's/^/   /'
}
run lader "$C/lader.a"
run lader_e0 "$C/lader.a" --E 0
for k in 0 1 2 3 4 5 6 7 8 9 10 11; do
  run "pos$k" "$C/pos$k.a" --target "$C/pos$k.t"
done
run la_r23 "$T/la_r23.txt"
run la_drop22 "$T/la_drop22.txt"
run la_e1_r22 "$T/la_e1_r22.txt" --E 1
run la_e1_r22_reps "$T/la_e1_r22_reps.txt" --E 1
run la_e12_r21 "$T/la_e12_r21.txt" --E 1,2
run la_e124_r20 "$T/la_e124_r20.txt" --E 1,2,4
run cap436_hard "$T/cap436_leaves_two_jobs.txt" --E 1,34,80 --maxnodes 300000
echo DONE
