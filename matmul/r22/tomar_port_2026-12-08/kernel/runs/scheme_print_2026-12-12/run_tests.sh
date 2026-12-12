#!/bin/bash
# run_tests.sh: the test of the scheme print of ckern on satisfiable instances.  Each test runs the new binary
# (ckern_bin, with the print) and the binary built from ckern.rs before the print (ckern_old_bin); their node files
# (--nodes-out: verdict and nodes per instance) must be equal.  The new binary writes the schemes it finds to
# NAME.schemes, and check_scheme_lines.py checks them from the text, a third way, with the first factors against the
# instance line.
#   NAME             instances                       options               expected
#   lader            Tomar's control lader.a         (target <3,3,3>)      satisfiable, 32 nodes (runs/positive_controls_13.out)
#   lader_e0         the same                        --E 0                 the same
#   pos0 .. pos11    his controls posK.a             --target posK.t       satisfiable, his 12 quotients
#   la_r23           la_r23.txt                      (target <3,3,3>)      satisfiable
#   la_drop22        la_drop22.txt (23 lines)        (target <3,3,3>)      all unsatisfiable, no scheme
#   la_e1_r22        la_e1_r22.txt                   --E 1                 satisfiable modulo <1>
#   la_e1_r22_reps   la_e1_r22_reps.txt              --E 1                 the same, other representatives
#   la_e12_r21       la_e12_r21.txt                  --E 1,2               satisfiable modulo <1, 2>
#   la_e124_r20      la_e124_r20.txt                 --E 1,2,4             satisfiable modulo <1, 2, 4>
# The controls are read from a clone of Tomar's repository (CLONE, default ~/projects/rank333-f2).
R=$(cd "$(dirname "$0")" && pwd)
cd "$R" || exit 1
C=${CLONE:-$HOME/projects/rank333-f2}/data/checks/controls
python3 -I make_laderman_instances.py . > make_laderman_instances.out || exit 1
run() {  # run NAME INSTFILE [ckern options]
  local name=$1 inst=$2
  shift 2
  rm -f "$name.schemes"
  CKERN_THREADS=2 timeout 120 ./ckern_bin "$@" --maxnodes 100000000 --nodes-out "$name.new.nodes" \
      --schemes-out "$name.schemes" "$inst" > "$name.new.log" 2>&1
  local en=$?
  CKERN_THREADS=2 timeout 120 ./ckern_old_bin "$@" --maxnodes 100000000 --nodes-out "$name.old.nodes" \
      "$inst" > "$name.old.log" 2>&1
  local eo=$?
  local same=DIFFERENT
  cmp -s "$name.new.nodes" "$name.old.nodes" && same=equal
  echo "$name: exit new $en old $eo; node files $same: $(sort "$name.new.nodes" | uniq -c | awk '{printf "%s%s x %s %s", (NR>1?", ":""), $1, $2, $3}')"
  echo "  new: $(grep '^instances' "$name.new.log")"
  echo "  old: $(grep '^instances' "$name.old.log")"
  echo "  new: $(grep -c '^SCHEME' "$name.new.log") SCHEME lines in the log, $(grep -c '^SCHEME' "$name.schemes") in $name.schemes; $(grep '^gate' "$name.new.log" | cut -c1-40)..; $(grep '^schemes found' "$name.new.log")"
  grep '^SCHEME' "$name.new.log" | cut -c1-120 | sed 's/^/  /'
  if [ -s "$name.schemes" ]; then python3 -I check_scheme_lines.py "$name.schemes" "$inst" | sed 's/^/  check: /'; fi
}
run lader "$C/lader.a"
run lader_e0 "$C/lader.a" --E 0
for k in 0 1 2 3 4 5 6 7 8 9 10 11; do
  run pos$k "$C/pos$k.a" --target "$C/pos$k.t"
done
run la_r23 la_r23.txt
run la_drop22 la_drop22.txt
run la_e1_r22 la_e1_r22.txt --E 1
run la_e1_r22_reps la_e1_r22_reps.txt --E 1
run la_e12_r21 la_e12_r21.txt --E 1,2
run la_e124_r20 la_e124_r20.txt --E 1,2,4
echo DONE
