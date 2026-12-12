#!/bin/bash
# run_laderman_test.sh: the test of the scheme print of ipenum on instances made from Laderman's scheme
# (make_laderman_ips.py).  Each test runs the new binary (ipenum_bin, with the print) and the binary built from
# ipenum.rs before the print (ipenum_old_bin); the counts of the two must agree.  The new binary writes the schemes
# it finds to NAME.schemes, and check_scheme_lines.py checks them from the text, a third way.
#   NAME           IP                    --E          --split  expected
#   e0_r23_top     lad_r23.ip            0            0        1 solution, completed, label "top"
#   e0_r23_job     lad_r23.ip            0            5        the same, label "job 0"
#   e0_r22         lad_r22.ip            0            5        23 solutions, all refuted, no scheme
#   e1_r22         lad_e1_r22.ip         1            5        1 solution, completed modulo <1>
#   e1_r22_cosets  lad_e1_r22_cosets.ip  1            5        the same with the representatives of the point
#   e12_r21        lad_e12_r21.ip        1,2          5        1 solution, completed modulo <1, 2>
#   e124_r20       lad_e124_r20.ip       1,2,4        5        1 solution, completed modulo <1, 2, 4>
R=$(cd "$(dirname "$0")" && pwd)
cd "$R" || exit 1
python3 -I make_laderman_ips.py . > make_laderman_ips.out || exit 1
run() {  # run NAME IP E SPLIT
  local name=$1 ip=$2 e=$3 split=$4
  rm -f "$name.schemes"
  IPENUM_THREADS=2 timeout 120 ./ipenum_bin search "$ip" --complete --E "$e" --maxnodes 100000000 --split "$split" \
      --schemes-out "$name.schemes" > "$name.new.log" 2>&1
  echo "$name new: exit $?"
  IPENUM_THREADS=2 timeout 120 ./ipenum_old_bin search "$ip" --complete --E "$e" --maxnodes 100000000 --split "$split" \
      > "$name.old.log" 2>&1
  echo "$name old: exit $?"
  for v in new old; do
    echo "  $v: $(grep '^TOTAL' "$name.$v.log")"
    echo "  $v: $(grep '^completion search' "$name.$v.log")"
  done
  echo "  new: $(grep -c '^SCHEME' "$name.new.log") SCHEME lines in the log, $(grep -c '^SCHEME' "$name.schemes") in $name.schemes; $(grep '^gate' "$name.new.log")"
  grep '^SCHEME' "$name.new.log" | cut -c1-110 | sed 's/^/  /'
  if [ -s "$name.schemes" ]; then python3 -I check_scheme_lines.py "$name.schemes" "$ip" | sed 's/^/  check: /'; fi
}
run e0_r23_top lad_r23.ip 0 0
run e0_r23_job lad_r23.ip 0 5
run e0_r22 lad_r22.ip 0 5
run e1_r22 lad_e1_r22.ip 1 5
run e1_r22_cosets lad_e1_r22_cosets.ip 1 5
run e12_r21 lad_e12_r21.ip 1,2 5
run e124_r20 lad_e124_r20.ip 1,2,4 5
