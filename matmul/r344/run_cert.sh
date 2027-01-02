#!/bin/bash
# run_cert.sh WP IN : the exact certificates of ANALYSIS.md, section 8.4, with their gates, and the gate of the
# proofs of the rows (ROWS.md), one step after another (about 14 minutes on one thread; each step at nice 10,
# without network access, with a time limit of 20 minutes; each output in out/).
#   WP   the unpacked repository of Wu and Peng (verify_rectangular_bootstrap.py)
#   IN   the folder with seeded334.tsv and table_v2.tsv of Tomar's search archive
# cert_check.py, cert_gates.py and rows344.py use the standard library only and run with -I.  The scripts that
# call HiGHS or count with numpy (cert_find.py, cert_lean.py, gate_exact.py, gate_rows.py, gate_proofs.py) run
# with -E.
# The script ends with the list of what each step must show and what it shows, and with the status 0 only if every
# line is as expected.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
WP=${1:?the repository of Wu and Peng}; IN=${2:?the folder of Tomar inputs}
cd "$HERE" || exit 2
mkdir -p out
# a gate must start clean: no output of an earlier run is left
rm -f out/cert_*.txt out/attempt_*.txt out/cert_find_*.out out/cert_check_*.out out/cert_gates_*.out \
      out/cert_lean_*.out out/gate_exact.out out/gate_rows.out out/gate_proofs.out out/run_cert.out
date '+started %Y-%m-%d %H:%M:%S' > out/run_cert.out

find_()    { PYFLAG=-E ./run.sh "cert_find_$1" cert_find.py "$WP" "$IN" "$1" "$2" > /dev/null; }
attempt_() { PYFLAG=-E ./run.sh "cert_find_$1" cert_find.py "$WP" "$IN" "$1" "$2" --attempt > /dev/null; }
check_()   { ./run.sh "cert_check_$1" cert_check.py "$WP" "$IN" "$2" "$3" > /dev/null; }

# 1. case D: the certificate, its check, and the changed certificates
find_ D out/cert_D.txt
check_ D D out/cert_D.txt
./run.sh cert_gates_D cert_gates.py "$WP" "$IN" D out/cert_D.txt > /dev/null
# 2. the control at length 31, where no decomposition exists
find_ gate31 out/cert_gate31.txt
check_ gate31 gate31 out/cert_gate31.txt
./run.sh cert_gates_gate31 cert_gates.py "$WP" "$IN" gate31 out/cert_gate31.txt > /dev/null
# 3. two programs that have a feasible point: two real decompositions in exact arithmetic; the finder must write
#    no certificate for them.  (With --attempt HiGHS needs more than its 10 minutes at these lengths.)
PYFLAG=-E ./run.sh gate_exact gate_exact.py "$WP" "$IN" > /dev/null
for c in real47 real48; do
  find_ $c out/cert_$c.txt
done
# 4. two cases at length 32 that are feasible in floating point (S28): the finder writes its best attempt, and
#    the checker must reject it
for c in B main; do
  attempt_ $c out/attempt_$c.txt
  check_ $c $c out/attempt_$c.txt
done
# 5. case K (as D without S21), and a certificate of case K that uses fewer parts of the program
find_ K out/cert_K.txt
check_ K K out/cert_K.txt
PYFLAG=-E ./run.sh cert_lean_K cert_lean.py "$WP" "$IN" K out/cert_K_lean.txt > /dev/null
check_ K_lean K out/cert_K_lean.txt
# 6. the rows in fractions are the rows that lp344.py gives to HiGHS
PYFLAG=-E ./run.sh gate_rows gate_rows.py "$WP" "$IN" > /dev/null
# 7. the proofs of the rows (ROWS.md): their formulas are the rows of the programs, and their facts hold on real
#    decompositions
PYFLAG=-E ./run.sh gate_proofs gate_proofs.py "$WP" "$IN" > /dev/null

# what each step must show
bad=0
expect() {   # expect NAME PATTERN : out/NAME.out must have a line with the pattern
  if grep -q -E "$2" "out/$1.out"; then echo "as expected       $1: $(grep -E "$2" "out/$1.out" | head -1 | cut -c1-150)"
  else echo "NOT AS EXPECTED   $1: no line with: $2"; bad=1; fi
}
absent() {   # absent FILE : the file must not exist
  if [ -e "$1" ]; then echo "NOT AS EXPECTED   the file $1 exists"; bad=1; else echo "as expected       no file $1"; fi
}
{
  expect cert_check_D '^RESULT: the certificate HOLDS'
  expect cert_gates_D '^GATE passed'
  expect cert_gates_D '^one multiplier removed: the checker rejects ([0-9]+) of the \1 changed'
  expect cert_check_gate31 '^RESULT: the certificate HOLDS'
  expect cert_gates_gate31 '^GATE passed'
  expect gate_exact '^GATE passed'
  for c in real47 real48; do
    expect cert_find_$c '^RESULT: the program is FEASIBLE in floating point \(t = 0 within 1e-7\): no certificate'
    absent out/cert_$c.txt
  done
  for c in B main; do
    expect cert_find_$c '^RESULT: the program is FEASIBLE in floating point; the attempt has .* which is >= 0'
    expect cert_check_$c '^RESULT: the certificate is REJECTED: \(c\) fails'
  done
  expect cert_check_K '^RESULT: the certificate HOLDS'
  expect cert_check_K_lean '^RESULT: the certificate HOLDS'
  expect gate_rows '^GATE passed'
  expect gate_proofs '^GATE passed'
  if [ $bad = 0 ]; then echo "ALL AS EXPECTED"; else echo "SOME LINE IS NOT AS EXPECTED"; fi
  date '+ended %Y-%m-%d %H:%M:%S'
} >> out/run_cert.out         # no pipe here: a pipe would run the lines in a subshell and lose the status
cat out/run_cert.out
exit $bad
