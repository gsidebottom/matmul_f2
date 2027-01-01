#!/bin/bash
# run_all.sh WP IN : every computation of ANALYSIS.md but the exact certificates of its section 8.4, one after
# another, each output in out/ (about 35 minutes on one thread; each step at nice 10, without network access, with
# a time limit of 20 minutes).  run_cert.sh WP IN makes and checks the certificates (about 12 minutes).
#   WP   the unpacked repository of Wu and Peng (verify_rectangular_bootstrap.py)
#   IN   the folder with seeded334.tsv and table_v2.tsv of Tomar's search archive
# The plain Python scripts run with -I.  lp344.py, gate_real.py and raise_ip.py need numpy, scipy and PySAT and run
# with -E; raise_ip.py also calls the programs cadical and drat-trim.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
WP=${1:?the repository of Wu and Peng}; IN=${2:?the folder of Tomar inputs}
cd "$HERE" || exit 2
./run.sh gate_lib gate_lib.py "$WP" "$IN"
./run.sh caps caps.py "$WP" "$IN" out/caps.tsv
./run.sh words words.py "$WP" "$IN"
./run.sh five five.py "$WP" "$IN"
./run.sh gate_caps gate_caps.py "$WP" "$IN"
PYFLAG=-E ./run.sh gate_real gate_real.py "$WP" "$IN"
PYFLAG=-E ./run.sh raise_ip raise_ip.py "$WP" "$IN" 706:24 689:22 690:22 618:24 595:22 594:19 602:19 379:18
PYFLAG=-E ./run.sh lp_main lp344.py "$WP" "$IN" main --time 900
for c in B D K L G H I J E F; do PYFLAG=-E ./run.sh lp_$c lp344.py "$WP" "$IN" $c --time 900; done
for r in x5,x6 x1,x3,x5,x6 x1,x3,x5,x7 x1,x3,x6,x7 x1,x3,x5; do
  PYFLAG=-E ./run.sh lp_D_rows_$(echo $r | tr -d ',') lp344.py "$WP" "$IN" D --time 900 --rows $r
done
PYFLAG=-E ./run.sh lp_D_ds lp344.py "$WP" "$IN" D --time 900 --method highs-ds
PYFLAG=-E ./run.sh lp_D_ipm lp344.py "$WP" "$IN" D --time 900 --method highs-ipm
PYFLAG=-E ./run.sh lp_K_ds lp344.py "$WP" "$IN" K --time 900 --method highs-ds
PYFLAG=-E ./run.sh lp_K_ipm lp344.py "$WP" "$IN" K --time 900 --method highs-ipm
grep -H -E '^RESULT|GATE|^rc ' out/*.out | cut -c1-200
