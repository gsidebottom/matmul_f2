#!/bin/bash
# build.sh : compiles the programs of this folder in place (macOS on Apple silicon, clang, HiGHS from Homebrew):
#   lineenum9vrf      the profile search (lineenum9vrf.cc) with -DNW=1 (IPs of at most 64 labels: the plane raises) and
#                     -DFASTLP (packlp_fast.h, packlp_warm.h); the new search modes are switches of the environment
#                     (WARMX, WXI, FREEX, SKIPX, INHTAU: see the header of lineenum9vrf.cc; run_plane3.sh sets them);
#                     his fallback to HiGHS needs libhighs (HighsInt of 32 bits), which the plane runs here have never
#                     used (PACKLP fallbacks 0)
#   lineenum9m4f      the same search for IPs with a label cap of 4 (plane raises such as 683): lineenum9m4f.cc is
#                     derived here from lineenum9vrf.cc by mk_m4f.py (counted text replacements, after his mk_m4.py)
#   lineenum9vrf4     lineenum9vrf.cc with -DNW=4 (IPs of up to 256 labels: the point searches, 255 labels); the same
#                     LP modes, without the passes of the lookahead that are written for one word
#   test_dual         packlp_w.h's dual simplex against cold solves on random packing LPs
#   lpb/bench_lp      packlp.h's PackLP (in packlp_w.h) against packlp_fast.h on dumped node LPs: the same results, timed
#   lpb/test_warm     packlp_fast.h's warm path (addRow + dualSimplex + verify) against cold solves
#   lpb/test_dualstart  the primal simplex from x = 0 against the dual simplex from x = u that stops at the prune bound
#   lpb/test_warm2    packlp_warm.h (a child's LP from its parent's dictionary) against cold solves on random chains
# HIGHS_LIB: the directory of libhighs (default: Homebrew's lib).  The search includes <bits/stdc++.h> from the shim of
# matmul/r22/tomar_port_2026-12-08/shim.
D=$(cd "$(dirname "$0")" && pwd); SH=$D/../../r22/tomar_port_2026-12-08/shim
H=${HIGHS_LIB:-$(brew --prefix 2> /dev/null)/lib}
[ -e "$H/libhighs.dylib" ] || { echo "no libhighs.dylib in $H (set HIGHS_LIB)"; exit 2; }
set -x
clang++ -O3 -mcpu=native -std=c++17 -pthread -DNW=1 -DFASTLP -I"$SH" -I"$D" "$D/lineenum9vrf.cc" -o "$D/lineenum9vrf" \
  -L"$H" -lhighs -Wl,-rpath,"$H" || exit 3
clang++ -O3 -mcpu=native -std=c++17 -pthread -DNW=4 -DFASTLP -I"$SH" -I"$D" "$D/lineenum9vrf.cc" -o "$D/lineenum9vrf4" \
  -L"$H" -lhighs -Wl,-rpath,"$H" || exit 3
python3 "$D/mk_m4f.py" "$D/lineenum9vrf.cc" "$D/lineenum9m4f.cc" || exit 3
clang++ -O3 -mcpu=native -std=c++17 -pthread -DNW=1 -DFASTLP -I"$SH" -I"$D" "$D/lineenum9m4f.cc" -o "$D/lineenum9m4f" \
  -L"$H" -lhighs -Wl,-rpath,"$H" || exit 3
clang++ -O2 -std=c++17 -I"$D" "$D/test_dual.cc" -o "$D/test_dual" || exit 3
clang++ -O3 -mcpu=native -std=c++17 -I"$D" "$D/lpb/bench_lp.cc" -o "$D/lpb/bench_lp" || exit 3
clang++ -O2 -std=c++17 -I"$D" "$D/lpb/test_warm.cc" -o "$D/lpb/test_warm" || exit 3
clang++ -O2 -std=c++17 -I"$D" "$D/lpb/test_dualstart.cc" -o "$D/lpb/test_dualstart" || exit 3
clang++ -O2 -std=c++17 -I"$D" "$D/lpb/test_warm2.cc" -o "$D/lpb/test_warm2" || exit 3
