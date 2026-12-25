#!/bin/bash
# build_linux.sh HIGHS_DIR : compiles the programs of the pilot on Linux (aarch64 or x86-64) for a machine without a
# GPU: the three search programs of this folder (as build.sh does on macOS, without its tests), and in the folder
# above leafcheck, csolve, ip334 and exp/oneleaf with rustc.  leafcheck takes lcgpu_none.rs there: every leaf is
# checked on the CPU.
#   HIGHS_DIR  a directory with libhighs.so.1 (HighsInt of 32 bits): the bin folder that the build.sh of Tomar's
#              archive made has a copy.  The search calls HiGHS when its own LP solver gives up (rare: one LP in the
#              point search of class 707 at L = 25).
#   CXX        the C++ compiler (default: clang++ when it is installed, else g++); <bits/stdc++.h> comes with
#              libstdc++, so the stand-in of matmul/r22/.../shim is not used.
# On aarch64 the NEON paths of the search are used, as on Apple silicon.  On x86-64 the plain paths are used; they were
# tested on macOS only (a build with -U__ARM_NEON gave the 78,165 leaves of the 60 benchmark jobs of plane 658, 21%
# slower).  run_plane4.sh raises the stack limit on Linux: the search keeps a large frame in each thread.
set -u
H=${1:?the directory of libhighs.so.1}
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/.." && pwd)
[ -e "$H/libhighs.so.1" ] || { echo "no libhighs.so.1 in $H"; exit 2; }
if [ -z "${CXX:-}" ]; then if command -v clang++ > /dev/null; then CXX=clang++; else CXX=g++; fi; fi
case "$(uname -m)" in aarch64|arm64) MF="-mcpu=native";; *) MF="-march=native";; esac
LK="-L$H -l:libhighs.so.1 -Wl,-rpath,$H"
set -x
$CXX -O3 $MF -std=c++17 -pthread -DNW=1 -DFASTLP -I"$D" "$D/lineenum9vrf.cc" -o "$D/lineenum9vrf" $LK || exit 3
$CXX -O3 $MF -std=c++17 -pthread -DNW=4 -DFASTLP -I"$D" "$D/lineenum9vrf.cc" -o "$D/lineenum9vrf4" $LK || exit 3
python3 "$D/mk_m4f.py" "$D/lineenum9vrf.cc" "$D/lineenum9m4f.cc" || exit 3
$CXX -O3 $MF -std=c++17 -pthread -DNW=1 -DFASTLP -I"$D" "$D/lineenum9m4f.cc" -o "$D/lineenum9m4f" $LK || exit 3
( cd "$R" && rustc --edition 2021 -O -C target-cpu=native leafcheck.rs -o leafcheck \
  && rustc --edition 2021 -O -C target-cpu=native csolve.rs -o csolve \
  && rustc --edition 2021 -O -C target-cpu=native ip334.rs -o ip334 \
  && rustc --edition 2021 -O -C target-cpu=native exp/oneleaf.rs -o exp/oneleaf ) || exit 3
set +x
n=0; for f in "$D/lineenum9vrf" "$D/lineenum9vrf4" "$D/lineenum9m4f" "$R/leafcheck" "$R/csolve" "$R/ip334" "$R/exp/oneleaf"; do [ -x "$f" ] && n=$((n+1)); done
echo "built $n of 7 programs with $CXX"
[ $n -eq 7 ]
