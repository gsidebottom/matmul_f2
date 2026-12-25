#!/bin/bash
# gate/linux_test/run_in_container.sh : a test of the Linux build without the AWS machine and without a download.
# It runs inside a Linux container that has g++, rustc and python3 and no network: it builds a stand-in for the LP
# library (highs_stub.c: the 12 functions of the HiGHS C interface that the programs call; any call that would solve
# an LP ends the program), then Tomar's build.sh, our lp/build_linux.sh and gate/run_gates.sh (TH, CTH from the
# environment).  Everything stays under /work, which the host prepares:
#   /work/repo/matmul/r334   a copy of this folder (git archive COMMIT matmul/r334 | tar -x -C WORK/repo)
#   /work/rank444/src        a copy of the src folder of Tomar's archive
#   /work/stub/highs_stub.c  this folder's file; and this script as /work/run_in_container.sh
# Run of 2026-12-24 on the Mac (runs/gate/handoff_2026-12-24.txt, section 15):
#   docker run --rm --network none --cpus 6 -e TH=6 -e CTH=6 -v WORK:/work rust:1.94-bookworm \
#     bash /work/run_in_container.sh
# A gate that needs an LP of HiGHS fails here with the message of the stand-in; none did in that run.  With the
# stand-in this is no test of the real libhighs.so.1 and no way to run a search.
# With the real library (second run of 2026-12-24, section 18 of that record): when the host has put the file
# highspy/libhighs.so.1 of the wheel highspy 1.15.1 for Linux on aarch64 (PyPI) into WORK/highs/, the builds link it
# as RUNBOOK.md, section 3, says, and after the gates two classes of exp/ladder619.sh run (Tomar's lineenum9m8).
# The search programs, his and ours, take their own LP solver first and HiGHS only when it gives up, so these runs
# may solve no LP with HiGHS: highs_lp_test.sh (this folder; run it in the same container afterwards as
# /work/highs_lp_test.sh) gives every LP to HiGHS.  On the real machine follow RUNBOOK.md, section 3.
set -u
cd /work || exit 2
echo "== $(uname -srm); $(g++ --version | head -1); $(rustc --version); $(python3 --version); awk is $(readlink -f "$(command -v awk)"); $(nproc) cpus"
if [ -e highs/libhighs.so.1 ]; then HD=/work/highs; echo "== the LP library: highs/libhighs.so.1, sha256 $(sha256sum highs/libhighs.so.1 | cut -c1-64)"
else HD=/work/stub; echo "== the LP library: the stand-in"
  gcc -shared -fPIC -O1 -w -o stub/libhighs.so.1 stub/highs_stub.c || { echo "stand-in library: build failed"; exit 2; }; fi
echo "== Tomar's build.sh"; rm -rf rank444/bin
bash rank444/src/search/build.sh /work/rank444/bin $HD > build_tomar.log 2>&1; echo "rc $?: $(tail -1 build_tomar.log | cut -c1-300)"
echo "== lp/build_linux.sh"
CXX=g++ bash repo/matmul/r334/lp/build_linux.sh /work/rank444/bin > build_ours.log 2>&1; echo "rc $?: $(tail -1 build_ours.log | cut -c1-200)"
grep -n -E 'error|warning: unused' build_ours.log | head -10 | cut -c1-200
echo "== gate/run_gates.sh"
cd repo/matmul/r334 && TH=${TH:-6} CTH=${CTH:-6} GPU=0 B334=/work/rank444 bash gate/run_gates.sh /work/gates > /work/gates.out 2>&1; echo "rc $?"
cut -c1-260 /work/gates.out
if [ $HD = /work/highs ]; then
  echo "== exp/ladder619.sh on the classes 132 and 221 (Tomar's lineenum9m8, linked with the real library)"
  STH=${TH:-6} CTH=${CTH:-6} B334=/work/rank444 bash exp/ladder619.sh /work/ladder 132 221 > /work/ladder.out 2>&1; echo "rc $?"
  tail -4 /work/ladder.out | cut -c1-260
  for d in /work/ladder/s*; do [ -d "$d" ] && echo "$(basename "$d"): $(cut -c1-200 "$d/result.txt" 2> /dev/null)"; done
  echo "== HiGHS in the gate runs of the point search: $(grep -h -E '^PACKLP' /work/gates/c707_L25/search.log 2> /dev/null | tail -1 | cut -c1-200)"
fi
echo "== done $(date '+%F %T')"
