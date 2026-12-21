#!/bin/bash
# run_plane3.sh C L ENUM THREADS : run_plane2.sh with the faster search of lp/ (lp/lineenum9vrf: packlp_fast.h, the
# vectorized lookahead, warm starts, free children and the skip test; the switches WARMX, WXI, FREEX, SKIPX and INHTAU
# are set below unless the environment has them), work sharing (--donate 12), and a clean stop: touch STOP in the run's
# folder and the search starts no new job, finishes the started ones and ends; running this script again resumes it.
# The jobs are the lines of frontier3.txt, written by the first run: a resume takes the same list whatever its binary
# and options are, and keeps only the leaves of the jobs that state.txt records as done (exp/keep_done_leaves).
# Below, the notes of run_plane2.sh:
# run_plane2.sh C L ENUM THREADS : one class raise of <3,3,4> (QuotLB(S_C, L + 1) by a search of length L) with
# Tomar's IP writer and search, and our leaf tools. Steps, in runs/raise2/c<C>_L<L>/:
#   1. the IP by his mkipS9 (bounds: the seeded table, with his raised lines and planes one higher; --maxgroup 2048);
#   2. the search by his lineenum9<ENUM> with the options of his table searches, on THREADS threads in jobs at depth 3,
#      resumable (--state); leaves in leaves.txt;
#   3. leafroot --raw: the root step of his completion search on every leaf (the leaves read as his search writes them);
#      the leaves it does not refute go to surv.a;
#   4. csolve --pairsym on surv.a (time limit LEAFSECS a leaf); a SAT leaf means the class cannot be raised to L + 1.
# The result line goes to result.txt. Environment: SECS (time limit of the search, default 21600), LEAFSECS (3600),
# ENUMBIN (another search binary, e.g. lp/lineenum9vrf), LPOPTS (default his "--inherit 0 --lpadd 50"),
# B334 (his search archive unpacked in src/, its programs built in bin/; default ~/projects/rank444-f2-search).
set -u
C=${1:?class}; L=${2:?length}; E=${3:?vr, m4 or m8}; TH=${4:-12}; SECS=${SECS:-21600}; LEAFSECS=${LEAFSECS:-3600}
HERE=$(cd "$(dirname "$0")" && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}
B=$B334/bin; I=$B334/src/search/inputs
D=$HERE/runs/raise2/c${C}_L$L; mkdir -p "$D"; cd "$D" || exit 2
rm -f STOP; export DRAINFILE=$D/STOP; export INHTAU=${INHTAU:-0.5}
# the search modes of lp/lineenum9vrf.cc (see its header): warm starts with perturbation, free children, the lazy skip test
export WARMX=${WARMX:-1} WXI=${WXI:-1e-8} FREEX=${FREEX:-1} SKIPX=${SKIPX:-2}
ENUMBIN=${ENUMBIN:-$HERE/lp/lineenum9vrf}; LPOPTS=${LPOPTS:---inherit 1 --lpadd 10 --donate 12}
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
t0=$(date +%s)
if [ ! -s ip.txt ]; then $B/mkipS9 "$I/seeded334.tsv" "$C" "$L" ip.txt --raise "$RAISE" --maxgroup 2048 > mkip.log 2>&1; rc=$?
  if [ $rc -eq 3 ]; then echo "c$C L=$L MONOTONE: a superspace already has a bound above L" | tee result.txt; exit 0; fi
  [ $rc -ne 0 ] && { echo "c$C L=$L mkipS9 rc=$rc" | tee result.txt; exit 1; }; fi
# the target T mod S (leafq.py with no leaves writes only it)
[ -s qS_c$C.t ] || python3 -I "$HERE/leafq.py" "$I/seeded334.tsv" "$C" /dev/null . > /dev/null
if [ ! -s search.done ]; then
  # the jobs: the nodes at depth 3, kept in frontier3.txt by the first run.  state.txt names a job by its line in that
  # file, and every run takes the jobs from the file (--frontierfile), so a resumed run has the same list whatever its
  # binary and options are (the options can change the list that a search collects; any list from a sound search covers
  # all leaves).
  if [ ! -e frontier3.txt ]; then
    [ -s state.txt ] && { echo "c$C L=$L state.txt without frontier3.txt" | tee result.txt; exit 1; }
    DUMPFRONTIER=frontier3.txt DUMPONLY=1 $ENUMBIN ip.txt --lp 1 $((L-1)) --sepmode 1 $LPOPTS --sibk 4 \
      --threads "$TH" --frontier 3 --seed 1 >> search.log 2>&1
    [ -e frontier3.txt ] || { echo "c$C L=$L no job list" | tee result.txt; exit 1; }
  fi
  if [ -s frontier3.txt ]; then FR="--frontierfile frontier3.txt"; else FR="--frontier 3"; fi   # (an empty list: no node at depth 3)
  if [ -s state.txt ] && [ -s leaves.txt ]; then
    # a resumed search: keep only the leaves of the jobs that state.txt records as done (after a hard stop the jobs that
    # had started run again and would write their leaves twice; after a clean stop this keeps every leaf)
    "$HERE/exp/keep_done_leaves" frontier3.txt state.txt leaves.txt leaves.kept > keep.log 2>&1 \
      || { echo "c$C L=$L keep_done_leaves failed: $(cat keep.log)" | tee result.txt; exit 1; }
    mv leaves.kept leaves.txt; echo "$(date '+%F %T') resume: $(cat keep.log)" >> times.txt
  fi
  echo "$(date '+%F %T') search start" >> times.txt
  # the time limit SECS stops the search cleanly (DRAINAFTER: no new job after SECS); a hard limit of 3 SECS is the last resort
  DRAINAFTER=$SECS timeout $((3*SECS)) $ENUMBIN ip.txt --lp 1 $((L-1)) --sepmode 1 $LPOPTS --sibk 4 --threads "$TH" \
    $FR --seed 1 --state state.txt --out leaves.txt >> search.log 2>&1
  rc=$?; grep -q '^DONE frontier run' search.log && grep 'FINAL' search.log | tail -1 > search.done
  echo "$(date '+%F %T') search end rc $rc" >> times.txt
  if [ ! -s search.done ] && tail -3 search.log | grep -q '^DRAINED'; then echo "c$C L=$L search stopped cleanly by STOP: run this script again to resume" | tee result.txt; exit 3; fi
  [ -s search.done ] || { echo "c$C L=$L search not finished (rc $rc, limit ${SECS}s): $(grep '^t=' search.log | tail -1)" | tee result.txt; exit 1; }
fi
if [ ! -s leafroot.done ]; then
  echo "$(date '+%F %T') leafroot start" >> times.txt
  "$HERE/leafroot" --raw "$I/seeded334.tsv" "$C" qS_c$C.t leaves.txt "$TH" surv.a > leafroot.log 2>&1 \
    || { echo "c$C L=$L leafroot failed" | tee result.txt; exit 1; }
  cp leafroot.log leafroot.done; echo "$(date '+%F %T') leafroot end" >> times.txt
fi
if [ ! -s csolve.done ]; then
  echo "$(date '+%F %T') csolve start" >> times.txt
  "$HERE/csolve" qS_c$C.t surv.a --threads "$TH" --timelimit "$LEAFSECS" --pairsym > csolve.res 2> csolve.log
  awk '{c[$1]++} END{for(k in c) print c[k], k}' csolve.res > csolve.done; echo "$(date '+%F %T') csolve end" >> times.txt
fi
nl=$(sed -n 's/^leaves \([0-9]*\):.*/\1/p' leafroot.log); s=$(grep -c '^SAT' csolve.res); u=$(grep -c '^UNSAT' csolve.res); a=$(grep -c '^ABORT' csolve.res)
if [ "$s" -gt 0 ]; then verdict="NOT RAISED: $s leaves have a completion"; elif [ "$a" -gt 0 ]; then verdict="OPEN: $a leaves over the limit of ${LEAFSECS} s"; else verdict="RAISED to $((L+1))"; fi
echo "c$C L=$L $verdict; search: $(cut -c1-140 search.done); leaves $nl, passed on to csolve $((s+u+a)) (UNSAT $u, SAT $s, ABORT $a); $(( $(date +%s) - t0 )) s" | tee result.txt
