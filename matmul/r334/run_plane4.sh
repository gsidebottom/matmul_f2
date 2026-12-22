#!/bin/bash
# run_plane4.sh C L THREADS : one class raise of <3,3,4> (QuotLB(S_C, L + 1) by a search of length L) with the leaf
# checks during the search.  The search (lp/lineenum9vrf, the modes of run_plane3.sh) writes its leaves into a pipe;
# leafcheck reads them and gives every leaf the verdict of csolve --pairsym: the root node and the nodes that are not
# dead on the CPU, the dead-node tests below the root on the GPU (GPU=0: all on the CPU).  No leaf file is kept.
# In runs/raise4/c<C>_L<L>/:
#   ip.txt, qS_c<C>.t, frontier3.txt   the IP (Tomar's mkipS9), the target T mod S, the jobs (the nodes at depth 3)
#   state.txt        a line per finished job (job, nodes, leaves, seconds), appended by leafcheck when every leaf of the
#                    job has its verdict (the search passes the line through the pipe: STATEMARK=1)
#   completions.txt  the leaves with a completion (SAT, with the checked B and C) or over the time limit (ABORT)
#   search.log, leafcheck.log, leafcheck.runs (the counts of every run), times.txt, result.txt (the result line)
# A clean stop: touch STOP in the run's folder (the search starts no new job and finishes the started ones; leafcheck
# does the same when it finds a completion).  Running the script again resumes: the jobs of state.txt are not repeated.
# After a hard stop the jobs without a state line run again, and their leaves are checked again.
# The script runs from a copy of itself and of the two programs in the run's folder, so a later edit or build does not
# touch a run.  Environment: CTH (threads of leafcheck, default 3), GPU (default 1), SECS (after this many seconds the
# search stops cleanly, default 172800; a hard limit at 3 SECS), LEAFSECS (time limit of a leaf on the CPU, default
# 3600), ENUMBIN, LEAFCHECK, LPOPTS, and the search modes WARMX, WXI, FREEX, SKIPX, INHTAU; B334 (Tomar's search
# archive unpacked in src/, its programs built in bin/; default ~/projects/rank444-f2-search).
set -u
C=${1:?class}; L=${2:?length}; TH=${3:-12}; CTH=${CTH:-3}; GPU=${GPU:-1}; SECS=${SECS:-172800}; LEAFSECS=${LEAFSECS:-3600}
if [ -z "${RP4_HERE:-}" ]; then
  HERE=$(cd "$(dirname "$0")" && pwd); D=${RP4_DIR:-$HERE/runs/raise4/c${C}_L$L}; mkdir -p "$D/bin" || exit 2
  cp "$0" "$D/bin/run_plane4.sh" || exit 2
  RP4_HERE=$HERE RP4_DIR=$D exec bash "$D/bin/run_plane4.sh" "$@"
fi
HERE=$RP4_HERE; D=$RP4_DIR
B334=${B334:-$HOME/projects/rank444-f2-search}
B=$B334/bin; I=$B334/src/search/inputs
cd "$D" || exit 2
rm -f STOP; export DRAINFILE=$D/STOP; export INHTAU=${INHTAU:-0.5}
export WARMX=${WARMX:-1} WXI=${WXI:-1e-8} FREEX=${FREEX:-1} SKIPX=${SKIPX:-2}
LPOPTS=${LPOPTS:---inherit 1 --lpadd 10 --donate 12}
cp "${ENUMBIN:-$HERE/lp/lineenum9vrf}" bin/lineenum9vrf.new && mv bin/lineenum9vrf.new bin/lineenum9vrf || exit 2
cp "${LEAFCHECK:-$HERE/leafcheck}" bin/leafcheck.new && mv bin/leafcheck.new bin/leafcheck || exit 2
ENUMBIN=$D/bin/lineenum9vrf; LEAFCHECK=$D/bin/leafcheck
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
  # the jobs: the nodes at depth 3, kept in frontier3.txt by the first run; state.txt names a job by its line there
  if [ ! -e frontier3.txt ]; then
    [ -s state.txt ] && { echo "c$C L=$L state.txt without frontier3.txt" | tee result.txt; exit 1; }
    DUMPFRONTIER=frontier3.txt DUMPONLY=1 $ENUMBIN ip.txt --lp 1 $((L-1)) --sepmode 1 $LPOPTS --sibk 4 \
      --threads "$TH" --frontier 3 --seed 1 >> search.log 2>&1
    [ -e frontier3.txt ] || { echo "c$C L=$L no job list" | tee result.txt; exit 1; }
  fi
  if [ -s frontier3.txt ]; then FR="--frontierfile frontier3.txt"; else FR="--frontier 3"; fi   # (an empty list: no node at depth 3)
  # the pipe; this shell keeps it open for reading and writing, so that neither program waits for the other to open
  # it, and leafcheck sees its end when the search and this shell have closed it
  rm -f leaves.fifo; mkfifo leaves.fifo || exit 2
  exec 9<> leaves.fifo
  GOPT=""; [ "$GPU" = 1 ] && GOPT="--gpu"
  echo "$(date '+%F %T') search and leaf checks start (search $TH threads, leafcheck $CTH threads, GPU $GPU)" >> times.txt
  "$LEAFCHECK" qS_c$C.t --raw "$I/seeded334.tsv" "$C" --in leaves.fifo --threads "$CTH" $GOPT --state state.txt \
    --sat completions.txt --stopfile STOP --timelimit "$LEAFSECS" > leafcheck.out 2>> leafcheck.log 9>&- &
  LP=$!; echo $LP > leafcheck.pid
  STATEMARK=1 DRAINAFTER=$SECS timeout $((3*SECS)) "$ENUMBIN" ip.txt --lp 1 $((L-1)) --sepmode 1 $LPOPTS --sibk 4 --threads "$TH" \
    $FR --seed 1 --state state.txt --out leaves.fifo >> search.log 2>&1 9>&- &
  SP=$!; echo $SP > search.pid     # (the time limit's process; the search is its child)
  # if leafcheck ends before the search, the search has no reader: stop it
  while kill -0 $SP 2> /dev/null; do
    kill -0 $LP 2> /dev/null || { echo "$(date '+%F %T') leafcheck ended before the search: the search is stopped" >> times.txt; kill $SP; break; }
    sleep 2
  done
  wait $SP; rc=$?
  exec 9>&-
  wait $LP; lrc=$?
  rm -f leaves.fifo leafcheck.pid search.pid
  cat leafcheck.out >> leafcheck.runs
  echo "$(date '+%F %T') search end rc $rc, leafcheck end rc $lrc: $(head -1 leafcheck.out | cut -c1-200)" >> times.txt
  [ $lrc -eq 0 ] && grep -q '^FINAL' leafcheck.out || { echo "c$C L=$L leafcheck failed (rc $lrc)" | tee result.txt; exit 1; }
  nj=$(grep -c . frontier3.txt); nd=$(awk '{print $1}' state.txt 2> /dev/null | sort -u | grep -c .)
  if grep -q '^DONE frontier run' search.log && [ "$nd" -eq "$nj" ]; then grep 'FINAL' search.log | tail -1 > search.done; fi
  if [ ! -s search.done ]; then
    if tail -3 search.log | grep -q '^DRAINED'; then echo "c$C L=$L search stopped cleanly ($nd of $nj jobs done): run this script again to resume" | tee result.txt; exit 3; fi
    echo "c$C L=$L search not finished (rc $rc, $nd of $nj jobs done): $(grep '^t=' search.log | tail -1)" | tee result.txt; exit 1
  fi
fi
s=$(grep -c '^SAT' completions.txt 2> /dev/null); a=$(grep -c '^ABORT' completions.txt 2> /dev/null); s=${s:-0}; a=${a:-0}
if [ "$s" -gt 0 ]; then verdict="NOT RAISED: $s leaves have a completion"; elif [ "$a" -gt 0 ]; then verdict="OPEN: $a leaves over the limit of ${LEAFSECS} s"; else verdict="RAISED to $((L+1))"; fi
tot=$(awk '/^leaves /{gsub(/[:,;()]/," "); l+=$2; r+=$10; p+=$13; n+=$21} END{printf "leaves checked %d (refuted at the root %d, passed on %d), nodes of the completion search %d", l, r, p, n}' leafcheck.runs)
echo "c$C L=$L $verdict; search: $(cut -c1-140 search.done); state: $(awk '{n+=$2; l+=$3} END{printf "%d jobs, %d nodes, %d leaves", NR, n, l}' state.txt); $tot; $(( $(date +%s) - t0 )) s" | tee result.txt
