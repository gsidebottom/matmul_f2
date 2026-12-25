#!/bin/bash
# run_plane4.sh C L THREADS : one class raise of <3,3,4> (QuotLB(S_C, L + 1) by a search of length L) with the leaf
# checks during the search.  The search (lp/lineenum9vrf, or lp/lineenum9m4f when a label of the IP may occur four
# times, or lp/lineenum9vrf4 for the 255 labels of a point search; the modes of run_plane3.sh) writes its leaves into
# a pipe; leafcheck reads them and gives every leaf the verdict of csolve --pairsym: the root node and the nodes that
# are not dead on the CPU, the dead-node tests below the root on the GPU (GPU=0: all on the CPU).  No leaf file is
# kept.
# In runs/raise4/c<C>_L<L>/:
#   ip.txt, qS_c<C>.t, frontier3.txt   the IP (Tomar's mkipS9; for the points 707 and 708 ip334, with the classes
#                    of ASSUME one higher, kept in assume.txt), the target T mod S, the jobs (the nodes at depth 3)
#   ip_g0.txt, iptr.log   when the class is equal to its transpose: the IP as first written, and the report of iptr.py,
#                    which adds the transposition to the group of ip.txt (twice the order; TR=0: not used)
#   state.txt        a line per finished job (job, nodes, leaves, seconds), appended by leafcheck when every leaf of the
#                    job has its verdict (the search passes the line through the pipe: STATEMARK=1)
#   completions.txt  the leaves with a completion (SAT, with the checked B and C) or over the time limit (ABORT)
#   search.log, leafcheck.log, leafcheck.runs (the counts of every run), result.txt (the result line),
#   times.txt (the start and the end of every run, and its CPU time: of the search and leafcheck together, and of
#   leafcheck alone as it reports it; the GPU time is in the counts line)
# A clean stop: touch STOP in the run's folder (the search starts no new job and finishes the started ones; leafcheck
# does the same when it finds a completion, except with NOSTOP=1).  Running the script again resumes: the jobs of state.txt are not repeated.
# After a hard stop the jobs without a state line run again, and their leaves are checked again.
# The script runs from a copy of itself and of the two programs in the run's folder, so a later edit or build does not
# touch a run.  Environment: CTH (threads of leafcheck, default 6: a thread without work costs nothing, and when the
# leaves come faster than they are checked the full pipe stops the search; a class whose leaves are costly on the CPU,
# such as 619, wants 12), GAUGE (leafcheck --gauge, see below), GPU (default 1), SECS (after this many
# seconds the search stops cleanly, default 172800; a hard limit at 3 SECS), LEAFSECS (time limit of a leaf on the
# CPU, default 3600), ASSUME (point searches: classes taken one higher, or class=bound, comma-separated; the transpose
# class of each is added), TR (default 1: the transposition in the group), ENUMBIN, LEAFCHECK, LPOPTS, LPBACK (the LP bound
# runs to depth L - LPBACK: default 4 for a plane IP, 1 for a point IP), and the search modes WARMX,
# WXI, FREEX, SKIPX, INHTAU, SEPSTOP, and for a point IP SEPT, WTAU, WDEVEX, HOTX, PLANEX; B334 (Tomar's search archive unpacked in src/, its programs built in bin/; default
# ~/projects/rank444-f2-search); RAISEX (classes above the class at bounds proved by sub_raise.sh, class=bound: the
# rows of these superspaces get the caps of the new bounds; described below); SPLIT (at a resume: the open jobs are
# first cut into sub-jobs SPLIT levels below, see at the job list); LEVELS3 (1: three levels of the completion
# search on the GPU with the rule in its test, see at the options of leafcheck); NOSTOP (1: leafcheck gets no
# --stopfile, so a completion does not stop the search: the run goes to its end and completions.txt has every leaf
# with a completion; for the finer step of a point search, which tests every completion with exp/allcomp.rs).
# The transposition: (a, b, c) -> (a^T, c^T, b^T) fixes T (Tomar's paper, Section 2; his route does not use it), so
# QuotLB(S, k) and QuotLB(S^T, k) are equivalent: the result line of a raise names the class of the transposes too.
set -u
C=${1:?class}; L=${2:?length}; TH=${3:-12}; CTH=${CTH:-6}; GPU=${GPU:-1}; SECS=${SECS:-172800}; LEAFSECS=${LEAFSECS:-3600}
# Linux: the search keeps a large frame in each thread, and glibc gives a thread the soft stack limit (8 MB by
# default); the macOS build gives its threads 256 MB through the bits/stdc++.h stand-in
[ "$(uname -s)" = Linux ] && ulimit -s 262144 2> /dev/null
if [ -z "${RP4_HERE:-}" ]; then
  HERE=$(cd "$(dirname "$0")" && pwd); D=${RP4_DIR:-$HERE/runs/raise4/c${C}_L$L}; mkdir -p "$D/bin" || exit 2
  cp "$0" "$D/bin/run_plane4.sh" || exit 2
  RP4_HERE=$HERE RP4_DIR=$D exec bash "$D/bin/run_plane4.sh" "$@"
fi
HERE=$RP4_HERE; D=$RP4_DIR
B334=${B334:-$HOME/projects/rank444-f2-search}
B=$B334/bin; I=$B334/src/search/inputs
cd "$D" || exit 2
[ -e SPLITTING ] && { echo "c$C L=$L the exchange of the job list by SPLIT was cut off: put back the newest frontier3.before_split<n>.txt and state.before_split<n>.txt as frontier3.txt and state.txt, then remove SPLITTING" | tee result.txt; exit 1; }
rm -f STOP; export DRAINFILE=$D/STOP; export INHTAU=${INHTAU:-0.5}
export WARMX=${WARMX:-1} WXI=${WXI:-1e-8} FREEX=${FREEX:-1} SKIPX=${SKIPX:-2}
cp "${LEAFCHECK:-$HERE/leafcheck}" bin/leafcheck.new && mv bin/leafcheck.new bin/leafcheck || exit 2
LEAFCHECK=$D/bin/leafcheck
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
# with_tp LIST: the classes of the list and the classes of their transposes (his table lists the orbits of G0; two
# classes are transposes of each other, up to G0, when they lie in one class of <3,3,3>: the column cls333).  An
# entry is a class (for ASSUME: its bound one higher) or class=bound
with_tp() { python3 -I - "$I/seeded334.tsv" "$1" <<'PY'
import csv, sys
k = {int(r['idx']): r['cls333'] for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
out = {}
for e in sys.argv[2].split(','):       # c, or c=B (the bound B for the class and for the class of its transposes)
    c, _, b = e.partition('=')
    for d in k:
        if k[d] == k[int(c)]: out[d] = max(out.get(d, ''), b, key=lambda s: int(s or 0))
print(','.join('%d=%s' % (c, out[c]) if out[c] else str(c) for c in sorted(out)))
PY
}
newip=0
if [ ! -s ip.txt ] && { [ "$C" = 707 ] || [ "$C" = 708 ]; }; then
  # a point search: the IP of ip334 (the format of his mkip334.py, from his table).  ASSUME: classes whose bounds are
  # taken one higher (plane raises of ours) and with them the classes of their transposes; the list is kept in
  # assume.txt and goes into the result line
  AOPT=""; [ -n "${ASSUME:-}" ] && { ASSUME=$(with_tp "$ASSUME"); AOPT="--assume-classes $ASSUME"; echo "$ASSUME" > assume.txt; }
  "$HERE/ip334" "$I/seeded334.tsv" "$I/table_v2.tsv" "$C" "$L" ip.txt $AOPT > mkip.log 2>&1 || { echo "c$C L=$L ip334 failed" | tee result.txt; exit 1; }
  newip=1
fi
if [ ! -s ip.txt ]; then
  # RAISEX: classes above the class (superspaces) with bounds that sub_raise.sh has proved, as class=bound; the classes
  # of their transposes get the same bounds; the list is kept in raisex.txt and goes into the result line
  rm -f raisex.txt
  if [ -n "${RAISEX:-}" ]; then RAISEX=$(with_tp "$RAISEX"); echo "$RAISEX" > raisex.txt; RAISE="$RAISE,$RAISEX"; fi
  $B/mkipS9 "$I/seeded334.tsv" "$C" "$L" ip.txt --raise "$RAISE" --maxgroup 2048 > mkip.log 2>&1; rc=$?
  if [ $rc -eq 3 ]; then echo "c$C L=$L MONOTONE: a superspace already has a bound above L" | tee result.txt; exit 0; fi
  [ $rc -ne 0 ] && { echo "c$C L=$L mkipS9 rc=$rc" | tee result.txt; exit 1; }; newip=1
fi
# the transposition: for a class equal to its transpose, iptr.py adds t(a) = P a^T Q (P S^T Q = S) to the group of the
# IP, after it has checked that t keeps every row with its cap (exit 3: the class is not equal to its transpose)
if [ $newip = 1 ] && [ "${TR:-1}" = 1 ]; then
  python3 -I "$HERE/iptr.py" ip.txt "$I/seeded334.tsv" "$C" ip_tr.txt > iptr.log 2>&1; rc=$?
  if [ $rc -eq 0 ]; then mv ip.txt ip_g0.txt && mv ip_tr.txt ip.txt || exit 2
  elif [ $rc -ne 3 ]; then echo "c$C L=$L iptr.py failed: $(tail -1 iptr.log | cut -c1-200)" | tee result.txt; exit 1; fi
  echo "$(date '+%F %T') $(tail -1 iptr.log | cut -c1-240)" >> times.txt
fi
# the search program, by the number of labels and the largest label cap of the IP: up to 64 labels (the planes)
# lineenum9vrf for caps up to 3 and lineenum9m4f for 4 (lp/mk_m4f.py); more labels (the points: 255) lineenum9vrf4
nlab=$(awk 'NR==1{print $4+0; exit}' ip.txt); mcap=$(awk '$1=="C" && $4==1 {if($3>m) m=$3} END{print m+0}' ip.txt)
# the LP options.  A point IP has 416,943 rows that the separation pass of every LP round scans: there the pass goes
# by bit planes (SEPT=1, see lp/lineenum9vrf.cc), the pass of a warm LP ends after 40 violated rows (SEPSTOP), a
# round adds up to 40 rows, a child keeps the rows of its parent's LP with a slack of at most 0.1 (WTAU), and the
# dual simplex takes its leaving row by Devex weights (WDEVEX=1, lp/packlp_warm.h); the leaves are the same
# (runs/gate/point_speed_2026-12-23.txt: 1.9 times as fast as SEPSTOP=20, 20 rows a round and the pass by rows).
# Second round (the same record, part 7): a warm LP looks first at the 1,024 rows that entered LPs at its depth last
# (HOTX), the counts of the rows are kept as bit planes (PLANEX=1), and the lookahead keeps only the rows of the two
# largest kinds (--look 8: 256 rows, not 11,051); the leaves are the same, and the search is 1.9 times as fast again.
# A plane IP has 2,761 rows: the full pass by rows and 10 rows a round, as in the runs before.
# LPBACK: the LP bound runs at the depths 1 to L - LPBACK.  With one to three open slots the lookahead ends most dead
# nodes, and an LP there costs more than it saves: with LPBACK=4 the search of deep sub-jobs of class 683 took 6 to
# 8% less CPU time than with 1, with 1 to 2% more nodes and the same leaves (runs/gate/search_speed_2026-12-23.txt).
# Default: 4 for a plane IP; 1, as before, for a point IP (not measured there).
if [ "$nlab" -gt 64 ]; then export SEPSTOP=${SEPSTOP:-40} SEPT=${SEPT:-1} WTAU=${WTAU:-0.1} WDEVEX=${WDEVEX:-1} HOTX=${HOTX:-1024} PLANEX=${PLANEX:-1}
  LPOPTS=${LPOPTS:---inherit 1 --lpadd 40 --look 8 --donate 12}; LPB=${LPBACK:-1}
else LPOPTS=${LPOPTS:---inherit 1 --lpadd 10 --donate 12}; LPB=${LPBACK:-4}; fi
[ $((L-LPB)) -ge 3 ] || LPB=1
if [ -n "${ENUMBIN:-}" ]; then esrc=$ENUMBIN
elif [ "$nlab" -le 64 ] && [ "$mcap" -le 3 ]; then esrc=$HERE/lp/lineenum9vrf
elif [ "$nlab" -le 64 ] && [ "$mcap" -eq 4 ]; then esrc=$HERE/lp/lineenum9m4f
elif [ "$nlab" -le 256 ] && [ "$mcap" -le 3 ]; then esrc=$HERE/lp/lineenum9vrf4
else echo "c$C L=$L $nlab labels, a label may occur $mcap times: no search program for that" | tee result.txt; exit 1; fi
cp "$esrc" bin/enum.new && mv bin/enum.new bin/enum || exit 2
ENUMBIN=$D/bin/enum; echo "$(date '+%F %T') search program $(basename "$esrc") ($nlab labels, largest label cap $mcap)" >> times.txt
# the target T mod S (leafq.py with no leaves writes only it)
[ -s qS_c$C.t ] || python3 -I "$HERE/leafq.py" "$I/seeded334.tsv" "$C" /dev/null . > /dev/null
if [ ! -s search.done ]; then
  # the jobs: the nodes at depth 3, kept in frontier3.txt by the first run; state.txt names a job by its line there
  newfr=0
  if [ ! -e frontier3.txt ]; then
    [ -s state.txt ] && { echo "c$C L=$L state.txt without frontier3.txt" | tee result.txt; exit 1; }
    DUMPFRONTIER=frontier3.txt DUMPONLY=1 $ENUMBIN ip.txt --lp 1 $((L-LPB)) --sepmode 1 $LPOPTS --sibk 4 \
      --threads "$TH" --frontier 3 --seed 1 >> search.log 2>&1
    [ -e frontier3.txt ] || { echo "c$C L=$L no job list" | tee result.txt; exit 1; }
    newfr=1
  fi
  # SPLIT=K, at a resume only (the job list was there before this run): the jobs without a state line are cut into
  # their sub-jobs K levels below (exp/split_jobs.sh: the nodes of this search at that depth, with this program and
  # these options, so the sub-jobs of a job hold exactly its leaves).  A later stop then loses less, and state.txt
  # shows the progress inside the long jobs.  The lists before the cut stay as frontier3.before_split<n>.txt and
  # state.before_split<n>.txt, and split<n>.txt is the record.  The file SPLITTING marks the exchange of the two
  # lists: a state file read with the other job list would name wrong jobs as done, so a run that finds the mark
  # (an exchange that was cut off) stops at once.
  if [ -n "${SPLIT:-}" ] && [ $newfr = 0 ] && [ -s frontier3.txt ]; then
    [ -s "$HERE/exp/split_jobs.sh" ] || { echo "c$C L=$L SPLIT: no exp/split_jobs.sh beside the tools" | tee result.txt; exit 1; }
    nsp=$(( $(ls split[0-9]*.txt 2> /dev/null | grep -c .) + 1 )); rm -rf split.tmp
    ENUM=$ENUMBIN LPARGS="--lp 1 $((L-LPB)) --sepmode 1 $LPOPTS --sibk 4" TH=$TH bash "$HERE/exp/split_jobs.sh" "$D" "$D/split.tmp" "$SPLIT" \
      > split.out 2>&1 || { echo "c$C L=$L SPLIT failed: $(tail -1 split.out | cut -c1-200)" | tee result.txt; exit 1; }
    touch state.txt; cp frontier3.txt frontier3.before_split$nsp.txt && cp state.txt state.before_split$nsp.txt || exit 2
    touch SPLITTING || exit 2
    cp split.tmp/state.txt state.txt && cp split.tmp/frontier3.txt frontier3.txt && cp split.tmp/split.txt split$nsp.txt || exit 2
    rm -f SPLITTING; rm -rf split.tmp; mv split.out split$nsp.log
    echo "$(date '+%F %T') SPLIT=$SPLIT: $(sed -n 3p split$nsp.txt | cut -c1-200)" >> times.txt
  fi
  if [ -s frontier3.txt ]; then FR="--frontierfile frontier3.txt"; else FR="--frontier 3"; fi   # (an empty list: no node at depth 3)
  # the pipe; this shell keeps it open for reading and writing, so that neither program waits for the other to open
  # it, and leafcheck sees its end when the search and this shell have closed it.  leafcheck gets its reading end
  # from this shell (descriptor 8, opened here before either program starts, passed on as its standard input): with
  # a reading end from the start, a search that ends before leafcheck is ready loses nothing.  (Before 2026-12-22
  # leafcheck opened the pipe by its name: when a search of a second or two had ended and this shell had closed the
  # pipe before that, the leaves in the pipe were gone and leafcheck waited for a writer without end.)
  rm -f leaves.fifo; mkfifo leaves.fifo || exit 2
  exec 9<> leaves.fifo
  exec 8< leaves.fifo
  GOPT=""; [ "$GPU" = 1 ] && GOPT="--gpu"
  # GAUGE: leafcheck --gauge (ccore.rs: the terms with one first factor have their second factors in reduced echelon
  # form).  The rule holds when T mod S has no decomposition with fewer than L terms.  Default: 1 when mkip.log gives
  # the class a seeded bound of at least L (a raise from its bound), else 0.  GAUGE=0 or 1 in the environment decides
  # otherwise (1 for a point at L = 26 rests on Tomar's raise of both points to 26)
  if [ -z "${GAUGE:-}" ]; then lb=$(sed -n 's/.*(dim [0-9]*, lb \([0-9]*\)).*/\1/p' mkip.log 2> /dev/null | head -1)
    GAUGE=0; [ -n "$lb" ] && [ "$lb" -ge "$L" ] && GAUGE=1; fi
  [ "$GAUGE" = 1 ] && GOPT="$GOPT --gauge"
  # LEVELS3=1 (with the GPU and the rule only): leafcheck --levels 3 --gpugauge: a third level of the completion
  # search on the GPU, and the rule for equal first factors in the GPU's test.  The same tree and node counts; made
  # for the costly leaves of class 619 (twice as fast there, no change on the leaves of plane 658).  Default: off
  [ "${LEVELS3:-0}" = 1 ] && [ "$GPU" = 1 ] && [ "$GAUGE" = 1 ] && GOPT="$GOPT --levels 3 --gpugauge"
  # KC: the CPU time (user and system, seconds) of the finished child processes of this shell: bash's "times", second
  # line.  Called in this shell, not in $( ): a subshell has its own count
  kids_cpu() { times > times.tmp; KC=$(awk 'NR==2{s=0; for(i=1;i<=2;i++){split($i,a,/[ms]/); s+=a[1]*60+a[2]} printf "%.0f", s}' times.tmp); rm -f times.tmp; }
  kids_cpu; c0=$KC
  # NOSTOP=1: no --stopfile, so a completion does not stop the search
  SOPT="--stopfile STOP"; [ "${NOSTOP:-0}" = 1 ] && SOPT=""
  echo "$(date '+%F %T') search and leaf checks start (search $TH threads, leafcheck $CTH threads, GPU $GPU, gauge $GAUGE; options of leafcheck:$GOPT$([ -z "$SOPT" ] && echo '; no stop at a completion (NOSTOP=1)'))" >> times.txt
  "$LEAFCHECK" qS_c$C.t --raw "$I/seeded334.tsv" "$C" --in - --threads "$CTH" $GOPT --state state.txt \
    --sat completions.txt $SOPT --timelimit "$LEAFSECS" <&8 > leafcheck.out 2>> leafcheck.log 8<&- 9>&- &
  LP=$!; echo $LP > leafcheck.pid
  exec 8<&-
  STATEMARK=1 DRAINAFTER=$SECS timeout $((3*SECS)) "$ENUMBIN" ip.txt --lp 1 $((L-LPB)) --sepmode 1 $LPOPTS --sibk 4 --threads "$TH" \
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
  kids_cpu
  echo "$(date '+%F %T') CPU time of the search and leafcheck together: $((KC - c0)) s; leafcheck: $(grep '^end t=' leafcheck.log | tail -1)" >> times.txt
  [ $lrc -eq 0 ] && grep -q '^FINAL' leafcheck.out || { echo "c$C L=$L leafcheck failed (rc $lrc)" | tee result.txt; exit 1; }
  nj=$(grep -c . frontier3.txt); nd=$(awk '{print $1}' state.txt 2> /dev/null | sort -u | grep -c .)
  if grep -q '^DONE frontier run' search.log && [ "$nd" -eq "$nj" ]; then grep 'FINAL' search.log | tail -1 > search.done; fi
  if [ ! -s search.done ]; then
    if tail -3 search.log | grep -q '^DRAINED'; then echo "c$C L=$L search stopped cleanly ($nd of $nj jobs done): run this script again to resume" | tee result.txt; exit 3; fi
    echo "c$C L=$L search not finished (rc $rc, $nd of $nj jobs done): $(grep '^t=' search.log | tail -1)" | tee result.txt; exit 1
  fi
fi
# (distinct ABORT lines: a job that ran again after a hard stop wrote the line of its leaf a second time)
s=$(grep -c '^SAT' completions.txt 2> /dev/null); a=$(grep '^ABORT' completions.txt 2> /dev/null | sort -u | grep -c .); s=${s:-0}; a=${a:-0}
if [ "$s" -gt 0 ]; then verdict="NOT RAISED: $s leaves have a completion"; elif [ "$a" -gt 0 ]; then verdict="OPEN: $a leaves over the limit of ${LEAFSECS} s"; else verdict="RAISED to $((L+1))"
  tpc=$(with_tp "$C"); [ "$tpc" != "$C" ] && verdict="$verdict, and with it the class of its transposes (classes $tpc)"; fi
[ -s assume.txt ] && verdict="$verdict, IF the bounds of the classes $(cat assume.txt) are one higher than in Tomar's table"
[ -s raisex.txt ] && verdict="$verdict, WITH the classes above it at the bounds of sub_raise.sh ($(cat raisex.txt))"
tot=$(awk '/^leaves /{gsub(/[:,;()]/," "); l+=$2; r+=$10; p+=$13; n+=$21} END{printf "leaves checked %d (refuted at the root %d, passed on %d), nodes of the completion search %d", l, r, p, n}' leafcheck.runs)
echo "c$C L=$L $verdict; search: $(cut -c1-140 search.done); state: $(awk '{n+=$2; l+=$3} END{printf "%d jobs, %d nodes, %d leaves", NR, n, l}' state.txt); $tot; $(( $(date +%s) - t0 )) s" | tee result.txt
