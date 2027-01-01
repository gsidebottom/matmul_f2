#!/bin/bash
# rerun_2027-01-01.sh : the runs that were left open on 2026-12-29 and 2026-12-31, started after the Mac's run of
# class 619 ended (it was stopped on 2027-01-01 at 13:05).  Greg, 2026-12-29: "yes, stop them and rerun after the
# main run ends".
#   1. the 42 pieces, rule off and on, with ./symtest2, the binary of the recorded source (the first runs used
#      ./symtest, built 12 minutes before the recorded source): pieces2_off.txt, pieces2_on.txt
#   2. the first gate, the known completions of 14 plane classes with the variants old and new, with ./symtest2:
#      ub_sym2/res_<class>_<variant>.txt (class 20, whose search did not end in 900 s, is left out)
#   3. the flipped leaves of class 639 with the variants root, s_new, s_root (old and new ended on 2026-12-29)
#   4. the flipped leaves of class 637 with the variants old, new, root, s_new, s_root
#   5. the comparisons: cmp_sym2.py, cmp_ub.py on ub_sym2, planes/cmp_leaves.py on the two classes
# All at nice 10.  Steps 1 and 2 use 4 threads and 4 processes, as the first runs did.  Steps 3 and 4 use GTH
# threads (default 8): the limit of 4 threads held while the Mac ran the raise of class 619, which has ended, and
# the shared load file asks for busy cores with one core left free.  Limits: 3,000 s a run of the pieces, 900 s a
# known completion, 300 s a leaf (wall-clock time), 8 hours a class.  Log: rerun_2027-01-01.log; its last line is
# "ALLDONE" with the number of steps that gave a code other than 0.  Start it from a bash script: a job started
# with & in zsh gets nice 5 more.  No file that this script reads is edited while it runs.
cd "$(dirname "$0")" || exit 2
L=rerun_2027-01-01.log
GTH=${GTH:-8}
bad=0
say() { echo "$(date '+%F %T') $*" >> $L; }
load() { uptime | sed 's/.*load averages*: //'; }
rm -f $L
echo $$ > rerun_2027-01-01.pid
say "start pid $$; GTH $GTH; load $(load); symtest2 sha256 $(shasum -a 256 symtest2 | cut -c1-16); symtest3 sha256 $(shasum -a 256 symtest3 | cut -c1-16)"

# 1. the pieces
rm -f pieces2_off.txt pieces2_off.err pieces2_on.txt pieces2_on.err pieces2_rc.txt
for m in off on; do
  opt=""; [ $m = on ] && opt="--grpsym"
  nice -n 10 timeout 3000 ./symtest2 qS_c619.t pieces_ab.txt --pieces --threads 4 $opt > pieces2_$m.txt 2> pieces2_$m.err
  r=$?; [ $r = 0 ] || bad=$((bad + 1))
  echo "rc $m $r" >> pieces2_rc.txt
  say "1 pieces $m rc $r; load $(load); $(tail -1 pieces2_$m.txt | cut -c1-230)"
done

# 2. the first gate with the recorded source
mkdir -p ub_sym2
rm -f ub_sym2/res_*.txt ub_sym2/res_*.err ub_sym2/cmp_ub.txt
for c in $(grep -v '^20$' ub/classes.txt); do for m in old new; do echo "$c $m"; done; done | \
  xargs -P 4 -L 1 bash -c 'opt=""; [ "$1" = new ] && opt="--grpsym"; f=$(ls ub/ub_c$0_r*.txt); nice -n 10 timeout 1200 ./symtest2 ub/qS_c$0.t $f --ub --timelimit 900 $opt > ub_sym2/res_$0_$1.txt 2> ub_sym2/res_$0_$1.err; echo "rc $?" >> ub_sym2/res_$0_$1.txt'
r=$?; [ $r = 0 ] || bad=$((bad + 1))
say "2 first gate rc $r; load $(load); $(ls ub_sym2 | grep -c '^res_.*\.txt$') result files, $(grep -l '^rc 0$' ub_sym2/res_*.txt | wc -l | tr -d ' ') with rc 0"

# 3. and 4. the flipped leaves
cd planes || exit 2
for v in root s_new s_root; do rm -f flips/c639/ubs_$v.txt flips/c639/ubs_$v.err; done
TH=$GTH timeout 28800 bash run_ubs.sh flips/c639 639 300 "root s_new s_root"
r=$?; [ $r = 0 ] || bad=$((bad + 1))
say "3 class 639 rc $r; load $(load)"
for v in old new root s_old s_new s_root nosym runs; do rm -f flips/c637/ubs_$v.txt flips/c637/ubs_$v.err; done
TH=$GTH timeout 28800 bash run_ubs.sh flips/c637 637 300 "old new root s_new s_root"
r=$?; [ $r = 0 ] || bad=$((bad + 1))
say "4 class 637 rc $r; load $(load)"

# 5. the comparisons
{ echo "# PRE=ubs QUIET=1 python3 cmp_leaves.py flips/c639 flips/c637 ($(date '+%F'))"
  PRE=ubs QUIET=1 python3 cmp_leaves.py flips/c639 flips/c637; } > cmp_2027-01-01.txt 2>&1
say "5 cmp_leaves: $(tail -1 cmp_2027-01-01.txt)"
cd ..
python3 cmp_sym2.py > cmp_sym2.txt 2>&1
r=$?; [ $r = 0 ] || bad=$((bad + 1))
say "5 cmp_sym2 rc $r: $(tail -1 cmp_sym2.txt)"
python3 cmp_ub.py ub_sym2 > ub_sym2/cmp_ub.txt 2>&1
say "5 cmp_ub on ub_sym2: $(tail -1 ub_sym2/cmp_ub.txt)"
say "ALLDONE steps with a code other than 0: $bad; load $(load)"
