#!/bin/bash
# chain2.sh: waits until the stress variants on the 8 leaves of class 663 with a completion (c663_L24/sat8) and the
# flipped leaves of class 595 have ended, then runs the flipped leaves of classes 639 and 637 on 3 threads, variants
# old new root s_new s_root (s_old, the dearest, left out: every sound variant must give the same classes, so old is
# the reference); each run at most 300 s a leaf, the whole chain at most 8 hours; writes flips/chain2.txt.
cd "$(dirname "$0")" || exit 2
L=flips/chain2.txt
echo "$(date '+%F %T') waiting" >> $L
until grep -q '^done' c663_L24/sat8/runs.txt 2>/dev/null && grep -q '^done' flips/c595/ubs_runs.txt 2>/dev/null; do sleep 20; done
echo "$(date '+%F %T') start" >> $L
for c in 639 637; do
  TH=3 timeout 28800 bash run_ubs.sh flips/c$c $c 300 "old new root s_new s_root"
  echo "$(date '+%F %T') c$c rc $?" >> $L
done
echo "$(date '+%F %T') ALL2DONE" >> $L
