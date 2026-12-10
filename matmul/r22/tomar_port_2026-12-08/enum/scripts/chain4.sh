#!/bin/bash
# chain4.sh: after chain3: the node LP of the rank-22 search (HiGHS) switched on, on jobs 4326 and 1201 of the depth-7
# frontier of case II, 10 threads.  Production has --lp 99 99 (off).
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
R=$S/run; cd $R
log() { echo "$(date +%H:%M:%S) $*" >> $R/chain4.log; }
n=0; until [ -f $S/e1g/run/chain3.done ] || [ $n -ge 1440 ]; do sleep 5; n=$((n+1)); done
log start
for cfg in "99 99" "8 21" "8 13"; do
  tag=lp_$(echo $cfg | tr ' ' '_')
  f=$(sed "s/--lp 99 99/--lp $cfg/" flagsII.txt)
  rm -f $tag.state $tag.out $tag.log
  /usr/bin/time -l timeout 1200 $S/bin/prof7R3h $f --frontier 7 --frontierfile frontII_d7.txt --threads 10 --jobsfile ab2.txt --state $tag.state --out $tag.out > $tag.log 2>&1
  log "lp $cfg exit $? state: $(cat $tag.state 2>/dev/null | tr '\n' ';')"
done
touch $R/chain4.done; log done
