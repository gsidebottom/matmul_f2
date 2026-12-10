#!/bin/bash
# chain5.sh: after chain4: the node LP at shallow depths only (8..13) against production (off) on 26 jobs of the depth-7
# frontier of case II: 24 mid-size jobs drawn from the dive estimates, and the two giants 1848 and 94 that did not
# finish in 1700 s before.  10 threads, 900 s a configuration.
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
R=$S/run; cd $R
log() { echo "$(date +%H:%M:%S) $*" >> $R/chain5.log; }
n=0; until [ -f $R/chain4.done ] || [ $n -ge 1440 ]; do sleep 5; n=$((n+1)); done
log start
for cfg in "8 13" "99 99"; do
  tag=wide_lp_$(echo $cfg | tr ' ' '_')
  f=$(sed "s/--lp 99 99/--lp $cfg/" flagsII.txt)
  rm -f $tag.state $tag.out $tag.log
  /usr/bin/time -l timeout 900 $S/bin/prof7R3h $f --frontier 7 --frontierfile frontII_d7.txt --threads 10 --jobsfile ab_wide2.txt --state $tag.state --out $tag.out > $tag.log 2>&1
  log "lp $cfg exit $? finished jobs $(wc -l < $tag.state 2>/dev/null) nodes $(awk '{n+=$2} END{print n+0}' $tag.state 2>/dev/null)"
done
touch $R/chain5.done; log done
