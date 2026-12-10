#!/bin/bash
# A/B on the MIS depth range: jobs 4326 and 1201 of the depth-7 frontier of case II, 10 threads
cd /private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar/run
for cfg in "4 21" "4 16"; do
  tag=$(echo $cfg | tr ' ' '_')
  f=$(sed "s/--mis 4 21/--mis $cfg/" flagsII.txt)
  rm -f ab_$tag.state ab_$tag.out
  /usr/bin/time -l /private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar/bin/prof7R3b $f --frontier 7 --frontierfile frontII_d7.txt --threads 10 --jobsfile ab2.txt --state ab_$tag.state --out ab_$tag.out > ab_$tag.log 2>&1
  echo "mis $cfg done: $(cat ab_$tag.state | tr '\n' ';')"
done
