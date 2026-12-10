#!/bin/bash
# runs2.sh: class 460: reasons learned on jobs 2 and 17 (minimised when the search had at most 600 nodes), applied to
# job 16 and to job 0
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
L=$S/leafreasons; R=$S/e1g/run/leaves460; ipd=$S/e1g/ip/hcap/run/c460
cd $L
for t in 16 0; do
  /usr/bin/time -l ./leafreasons_v3 --E 161,68,10 $R/leaves_j$t.txt --ip $ipd/ipns --train $R/train_2_17.txt --min --min-cap 600 --replay 20 > c460_train217_test$t.txt 2> c460_train217_test$t.err
  echo "EXIT $?" >> c460_train217_test$t.txt
done
touch runs2.done
