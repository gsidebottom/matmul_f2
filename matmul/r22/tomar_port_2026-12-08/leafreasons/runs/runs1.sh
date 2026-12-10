#!/bin/bash
# runs1.sh: class 460 (plane class, E = 161,68,10, 19 terms): learning inside one job, then reasons learned on two
# jobs applied to a third and a fourth
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
L=$S/leafreasons; R=$S/e1g/run/leaves460; ipd=$S/e1g/ip/hcap/run/c460
cd $L
/usr/bin/time -l ./leafreasons_v3 --E 161,68,10 $R/leaves_j16.txt --ip $ipd/ipns --learn --min --replay 20 > c460_j16_learn.txt 2> c460_j16_learn.err
echo "EXIT $?" >> c460_j16_learn.txt
/usr/bin/time -l ./leafreasons_v3 --E 161,68,10 $R/leaves_j16.txt --ip $ipd/ipns --train $R/train_2_17.txt --min --replay 20 > c460_train217_test16.txt 2> c460_train217_test16.err
echo "EXIT $?" >> c460_train217_test16.txt
touch runs1.done
