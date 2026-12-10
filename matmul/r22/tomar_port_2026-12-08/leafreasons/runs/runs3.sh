#!/bin/bash
# runs3.sh: line class 485 (E = 20,10, 20 terms, 127 functionals): reasons learned on job 328 applied to job 49
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
L=$S/leafreasons; ipd=$S/e1g/ip/hcap/run/c485
cd $L
/usr/bin/time -l ./leafreasons_v3 --E 20,10 c485/leaves_j49.txt --ip $ipd/ipns --train c485/leaves_j328.txt --min --min-cap 600 --replay 20 > c485_train328_test49.txt 2> c485_train328_test49.err
echo "EXIT $?" >> c485_train328_test49.txt
touch runs3.done
