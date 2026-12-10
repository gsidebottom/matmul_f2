#!/bin/bash
# his search on case I' (exactly 13 rank-one first factors), no certificates, 10 threads, stopped after 240 s
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
cd $S/run
f=$(sed 's/--maxr1 12/--minr1 13 --maxr1 13/' flagsI.txt)
rm -f i13_his.state i13_his.out i13_his.log
/usr/bin/time -l timeout 240 $S/bin/prof7R3b $f --frontier 1 --frontierfile $S/tables/frontier_d1_321.txt --threads 10 --jobsfile jobs012.txt --state i13_his.state --out i13_his.out > i13_his.log 2>&1
echo "EXIT $?" >> i13_his.log
