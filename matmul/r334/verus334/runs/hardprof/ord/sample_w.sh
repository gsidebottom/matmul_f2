#!/bin/bash
# ordinary leaves of class 619: a copy of the run's search program (enum619, ip619.txt, read-only copies) on 24 random
# sub-jobs (job*.txt), each alone on one thread for SECS seconds, its leaves to leaves_*.txt; 2 at a time, nice 10
cd "$(dirname "$0")/w" || exit 2
SECS=${SECS:-20}
export INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2 DRAINFILE=$PWD/STOP
ls job*.txt | sed 's/.txt//' | xargs -P 2 -I{} bash -c 'nice -n 10 timeout -s INT '"$SECS"' ./enum619 ip619.txt --lp 1 20 --sepmode 1 --inherit 1 --lpadd 10 --donate 12 --sibk 4 --threads 1 --frontierfile {}.txt --seed 1 --out leaves_{}.txt > {}.log 2>&1; echo "rc $?" >> {}.log'
echo done > sample_done.txt
