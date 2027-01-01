#!/bin/bash
# ordinary leaves of class 619 (ord/inst_c619.a, from ord/sample.sh and leafq.py): the whole search of each leaf with
# the old rules, the group rule below the root, and also at the root; 4 threads, nice 10
cd "$(dirname "$0")/ord" || exit 2
for m in old new root; do
  opt=""; [ $m = new ] && opt="--grpsym"; [ $m = root ] && opt="--grproot"
  nice -n 10 timeout 3000 ../symtest2 qS_c619.t inst_c619.a --leaves --threads 4 --timelimit 600 $opt > ord_$m.txt 2> ord_$m.err
  echo "rc $m $?" >> ord_rc.txt
done
echo done >> ord_rc.txt
