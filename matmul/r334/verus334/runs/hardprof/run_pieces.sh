#!/bin/bash
# the 42 pieces (pieces_ab.txt) with the group rule off (must give the recorded counts) and on; 4 threads, nice 10
cd "$(dirname "$0")" || exit 2
for m in off on; do
  opt=""; [ $m = on ] && opt="--grpsym"
  nice -n 10 timeout 3000 ./symtest qS_c619.t pieces_ab.txt --pieces --threads 4 $opt > pieces_$m.txt 2> pieces_$m.err
  echo "rc $m $?" >> pieces_rc.txt
done
echo done >> pieces_rc.txt
