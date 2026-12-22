#!/bin/bash
# ab24.sh IP NAME... : the search on an IP of length 24 (as restrict.py writes it) with each order (ord/NAME.txt;
# "default" = no order file); ENUM: the search (default ../../lp/lineenum9vrf)
ENUM=${ENUM:-../../lp/lineenum9vrf}
ip=$1; shift
for o in "$@"; do
  if [ "$o" = default ]; then OF=""; else OF="--order ord/$o.txt"; fi
  s=$(date +%s)
  INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2 timeout 1500 $ENUM $ip $OF --lp 1 23 --sepmode 1 --inherit 1 --lpadd 10 --sibk 4 --threads 2 --seed 1 --frontier 3 --out /dev/null > ab_tmp.log 2>&1
  rc=$?
  nodes=$(grep -E '^depth hist' ab_tmp.log | sed 's/depth hist: //' | tr ' ' '\n' | awk '{s+=$1} END{print s}')
  printf '%-22s %-10s rc %d nodes %12s leaves %9s lps %10s  %4d s\n' "$ip" "$o" $rc "$nodes" "$(grep -E '^DONE' ab_tmp.log | sed -E 's/.*leaves ([0-9]+).*/\1/')" "$(grep -E '^warm LPs' ab_tmp.log | sed -E 's/warm LPs ([0-9]+).*/\1/')" $(( $(date +%s) - s ))
done
