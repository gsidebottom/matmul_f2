#!/bin/bash
# highs_lp_test.sh (in the container, after run_in_container.sh with the real library): LPs solved by HiGHS itself.
# The search programs take their own LP solver first and HiGHS when it gives up; --highs gives every LP to HiGHS.
# 1. our lp/lineenum9vrf on the first 10 benchmark jobs of class 658 at L = 24: the leaves with our LP solver and with
#    --highs (plain mode, without the warm start) must be the same;
# 2. Tomar's lineenum9m8 on the IP of class 221 at L = 21 (the step of the ladder) with --highs: the 6 leaves of the step.
set -u
cd /work/repo/matmul/r334 || exit 2
H=/work/hl; rm -rf $H; mkdir -p $H
ulimit -s 262144 2> /dev/null
IP=/work/gates/c658/ip.txt
awk 'NR==FNR{j[n++]=$1; next} {l[FNR-1]=$2} END{for(k=0;k<n;k++) print k, l[j[k]]}' lp/bench/jobs10.txt gate/frontier3_c658.txt > $H/fr10.txt
O="--lp 1 20 --sepmode 1 --inherit 1 --lpadd 10 --sibk 4 --threads ${TH:-6} --seed 1"
( export INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2; lp/lineenum9vrf $IP $O --donate 12 --frontierfile $H/fr10.txt --out $H/a.txt > $H/a.log 2>&1; echo "our LP: rc $?" )
lp/lineenum9vrf $IP $O --highs --frontierfile $H/fr10.txt --out $H/b.txt > $H/b.log 2>&1; echo "--highs: rc $?"
sort $H/a.txt > $H/a.s; sort $H/b.txt > $H/b.s
echo "leaves: our LP $(wc -l < $H/a.txt), HiGHS $(wc -l < $H/b.txt)"; cmp $H/a.s $H/b.s && echo "THE SORTED LEAF FILES ARE EQUAL"
for f in a b; do echo "$f: $(grep -E '^FINAL' $H/$f.log | cut -c1-120)"; grep -E '^PACKLP|^LP calls|^lp ' $H/$f.log | cut -c1-200 | head -3; done
D=/work/ladder/s221_L21
/work/rank444/bin/lineenum9m8 $D/ip.txt --lp 1 20 --sepmode 1 --inherit 0 --lpadd 50 --sibk 4 --threads 2 --highs --out $H/m8.txt > $H/m8.log 2>&1; echo "lineenum9m8 --highs: rc $?"
echo "leaves: the step $(wc -l < $D/leaves.txt), with --highs $(wc -l < $H/m8.txt)"; sort $D/leaves.txt | cmp - <(sort $H/m8.txt) && echo "THE SAME LEAVES"
grep -E '^FINAL|^PACKLP|^LP calls' $H/m8.log | cut -c1-200 | head -4
echo "== done $(date '+%F %T')"
