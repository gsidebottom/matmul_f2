#!/bin/bash
# make_orders.sh: for each of the 21 class enumerations, a sample of solutions found with his label order,
# the order "labels that occur least often first" (freq_order.py), and a short run with that order that
# cross-checks the canonicity test against the definition.  Meant to run at background priority.
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
P=$S/classes/prep
B=$S/point/ipenum_h
cd $P
for c in 460 463 420 469 450 451 475 472 465 464 455 471 458 473 456 470 476 454 485 490 487; do
  ipd=$S/e1g/ip/hcap/run/c$c
  case $c in 485|487|490) split=5;; *) split=6;; esac
  [ -s order_$c.txt ] && continue
  IPENUM_THREADS=4 $B search $ipd/ipns --order $ipd/o_tighta --split $split --sample 300 --seed 11 --shuffle \
      --out sol_$c.txt --out-every 3 --time-limit 150 > samp_$c.log 2>&1
  python3 $S/classes/freq_order.py $ipd/ipns sol_$c.txt order_$c.tmp > order_$c.log 2>&1 && mv order_$c.tmp order_$c.txt
  IPENUM_THREADS=4 $B search $ipd/ipns --order order_$c.txt --split $split --sample 40 --seed 12 --shuffle \
      --check-canon 200 --time-limit 90 > chk_$c.log 2>&1
  echo "$c sample: $(grep -c . sol_$c.txt) solutions kept; $(grep '^search:' samp_$c.log | cut -c1-90) | new order: $(grep '^top:' chk_$c.log | awk '{print $2}') jobs; $(grep '^search:' chk_$c.log | cut -c1-80); $(grep 'canonicity cross-checks' chk_$c.log | cut -c1-110)" >> orders_summary.txt
done
echo "DONE $(date '+%H:%M:%S')" >> orders_summary.txt
