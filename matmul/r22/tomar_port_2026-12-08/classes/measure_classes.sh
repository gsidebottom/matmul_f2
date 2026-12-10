#!/bin/bash
# measure_classes.sh: for each of the 21 class enumerations, a random sample of jobs with the completion search inside
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
cd $S/classes
for c in 420 450 451 454 455 456 458 460 463 464 465 469 470 471 472 473 475 476 485 487 490; do
  ipd=$S/e1g/ip/hcap/run/c$c
  E=$(awk '{print $1}' $ipd/eb)
  case $c in 485|487|490) split=5; lim=150;; *) split=6; lim=30;; esac
  IPENUM_THREADS=10 /usr/bin/time -l $S/point/ipenum_k search $ipd/ipns --order $ipd/o_tighta --split $split --sample 600 --seed 1 --shuffle \
     --complete --E $E --maxnodes 3000000 --time-limit $lim > m_$c.log 2>&1
  echo "$c $(grep '^top:' m_$c.log | awk '{print $2}') $(grep '^search:' m_$c.log | awk '{print $2, $5}') $(grep ' user' m_$c.log | awk '{print $3}') $(grep '^completion' m_$c.log | sed 's/[^0-9 ]//g' | awk '{print $1, $2, $3, $4}') $(grep -c INCOMPLETE m_$c.log)"
done
echo DONE
