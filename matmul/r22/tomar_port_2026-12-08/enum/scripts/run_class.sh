#!/bin/bash
# run_class.sh CLASS THREADS OUTDIR [extra lineenum options]: the root jobs of one class context, search only
set -u
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
c=$1; th=$2; out=$3; shift 3
ipd=$S/e1g/ip/hcap/run/c$c
R=$(awk '{print $2}' $ipd/eb)
mkdir -p $out && cd $out && rm -f st.txt run.log done.marker
/usr/bin/time -l timeout 3000 $S/bin/lineenum9qe $ipd/ipns --order $ipd/o_tighta --lp 1 $((R-1)) --sepmode 1 --inherit 0 --lpadd 50 \
  --threads $th --donate 16 --frontierfile $ipd/root5/fr.txt --state st.txt --out /dev/null "$@" > run.log 2>&1
echo "EXIT $?" >> run.log
touch done.marker
