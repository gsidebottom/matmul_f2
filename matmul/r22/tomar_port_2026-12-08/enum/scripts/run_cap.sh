#!/bin/bash
# run_cap.sh CAP THREADS OUTDIR JOBSFILE [extra options]: sample jobs of a context cap (436, 422) or the point (pt), search only
set -u
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
cap=$1; th=$2; out=$3; jobs=$4; shift 4
ip=$S/e1g/ip
case $cap in
  436) args="$ip/ipc2_436.txt --order $ip/o436_tighta --lp 1 18 --sepmode 1 --inherit 0 --lpadd 50 --frontierfile $ip/fr436_d6.txt" ;;
  422) args="$ip/ipc2_422.txt --order $ip/o422_tighta --lp 1 18 --sepmode 1 --inherit 0 --lpadd 50 --frontierfile $ip/fr422_d6.txt" ;;
  pt)  args="$ip/ipns --order $ip/oP1_tighta --lp 1 19 --sepmode 1 --inherit 1 --inhmax 800 --lpadd 50 --sepskip $ip/skip_P1.txt --frontierfile $ip/fr_Rptc.txt" ;;
esac
mkdir -p $out && cd $out && rm -f st.txt run.log done.marker
/usr/bin/time -l timeout ${TMO:-3000} $S/bin/lineenum9qe $args --threads $th --donate 16 --jobs $jobs --state st.txt --out /dev/null "$@" > run.log 2>&1
echo "EXIT $?" >> run.log
touch done.marker
