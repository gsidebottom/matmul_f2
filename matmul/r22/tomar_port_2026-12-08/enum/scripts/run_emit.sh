#!/bin/bash
# run_emit.sh CTX THREADS OUTDIR [JOBSFILE|-] [extra options]: one context with leaf certificates (gen7 in the worker),
# as the production emitter runs it (kjlib.emit): E1P_LEAFDELEG=66, E1P_EXTBITS=200000, --e1g --e1p e --e1pE <eb> --e1pext.
# CTX: a class number (420..490), 436, 422, or pt.
set -u
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
ctx=$1; th=$2; out=$3; jobs=${4:--}; shift 4 || shift $#
ip=$S/e1g/ip
case $ctx in
  436) args="$ip/ipc2_436.txt --order $ip/o436_tighta --lp 1 18 --sepmode 1 --inherit 0 --lpadd 50 --frontierfile $ip/fr436_d6.txt"; fmt="--e1g"; eb="1,34,80"; ext="--e1pext" ;;
  422) args="$ip/ipc2_422.txt --order $ip/o422_tighta --lp 1 18 --sepmode 1 --inherit 0 --lpadd 50 --frontierfile $ip/fr422_d6.txt"; fmt="--e1g"; eb="1,20,66"; ext="--e1pext" ;;
  pt)  args="$ip/ipns --order $ip/oP1_tighta --lp 1 19 --sepmode 1 --inherit 1 --inhmax 800 --lpadd 50 --sepskip $ip/skip_P1.txt --frontierfile $ip/fr_Rptc.txt"; fmt=""; eb="1"; ext="" ;;
  *)   ipd=$ip/hcap/run/c$ctx; R=$(awk '{print $2}' $ipd/eb); eb=$(awk '{print $1}' $ipd/eb)
       args="$ipd/ipns --order $ipd/o_tighta --lp 1 $((R-1)) --sepmode 1 --inherit 0 --lpadd 50 --frontierfile $ipd/root5/fr.txt"; fmt="--e1g"; ext="--e1pext" ;;
esac
jopt=""; [ "$jobs" != "-" ] && jopt="--jobs $jobs"
mkdir -p $out && cd $out && rm -f st.txt run.log done.marker e_*.e1p e_*.bin e_*.txt
E1P_LEAFDELEG=66 E1P_EXTBITS=200000 /usr/bin/time -l timeout ${TMO:-3000} $S/bin/lineenum9qe $args --threads $th --donate 16 $jopt --state st.txt --out /dev/null \
  $fmt --e1p e --e1pE $eb $ext --e1plimit 16384 --maxrss 120 "$@" > run.log 2>&1
echo "EXIT $?" >> run.log
du -sk . | awk '{print "output kB", $1}' >> run.log
rm -f e_*.e1p e_*.bin        # the certificate streams are not kept
touch done.marker
