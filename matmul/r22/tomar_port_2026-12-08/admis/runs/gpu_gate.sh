#!/bin/bash
# gpu_gate.sh BIN OUTDIR NAME JOBS [admis options]: admis (search of case II without the line cap, with the root
# test and the completion search on every set, as runs/nocap_full/run.sh; add --gpu for the GPU) on JOBS, then
# every line of its job log against the job log of the run without the GPU (runs/nocap_full/nocap_full.jobs): all
# fields but the seconds must be equal, and every job must have its line, once.
# JOBS: a range "a,b", or a list "list:j1,j2,...".
BIN=$1; OUT=$2; NAME=$3; JOBS=$4
shift 4
P=/Users/greg/projects/matmul_f2/matmul/r22/tomar_port_2026-12-08
REF=$P/admis/runs/nocap_full/nocap_full.jobs
mkdir -p $OUT
rm -f $OUT/$NAME.jobs
case $JOBS in
  list:*) LIST=${JOBS#list:}; SEL="--jobs $LIST" ;;
  *) LIST=""; SEL="--job-range $JOBS" ;;
esac
/usr/bin/time -l $BIN search $P/inputs/tables/kept_C3eDc4d.txt --order 321 --kmin 14 --typecut --split 5 --complete --dual2 \
    --count-rows $P/admis/runs/lines441.txt $SEL --job-stats $OUT/$NAME.jobs "$@" > $OUT/$NAME.log 2>&1
code=$?
if [ -n "$LIST" ]; then a=-1; b=-1; else a=${JOBS%,*}; b=${JOBS#*,}; fi
awk -v a=$a -v b=$b -v list="$LIST" -v name=$NAME -v code=$code '
  BEGIN { if (list != "") { n = split(list, L, ","); for (i = 1; i <= n; i++) inlist[L[i]] = 1 } }
  NR == FNR { if ((list == "" && $1 >= a && $1 <= b) || ($1 in inlist)) { ref[$1] = $2" "$3" "$4" "$5" "$6" "$8" "$9" "$10" "$11" "$12" "$13" "$14; want++ } next }
  { got[$1]++; k = $2" "$3" "$4" "$5" "$6" "$8" "$9" "$10" "$11" "$12" "$13" "$14
    if (!($1 in ref)) extra++; else if (ref[$1] != k) { diff++; if (diff <= 5) print "DIFFERS job " $1 ": " k " | reference " ref[$1] }
    else same++; nodes += $2; sets += $3; final += $5 }
  END { for (j in ref) if (!(j in got)) missing++
        twice = 0; for (j in got) if (got[j] > 1) twice++
        printf "%s: exit %d; jobs %d of %d with equal lines, %d differ, %d missing, %d not asked for, %d twice; nodes %d, sets %d, final %d; GATE %s\n",
               name, code, same, want, diff + 0, missing + 0, extra + 0, twice, nodes, sets, final, (code == 0 && same == want && diff + missing + extra + twice == 0 ? "ok" : "FAIL") }' \
  $REF $OUT/$NAME.jobs | tee -a $OUT/gates.txt
grep -E "^gpu|^search:|^jobs:|real|ERROR|INCOMPLETE" $OUT/$NAME.log | cut -c1-200
