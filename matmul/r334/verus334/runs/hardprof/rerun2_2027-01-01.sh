#!/bin/bash
# rerun2_2027-01-01.sh : after rerun_2027-01-01.sh, on the free machine:
#   1. the flipped leaves of class 639 once more, six variants in one folder (planes/flips/c639b, with copies of
#      the two input files of planes/flips/c639).  Why: the variants old and new of planes/flips/c639 ran on
#      2026-12-29 beside the raise of class 619, and 4 of their leaves were over the limit of 300 s.  Two of those
#      leaves (f17, f6) ended on 2027-01-01 in the variants root, s_new and s_root, which all use the group rule,
#      so these two leaves had no comparison with a search without the rule.
#   2. the variant s_old on the flipped leaves of class 637, so that class 637 has the same six variants.
#   3. planes/cmp_leaves.py on the two folders: planes/cmp_b_2027-01-01.txt
# GTH threads (default 8) at nice 10, 300 s a leaf (wall-clock time), at most 8 hours and 1 hour.
# Log: rerun2_2027-01-01.log, last line "ALLDONE".  Start it from a bash script.  No file that this script reads
# is edited while it runs.
cd "$(dirname "$0")" || exit 2
L="$(pwd)/rerun2_2027-01-01.log"
GTH=${GTH:-8}
say() { echo "$(date '+%F %T') $*" >> "$L"; }
load() { uptime | sed 's/.*load averages*: //'; }
rm -f "$L"
echo $$ > rerun2_2027-01-01.pid
cd planes || exit 2
D=flips/c639b
mkdir -p $D
for v in old new root s_old s_new s_root nosym runs; do rm -f $D/ubs_$v.txt $D/ubs_$v.err; done
cp flips/c639/qS_c639.t flips/c639/flips_c639.txt $D/ || exit 2
say "start pid $$; GTH $GTH; load $(load); symtest3 sha256 $(shasum -a 256 ../symtest3 | cut -c1-16); the two input files sha256 $(cat $D/qS_c639.t $D/flips_c639.txt | shasum -a 256 | cut -c1-16)"
TH=$GTH timeout 28800 bash run_ubs.sh $D 639 300 "old new root s_old s_new s_root"
r1=$?
say "1 class 639 in $D rc $r1; load $(load)"
rm -f flips/c637/ubs_s_old.txt flips/c637/ubs_s_old.err
TH=$GTH timeout 3600 bash run_ubs.sh flips/c637 637 300 "s_old"
r2=$?
say "2 class 637 s_old rc $r2; load $(load)"
{ echo "# PRE=ubs QUIET=1 python3 cmp_leaves.py flips/c639b flips/c637 ($(date '+%F'))"
  PRE=ubs QUIET=1 python3 cmp_leaves.py $D flips/c637; } > cmp_b_2027-01-01.txt 2>&1
say "3 cmp_leaves: $(tail -1 cmp_b_2027-01-01.txt)"
say "ALLDONE rc $r1 $r2; load $(load)"
