#!/bin/bash
# The benchmark gate of stage S3: the verified profile search with the LP oracle (oracle/src/bin/ipsearch.rs) on the
# 60 benchmark jobs of class 658 at L = 24 (../lp/bench/jobs60.txt, lines of ../gate/frontier3_c658.txt), against
# the unverified search ../lp/lineenum9vrf with the options of ../gate/run_gates.sh: the same leaves (78,165), the
# leaf count of every job, and the CPU cycles of both (one thread each, /usr/bin/time -l).  Then both again with the
# settings of ../run_plane4.sh (--tuned here).
# usage: bash runs/s3/bench60.sh [WORK]
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
OUT=$HERE/runs/s3/bench60.txt
K=$HERE/oracle/target/release/ipsearch
say() { echo "$*" | tee -a "$OUT"; }
: > "$OUT"
say "S3, the 60 benchmark jobs of class 658 at L = 24, $(date '+%Y-%m-%d %H:%M'); load average $(uptime | sed 's/.*averages: //')"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
# the program of this run, frozen (a build during the run must not change it)
cp "$K" "$W/ipsearch" || exit 2; K=$W/ipsearch
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
"$B/mkipS9" "$I/seeded334.tsv" 658 24 ip.txt --raise "$RAISE" --maxgroup 2048 > mkip.log 2>&1 || { say "FAIL mkipS9"; exit 1; }
cp "$R/gate/frontier3_c658.txt" frontier3.txt
rm -f st_ref.txt
/usr/bin/time -l "$R/lp/lineenum9vrf" ip.txt --lp 1 20 --sepmode 1 --inherit 1 --lpadd 10 --donate 12 --sibk 4 --threads 1 --seed 1 \
  --frontierfile frontier3.txt --jobs "$R/lp/bench/jobs60.txt" --state st_ref.txt --out lv_ref.txt > ref.log 2>&1
/usr/bin/time -l "$K" ip.txt frontier3.txt "$R/lp/bench/jobs60.txt" --out lv_v.txt --state st_v.txt > v.log 2>&1
num() { grep "$2" "$1" | awk '{print $1}'; }
nr=$(grep -c . lv_ref.txt); nv=$(grep -c . lv_v.txt)
same=$(cmp -s <(sort lv_ref.txt) <(sort lv_v.txt) && echo yes || echo NO)
jobs=$(python3 -I - st_v.txt st_ref.txt <<'PY'
import sys
a = {int(l.split()[0]): (int(l.split()[1]), int(l.split()[2])) for l in open(sys.argv[1])}
b = {int(l.split()[0]): (int(l.split()[1]), int(l.split()[2])) for l in open(sys.argv[2])}
print('jobs %d, with the leaf count of the unverified search %d; nodes verified %d, unverified %d' % (
    len(a), sum(1 for k in a if k in b and a[k][1] == b[k][1]), sum(v[0] for v in a.values()), sum(v[0] for v in b.values())))
PY
)
say "leaves: verified $nv, unverified $nr; the same set: $same; $jobs"
say "$(grep '^jobs' v.log)"
say "oracle: $(grep '^oracle' v.log | sed 's/oracle: //')"
cv=$(num v.log "cycles elapsed"); cr=$(num ref.log "cycles elapsed"); iv=$(num v.log "instructions retired"); ir=$(num ref.log "instructions retired")
say "cycles: verified $cv, unverified $cr, ratio $(echo "scale=3; $cv / $cr" | bc); instructions: verified $iv, unverified $ir, ratio $(echo "scale=3; $iv / $ir" | bc)"
# the second pair: the settings of ../run_plane4.sh on both sides (the warm LP, the free child, the rows of a child by
# slack; SKIPX=2 of the unverified search has no counterpart in the oracle)
rm -f st_reft.txt
WARMX=1 WXI=1e-8 FREEX=1 INHTAU=0.5 SKIPX=2 /usr/bin/time -l "$R/lp/lineenum9vrf" ip.txt --lp 1 20 --sepmode 1 --inherit 1 --lpadd 10 --donate 12 --sibk 4 --threads 1 --seed 1 \
  --frontierfile frontier3.txt --jobs "$R/lp/bench/jobs60.txt" --state st_reft.txt --out lv_reft.txt > reft.log 2>&1
/usr/bin/time -l "$K" ip.txt frontier3.txt "$R/lp/bench/jobs60.txt" --out lv_vt.txt --state st_vt.txt --tuned > vt.log 2>&1
nvt=$(grep -c . lv_vt.txt); samet=$(cmp -s <(sort lv_ref.txt) <(sort lv_vt.txt) && echo yes || echo NO); samert=$(cmp -s <(sort lv_ref.txt) <(sort lv_reft.txt) && echo yes || echo NO)
say "the tuned settings: leaves verified $nvt, the same set: $samet (unverified tuned: $samert)"
say "$(grep '^jobs' vt.log)"
say "oracle: $(grep '^oracle' vt.log | sed 's/oracle: //')"
cvt=$(num vt.log "cycles elapsed"); crt=$(num reft.log "cycles elapsed"); ivt=$(num vt.log "instructions retired"); irt=$(num reft.log "instructions retired")
say "cycles, tuned: verified $cvt, unverified $crt, ratio $(echo "scale=3; $cvt / $crt" | bc); instructions: verified $ivt, unverified $irt, ratio $(echo "scale=3; $ivt / $irt" | bc)"
if [ "$nv" = 78165 ] && [ "$same" = yes ] && grep -q "failed their check 0 " v.log && [ "$nvt" = 78165 ] && [ "$samet" = yes ] && grep -q "failed their check 0 " vt.log; then say "S3 BENCHMARK PASSED (78,165 leaves, the leaves of the unverified search, in both settings)"; else say "S3 BENCHMARK FAILED"; fi
