#!/bin/bash
# The second part of the measurement of lift mode on class 708 at L = 26 (2026-12-26; not a gate): the leaves of
# the three largest leaf jobs (5794, 6204, 5795: 93% of the 11.87 million leaves).  runs/s9/measure_lift708.sh found
# that their sub-jobs three levels down are almost all empty (90 drawn at random held 1 leaf), so here each job
# gives NB batches of BS sub-jobs drawn at random (seed 20261227, from the sub-job lists of the first part), and each
# batch is one run of the unverified profile search on one thread with the time limit TB s (four batches at a time).
# A batch stands for (sub-jobs of its job) / (NB * BS) of them; a batch over the time limit has only some of its
# leaves and counts in no estimate.  Of the leaves of a batch at most CAP at random go to the unverified leaf checker
# and to the verified completion search in the normal mode without the rule for equal first factors and in lift
# mode (every leaf with the node limit 200,000,000).  Summary: runs/s9/measure_lift708_big.txt.
# usage: [NB=16] [BS=60] [TB=240] [CAP=500] bash runs/s9/measure_lift708_big.sh WORK FIRST_WORK
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
W=${1:?work folder}; P1=${2:?the work folder of measure_lift708.sh}
mkdir -p "$W"; cd "$W" || exit 2
NB=${NB:-16}; BS=${BS:-60}; TB=${TB:-240}; CAP=${CAP:-500}
C8=$R/runs/raise4/c708_L26
LOG=$W/measure.log
note() { echo "$(date '+%H:%M:%S') $*" >> "$LOG"; }
rm -rf batches lv_all.txt lv_index.txt lv?.txt ks_*.out ks_*.err ks_*.time lc.* units.txt summary.err
mkdir -p batches
: > "$LOG"
note "start: NB $NB BS $BS TB $TB CAP $CAP"
for f in enum_u leafcheck_u ksolve_v qS_c708.t big.txt; do cp "$P1/$f" . || exit 2; done
export INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2 SEPSTOP=40 SEPT=1 WTAU=0.1 WDEVEX=1 HOTX=1024 PLANEX=1
LPARGS="--lp 1 25 --sepmode 1 --inherit 1 --lpadd 40 --look 8 --donate 12 --sibk 4 --seed 1"
python3 -I - "$P1" "$NB" "$BS" <<'PY' || { note "FAIL batches"; exit 1; }
import random, sys
p1, nb, bs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rnd = random.Random(20261227)
units = []
for ln in open('big.txt'):
    job = ln.split()[0]
    subs = [l.split()[1] for l in open('%s/sub_%s.txt' % (p1, job)) if l.strip()]
    pick = rnd.sample(subs, nb * bs)
    for k in range(nb):
        uid = 'b%s_%02d' % (job, k)
        open('batches/%s.fr' % uid, 'w').write(''.join('%d %s\n' % (i, p) for i, p in enumerate(pick[k * bs:(k + 1) * bs])))
        units.append('%s %s %d %.6g\n' % (uid, job, bs, len(subs) / (nb * bs)))
open('units.txt', 'w').writelines(units)
print(len(units), 'batches')
PY
note "batches: $(wc -l < units.txt)"
cat > batch_u.sh <<EOF
#!/bin/bash
cd "$W" || exit 2
/usr/bin/time -l -o batches/\$1.time nice -n 10 timeout $TB ./enum_u "$C8/ip.txt" $LPARGS --threads 1 --frontierfile batches/\$1.fr --out batches/\$1.lv > batches/\$1.log 2>&1
echo \$? > batches/\$1.rc
EOF
awk '{print $1}' units.txt | xargs -P 4 -L 1 bash batch_u.sh
note "unverified searches: $(cat batches/*.rc | sort | uniq -c | tr '\n' ' ')rc counts; $(cat batches/*.lv | wc -l) leaves"
python3 -I - "$CAP" <<'PY' || { note "FAIL leaves"; exit 1; }
import os, random, sys
cap = int(sys.argv[1]); rnd = random.Random(20261227)
lv, idx = [], []
for ln in open('units.txt'):
    uid = ln.split()[0]
    p = 'batches/%s.lv' % uid
    ls = [l for l in open(p) if l.strip() and l.endswith('\n')] if os.path.exists(p) else []
    take = ls if len(ls) <= cap else rnd.sample(ls, cap)
    lv += take; idx += [uid + '\n'] * len(take)
open('lv_all.txt', 'w').writelines(lv); open('lv_index.txt', 'w').writelines(idx)
print(len(lv), 'leaves')
PY
note "leaves for the completion searches: $(wc -l < lv_all.txt)"
/usr/bin/time -l -o lc.time nice -n 10 timeout 3600 ./leafcheck_u qS_c708.t --raw "$I/seeded334.tsv" 708 --in lv_all.txt --threads 4 > lc.out 2> lc.log
note "leaf checker rc $?: $(head -1 lc.out | cut -c1-200)"
for s in 0 1 2 3; do awk -v s=$s 'NR % 4 == s' lv_all.txt > lv$s.txt; done
for s in 0 1 2 3; do
  (
    for m in n l; do
      case $m in n) F="--pairsym";; l) F="--lift --pairsym";; esac
      /usr/bin/time -l -o ks_$m$s.time nice -n 10 timeout 5400 ./ksolve_v "$I/seeded334.tsv" 708 lv$s.txt --raw $F --maxnodes 200000000 > ks_$m$s.out 2> ks_$m$s.err
    done
  ) &
done
wait
note "verified completion searches: $(for m in n l; do echo "$m $(cat ks_${m}?.out | grep -c '^UNSAT') UNSAT"; done | tr '\n' ' ')"
python3 -I "$HERE/runs/s9/measure_lift708_big.py" "$W" > "$HERE/runs/s9/measure_lift708_big.txt" 2> summary.err
note "summary rc $?"
note "MEASURE DONE"
