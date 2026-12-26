#!/bin/bash
# A measurement of lift mode on class 708 at L = 26 (2026-12-26; not a gate, it proves nothing): the node counts of
# the leaves in lift mode against the normal mode, how many pass 2,000,000 nodes, what the completion search costs
# in each mode, and what the verified profile search costs against the unverified one.  The input is the main
# session's search of class 708 at L = 26 (../runs/raise4/c708_L26, read only: its job list frontier3.txt, its
# per-job counts state.txt, its IP, its search program and its leaf checker).  There only 225 of the 128,174 jobs
# have a leaf, and the three largest (5794, 6204, 5795) hold 93% of the 11.87 million leaves, each about ten hours
# of one thread.  So the sample is made of units:
#  - sub-jobs: NSUB of the sub-jobs KSUB levels below each of those three jobs, drawn at random (seed 20261226); the
#    sub-jobs of a job hold exactly its leaves, so a sub-job stands for (sub-jobs of its job) / NSUB of them;
#  - small jobs: every job with a leaf and under 10 s in state.txt, and 15 drawn at random from those of 10 to 100 s.
# Each unit: the unverified profile search alone on one thread (the run's program and settings, time limit TSUB s);
# of its leaves at most CAP at random go to the completion searches: the unverified leaf checker with the run's
# settings, and the verified completion search (examples/ksolve_v.rs) in three modes, every leaf with the node
# limit 200,000,000: normal without the rule for equal first factors (--pairsym, the setting of the leaf checker),
# lift mode (--lift --pairsym, the setting of a lift step), normal with the rule (--pairsym --gauge, the setting of a
# normal raise).  The first NVER sub-jobs of each large job also go through the verified profile search
# (oracle/src/bin/ipsearch.rs with the settings of a point raise: --tuned --point --lp 1 25; time limit TVER s).
# CPU from /usr/bin/time -l, as the Mac is shared.  Summary: runs/s9/measure_lift708.txt (measure_lift708.py).
# usage: [NSUB=30] [NVER=8] [KSUB=3] [TSUB=150] [TVER=400] [CAP=2000] bash runs/s9/measure_lift708.sh WORK
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
W=${1:?work folder}; mkdir -p "$W"; cd "$W" || exit 2
NSUB=${NSUB:-30}; NVER=${NVER:-8}; KSUB=${KSUB:-3}; TSUB=${TSUB:-150}; TVER=${TVER:-400}; CAP=${CAP:-2000}
C8=$R/runs/raise4/c708_L26
LOG=$W/measure.log
note() { echo "$(date '+%H:%M:%S') $*" >> "$LOG"; }
rm -rf units sub_*.txt dump_*.log roots_*.txt big.txt small.txt units.txt ver.txt lv_all.txt lv_index.txt lv?.txt ks_*.out ks_*.err ks_*.time lc.* summary.err
mkdir -p units
: > "$LOG"
note "start: NSUB $NSUB NVER $NVER KSUB $KSUB TSUB $TSUB TVER $TVER CAP $CAP"
cp "$C8/bin/enum" ./enum_u && cp "$C8/bin/leafcheck" ./leafcheck_u && cp "$C8/qS_c708.t" . || exit 2
( cd "$HERE" && cargo build -j 3 --release --offline --example ksolve_v > "$W/build_ks.log" 2>&1 ) || { note "FAIL build ksolve_v"; exit 1; }
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build_or.log" 2>&1 ) || { note "FAIL build oracle"; exit 1; }
cp "$HERE/target/release/examples/ksolve_v" . && cp "$HERE/oracle/target/release/ipsearch" . || exit 2
# the settings of ../run_plane4.sh for a point IP
export INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2 SEPSTOP=40 SEPT=1 WTAU=0.1 WDEVEX=1 HOTX=1024 PLANEX=1
LPARGS="--lp 1 25 --sepmode 1 --inherit 1 --lpadd 40 --look 8 --donate 12 --sibk 4 --seed 1"
# 1. the large jobs and the small jobs
python3 -I - "$C8/state.txt" "$C8/frontier3.txt" <<'PY' || { note "FAIL jobs"; exit 1; }
import random, sys
st = [l.split() for l in open(sys.argv[1]) if l.strip()]
fr = {int(l.split()[0]): l.split()[1] for l in open(sys.argv[2]) if l.strip()}
J = [(int(a), int(b), int(c), float(d)) for a, b, c, d in st]
lj = sorted([j for j in J if j[2] > 0], key=lambda j: -j[2])
open('big.txt', 'w').writelines('%d %s %d %.1f\n' % (j[0], fr[j[0]], j[2], j[3]) for j in lj[:3])
small = [j for j in lj if j[3] < 10]
mid = sorted([j for j in lj if 10 <= j[3] < 100])
small += random.Random(20261226).sample(mid, 15)
open('small.txt', 'w').writelines('%d %s %d %.1f\n' % (j[0], fr[j[0]], j[2], j[3]) for j in small)
PY
while read -r job pre lv sec; do
  echo "$pre" > roots_$job.txt
  DUMPFRONTIER=sub_$job.txt DUMPONLY=1 nice -n 10 timeout 1800 ./enum_u "$C8/ip.txt" $LPARGS --threads 1 --roots roots_$job.txt "$KSUB" > dump_$job.log 2>&1
  note "sub-jobs of job $job: rc $?, $(wc -l < sub_$job.txt) sub-jobs; $(grep '^roots ' dump_$job.log | tail -1 | cut -c1-160)"
  grep '^roots ' dump_$job.log | tail -1 | grep -q 'leaves above 0$' || { note "FAIL: leaves above the sub-jobs of job $job"; exit 1; }
done < big.txt
python3 -I - "$NSUB" "$NVER" <<'PY' || { note "FAIL units"; exit 1; }
import random, sys
nsub, nver = int(sys.argv[1]), int(sys.argv[2])
rnd = random.Random(20261226)
units, ver = [], []
for ln in open('big.txt'):
    job, pre, lv, sec = ln.split()
    subs = [l.split()[1] for l in open('sub_%s.txt' % job) if l.strip()]
    pick = rnd.sample(subs, min(nsub, len(subs)))
    for k, p in enumerate(pick):
        uid = 'b%s_%02d' % (job, k)
        units.append('%s sub %s %s %.6g\n' % (uid, job, p, len(subs) / len(pick)))
        if k < nver:
            ver.append('%s %s\n' % (uid, p))
for ln in open('small.txt'):
    job, pre, lv, sec = ln.split()
    units.append('s%s small %s %s 1\n' % (job, job, pre))
open('units.txt', 'w').writelines(units)
open('ver.txt', 'w').writelines(ver)
print(len(units), 'units')
PY
note "units: $(wc -l < units.txt), of them $(wc -l < ver.txt) for the verified profile search"
# 2. the unverified profile search of each unit: one thread, four units at a time
cat > unit_u.sh <<EOF
#!/bin/bash
cd "$W" || exit 2
printf '0 %s\n' "\$2" > units/\$1.fr
/usr/bin/time -l -o units/\$1.time nice -n 10 timeout $TSUB ./enum_u "$C8/ip.txt" $LPARGS --threads 1 --frontierfile units/\$1.fr --out units/\$1.lv > units/\$1.log 2>&1
echo \$? > units/\$1.rc
EOF
awk '{print $1, $4}' units.txt | xargs -P 4 -L 1 bash unit_u.sh
note "unverified searches: $(cat units/*.rc | sort | uniq -c | tr '\n' ' ')rc counts; $(cat units/*.lv | wc -l) leaves"
# 3. the verified profile search of the first NVER sub-jobs of each large job
cat > unit_v.sh <<EOF
#!/bin/bash
cd "$W" || exit 2
printf '0 %s\n' "\$2" > units/\$1.vfr; echo 0 > units/\$1.vjobs
/usr/bin/time -l -o units/\$1.vtime nice -n 10 timeout $TVER ./ipsearch "$C8/ip.txt" units/\$1.vfr units/\$1.vjobs --tuned --point --lp 1 25 --out units/\$1.vlv --state units/\$1.vst > units/\$1.vout 2> units/\$1.verr
echo \$? > units/\$1.vrc
EOF
xargs -P 4 -L 1 bash unit_v.sh < ver.txt
note "verified profile searches: $(cat units/*.vrc | sort | uniq -c | tr '\n' ' ')rc counts"
# 4. the leaves for the completion searches: of each unit at most CAP at random
python3 -I - "$CAP" <<'PY' || { note "FAIL leaves"; exit 1; }
import os, random, sys
cap = int(sys.argv[1]); rnd = random.Random(20261226)
lv, idx = [], []
for ln in open('units.txt'):
    uid = ln.split()[0]
    p = 'units/%s.lv' % uid
    ls = [l for l in open(p) if l.strip() and l.endswith('\n')] if os.path.exists(p) else []
    take = ls if len(ls) <= cap else rnd.sample(ls, cap)
    lv += take; idx += [uid + '\n'] * len(take)
open('lv_all.txt', 'w').writelines(lv); open('lv_index.txt', 'w').writelines(idx)
print(len(lv), 'leaves')
PY
note "leaves for the completion searches: $(wc -l < lv_all.txt)"
# 5. the unverified leaf checker (4 threads), then the verified completion search in four shards, three modes each
/usr/bin/time -l -o lc.time nice -n 10 timeout 3600 ./leafcheck_u qS_c708.t --raw "$I/seeded334.tsv" 708 --in lv_all.txt --threads 4 > lc.out 2> lc.log
note "leaf checker rc $?: $(head -1 lc.out | cut -c1-200)"
for s in 0 1 2 3; do awk -v s=$s 'NR % 4 == s' lv_all.txt > lv$s.txt; done
for s in 0 1 2 3; do
  (
    for m in n l g; do
      case $m in n) F="--pairsym";; l) F="--lift --pairsym";; g) F="--pairsym --gauge";; esac
      /usr/bin/time -l -o ks_$m$s.time nice -n 10 timeout 5400 ./ksolve_v "$I/seeded334.tsv" 708 lv$s.txt --raw $F --maxnodes 200000000 > ks_$m$s.out 2> ks_$m$s.err
    done
  ) &
done
wait
note "verified completion searches: $(for m in n l g; do echo "$m $(cat ks_${m}?.out | grep -c '^UNSAT') UNSAT"; done | tr '\n' ' ')"
python3 -I "$HERE/runs/s9/measure_lift708.py" "$W" > "$HERE/runs/s9/measure_lift708.txt" 2> summary.err
note "summary rc $?"
note "MEASURE DONE"
