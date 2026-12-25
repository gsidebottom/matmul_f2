#!/bin/bash
# A further gate of stage S2: a sample of the leaves of class 658 at L = 24 (every STEP-th line of the leaves that
# the unverified plane search wrote, ../runs/planes/leaves_c658_L24.txt: a file of the Mac, not in the repository).
# The verified completion search against ../csolve, leaf by leaf, in two modes: with the rule for equal first factors
# and the symmetry of the pairs, and with the rule for equal first factors alone.  Every leaf: the same verdict and
# the same node count.
# usage: bash runs/s2/sample658.sh [WORK] [STEP]     (one thread; about 2 minutes)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
I=${I:-$HOME/projects/rank444-f2-search/src/search/inputs}
W=${1:-$(mktemp -d)}; STEP=${2:-15}
L=${LEAVES:-$R/runs/planes/leaves_c658_L24.txt}
OUT=$HERE/runs/s2/gate_c658.txt
K=$HERE/target/release/examples/ksolve_v
mkdir -p "$W/q658"
say() { echo "$*" | tee -a "$OUT"; }
: > "$OUT"
[ -s "$L" ] || { say "SKIPPED: no file $L"; exit 0; }
awk -v s="$STEP" 'NR % s == 1' "$L" > "$W/sample.txt"
python3 -I "$R/leafq.py" "$I/seeded334.tsv" 658 "$W/sample.txt" "$W/q658" > /dev/null || { say "FAIL leafq.py"; exit 1; }
n=$(wc -l < "$W/q658/inst_c658.a" | tr -d ' ')
say "sample of class 658 at L = 24, $(date '+%Y-%m-%d %H:%M'): every ${STEP}th leaf of $(wc -l < "$L" | tr -d ' '), $n leaves"
cmp_py='
import re, sys
def rd(f):
    d = {}
    for ln in open(f):
        m = re.match(r"(\w+) (.*?)\| nodes (\d+)", ln)
        if m: d[m.group(2).strip()] = (m.group(1), int(m.group(3)))
    return d
v = rd(sys.argv[1]); c = rd(sys.argv[2])
both = [k for k in c if k in v]
same = sum(1 for k in both if v[k] == c[k])
print("leaves %d, in both %d, same verdict and node count %d; nodes verified %d, csolve %d; UNSAT %d, with one node %d, SAT %d, ABORT %d" % (
    len(c), len(both), same, sum(x[1] for x in v.values()), sum(x[1] for x in c.values()),
    sum(1 for x in v.values() if x[0] == "UNSAT"), sum(1 for x in v.values() if x[0] == "UNSAT" and x[1] <= 1),
    sum(1 for x in v.values() if x[0] == "SAT"), sum(1 for x in v.values() if x[0] == "ABORT")))
sys.exit(0 if len(both) == len(c) == same and len(c) > 0 else 1)
'
fails=0
for mode in "--pairsym --gauge" "--gauge"; do
  tag=$(echo "$mode" | tr -d ' -')
  # shellcheck disable=SC2086
  "$R/csolve" "$W/q658/qS_c658.t" "$W/q658/inst_c658.a" $mode --threads 1 > "$W/c_$tag.res" 2> "$W/c_$tag.err"
  # shellcheck disable=SC2086
  "$K" "$I/seeded334.tsv" 658 "$W/q658/inst_c658.a" $mode > "$W/v_$tag.res" 2> "$W/v_$tag.err"
  if r=$(python3 -I -c "$cmp_py" "$W/v_$tag.res" "$W/c_$tag.res"); then say "ok   [$mode] $r"; else say "FAIL [$mode] $r"; fails=$((fails+1)); fi
  say "     $(tail -1 "$W/v_$tag.res")"
done
[ $fails = 0 ] && say "SAMPLE OF CLASS 658 PASSED" || say "SAMPLE OF CLASS 658: $fails FAILED"
echo done > "$W/done"
