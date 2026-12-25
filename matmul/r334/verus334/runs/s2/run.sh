#!/bin/bash
# The gates of stage S2: the verified completion search (examples/ksolve_v.rs) against the unverified one
# (../csolve with --pairsym --gauge), leaf by leaf: the same verdict and the same node count for every leaf.
#   1. the 64 costly leaves of class 619 (../gate/monster_c619.a): all refuted, 1,514,678 nodes
#   2. 2,000 leaves of class 619 (../gate/inst126_c619.a): 615 refuted at the root, 297,683 nodes
#   3. 200 leaves of class 605 that have a completion (../gate/sat_c605.a): none refuted, every completion found
#      multiplies out, and no verdict differs from that of csolve (10 s a leaf).  The node counts of these leaves
#      are not compared: a search stops at the first completion, and the verified search takes the children of a
#      node in another order than csolve (the node count of a leaf without a completion does not depend on it)
# The results of csolve are kept in WORK and used again when the script runs there again.
#   4. one leaf of class 628 (../gate/open_c628.txt, raw labels): refuted, 2,309,384 nodes
# usage: bash runs/s2/run.sh [WORK]     (one thread each; about 3 minutes beside other load)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
I=${I:-$HOME/projects/rank444-f2-search/src/search/inputs}
W=${1:-$(mktemp -d)}
mkdir -p "$W"
OUT=$HERE/runs/s2/gate.txt
K=$HERE/target/release/examples/ksolve_v
fails=0
say() { echo "$*" | tee -a "$OUT"; }
: > "$OUT"
say "S2 gates, $(date '+%Y-%m-%d %H:%M'), $(cd "$HERE" && grep -c . src/*.rs | awk -F: '{n+=$2} END{print n}') lines in src"
( cd "$HERE" && cargo build -j 3 --release --offline --example ksolve_v > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
for c in 619 605 628; do mkdir -p "$W/q$c" && python3 -I "$R/leafq.py" "$I/seeded334.tsv" $c /dev/null "$W/q$c" > /dev/null || { say "FAIL leafq.py class $c"; exit 1; }; done
cmp_py='
import re, sys
def rd(f):
    d = {}
    for ln in open(f):
        m = re.match(r"(\w+) (.*?)\| nodes (\d+)", ln)
        if m: d[m.group(2).strip()] = (m.group(1), int(m.group(3)))
    return d
v = rd(sys.argv[1]); c = rd(sys.argv[2]); mode = sys.argv[3]
both = [k for k in c if k in v]
if mode == "all":
    same = sum(1 for k in both if v[k] == c[k])
    print("leaves %d, in both %d, same verdict and node count %d; nodes verified %d, csolve %d; UNSAT %d, with one node %d" % (
        len(c), len(both), same, sum(x[1] for x in v.values()), sum(x[1] for x in c.values()),
        sum(1 for x in v.values() if x[0] == "UNSAT"), sum(1 for x in v.values() if x[0] == "UNSAT" and x[1] <= 1)))
else:
    dec = [k for k in both if c[k][0] != "ABORT" and v[k][0] != "ABORT"]
    same = sum(1 for k in dec if v[k][0] == c[k][0])
    print("leaves %d, decided by both %d, of them same verdict %d; verified: SAT %d, UNSAT %d, ABORT %d; csolve: SAT %d, UNSAT %d, ABORT %d" % (
        len(c), len(dec), same, sum(1 for x in v.values() if x[0] == "SAT"), sum(1 for x in v.values() if x[0] == "UNSAT"),
        sum(1 for x in v.values() if x[0] == "ABORT"), sum(1 for x in c.values() if x[0] == "SAT"),
        sum(1 for x in c.values() if x[0] == "UNSAT"), sum(1 for x in c.values() if x[0] == "ABORT")))
'
# 1
[ -s "$W/c1.res" ] || "$R/csolve" "$W/q619/qS_c619.t" "$R/gate/monster_c619.a" --pairsym --gauge --threads 1 > "$W/c1.res" 2> "$W/c1.err"
"$K" "$I/seeded334.tsv" 619 "$R/gate/monster_c619.a" --pairsym --gauge > "$W/v1.res" 2> "$W/v1.err"
r=$(python3 -I -c "$cmp_py" "$W/v1.res" "$W/c1.res" all)
want="leaves 64, in both 64, same verdict and node count 64; nodes verified 1514678, csolve 1514678; UNSAT 64, with one node 0"
[ "$r" = "$want" ] && say "ok   1 costly leaves of class 619: $r" || { say "FAIL 1 costly leaves of class 619: $r (expected: $want)"; fails=$((fails+1)); }
say "     $(tail -1 "$W/v1.res")"
# 2
[ -s "$W/c2.res" ] || "$R/csolve" "$W/q619/qS_c619.t" "$R/gate/inst126_c619.a" --pairsym --gauge --threads 1 > "$W/c2.res" 2> "$W/c2.err"
"$K" "$I/seeded334.tsv" 619 "$R/gate/inst126_c619.a" --pairsym --gauge > "$W/v2.res" 2> "$W/v2.err"
r=$(python3 -I -c "$cmp_py" "$W/v2.res" "$W/c2.res" all)
want="leaves 2000, in both 2000, same verdict and node count 2000; nodes verified 297683, csolve 297683; UNSAT 2000, with one node 615"
[ "$r" = "$want" ] && say "ok   2 leaves of class 619: $r" || { say "FAIL 2 leaves of class 619: $r (expected: $want)"; fails=$((fails+1)); }
say "     $(tail -1 "$W/v2.res")"
# 3
[ -s "$W/c3.res" ] || "$R/csolve" "$W/q605/qS_c605.t" "$R/gate/sat_c605.a" --pairsym --gauge --threads 1 --timelimit 10 > "$W/c3.res" 2> "$W/c3.err"
"$K" "$I/seeded334.tsv" 605 "$R/gate/sat_c605.a" --pairsym --gauge --maxnodes 300000 > "$W/v3.res" 2> "$W/v3.err"
r=$(python3 -I -c "$cmp_py" "$W/v3.res" "$W/c3.res" sat)
bad=$(grep -c "^UNSAT" "$W/v3.res"); sat=$(grep -c "^SAT" "$W/v3.res"); mul=$(grep -c "^SAT.*| verified 1 |" "$W/v3.res")
dec=$(echo "$r" | sed -E 's/.*decided by both ([0-9]+), of them same verdict ([0-9]+);.*/\1 \2/')
if [ "$bad" = 0 ] && [ "$sat" -ge 80 ] && [ "$sat" = "$mul" ] && [ "${dec% *}" = "${dec#* }" ]; then say "ok   3 leaves with a completion: none refuted, $sat found and multiplied out; $r"
else say "FAIL 3 leaves with a completion: refuted $bad, found $sat, multiplied out $mul; $r"; fails=$((fails+1)); fi
say "     $(tail -1 "$W/v3.res")"
# 4
"$K" "$I/seeded334.tsv" 628 "$R/gate/open_c628.txt" --pairsym --gauge --raw > "$W/v4.res" 2> "$W/v4.err"
r=$(head -1 "$W/v4.res" | sed -E 's/^(UNSAT|SAT|ABORT) .*\| nodes ([0-9]+).*/\1 nodes \2/')
[ "$r" = "UNSAT nodes 2309384" ] && say "ok   4 one leaf of class 628: $r" || { say "FAIL 4 one leaf of class 628: $r (expected UNSAT nodes 2309384)"; fails=$((fails+1)); }
say "     $(tail -1 "$W/v4.res")"
[ $fails = 0 ] && say "S2 GATES PASSED" || say "S2 GATES: $fails FAILED"
echo done > "$W/done"
