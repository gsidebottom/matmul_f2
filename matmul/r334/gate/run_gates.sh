#!/bin/bash
# gate/run_gates.sh WORKDIR : the tests that a new build of the pilot's programs must pass before any real run, with
# their expected values (from the runs on the Mac M4 Pro, see RUNBOOK.md).  It works on Linux and on macOS.
# Each test prints one line that starts with "ok" or "FAIL"; the last line is "ALL GATES PASSED" or "GATES FAILED".
#   WORKDIR   a new folder for the files of the tests
#   B334      Tomar's archive with its programs built (default ~/projects/rank444-f2-search: src/ and bin/)
#   TH        threads of the searches (default 8), CTH threads of the leaf checks (default 8)
#   GPU       1 to let run_plane4.sh try the GPU (macOS; default 0: all leaf checks on the CPU)
#   FULL=1    also the raise of class 659 from 24 to 25 (332,847,553 leaves; 1.26 hours on the Mac with 12 threads
#             and its GPU): a test at full size, and of the speed of the machine
# What is tested, and against what:
#   1. csolve on 64 costly leaves of class 619 (gate/monster_c619.a): all refuted, 1,514,678 nodes
#   2. leafcheck on 2,000 leaves of class 619 (gate/inst126_c619.a): 615 refuted at the root, 1,385 below it, 297,683 nodes
#   3. csolve on 200 leaves of class 605 that have a completion (gate/sat_c605.a), 10 s a leaf: none refuted, every
#      completion that is found multiplies out (the Mac found 159 and ran out of time on 41)
#   4. exp/oneleaf on one leaf of class 628 (gate/open_c628.txt): refuted, 2,309,384 nodes
#   5. the search alone on class 658 at L = 24: the IP of mkipS9 has the checksum of the Mac's; the 60 benchmark jobs
#      (lp/bench/jobs60.txt, lines of gate/frontier3_c658.txt) give 78,165 leaves, and the 14 leaf-rich jobs
#      (lp/bench/jobsB.txt, lines of gate/frontier3_c658_B.txt) the leaf count of every job in lp/bench/jobsB_ref.txt
#      (4,515,614 in all).  The two job lists are those of two runs on the Mac with different LP options: each has
#      8,768 jobs and covers the whole search; a list made now may differ from both (a note, not a failure).
#   6. test_plane4.sh: the search, the pipe and leafcheck with kills, a clean stop and resumes, and a restart with
#      the open jobs cut into pieces (SPLIT of run_plane4.sh), twice
#   7. the raise of class 640 from 23 to 24 through run_plane4.sh: RAISED, 247,623 leaves
#   8. the point search of class 707 at L = 25 (Tomar's table, no bound changed): RAISED to 26, one leaf
#   8b. the same search stopped after 300 of its jobs and run to its end with SPLIT=2 (the other jobs cut two
#      levels deeper): every job of the new list once, the one leaf, RAISED to 26
# The leaf counts do not depend on the machine: a leaf is a profile that meets every row of the IP.  Node counts of
# the profile search may differ a little between machines (the LP bound is floating point); those of the completion
# search (csolve, leafcheck, oneleaf) are exact and must be equal.
set -u
W=${1:?work folder (made new)}
HERE=$(cd "$(dirname "$0")/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
TH=${TH:-8}; CTH=${CTH:-8}; GPU=${GPU:-0}
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }
sha() { if command -v sha256sum > /dev/null; then sha256sum "$1" | cut -c1-64; else shasum -a 256 "$1" | cut -c1-64; fi; }
[ -e "$W" ] && { echo "$W exists: give a new folder"; exit 2; }
mkdir -p "$W" || exit 2
W=$(cd "$W" && pwd)
for f in "$I/seeded334.tsv" "$I/table_v2.tsv" "$B/mkipS9" "$HERE/csolve" "$HERE/leafcheck" "$HERE/ip334" "$HERE/exp/oneleaf" "$HERE/lp/lineenum9vrf" "$HERE/lp/lineenum9vrf4" "$HERE/lp/lineenum9m4f"; do
  [ -e "$f" ] || { echo "missing: $f (build first: see RUNBOOK.md)"; exit 2; }
done
[ "$(uname -s)" = Linux ] && ulimit -s 262144 2> /dev/null
export INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2
echo "gates of $(date '+%F %T') on $(uname -s) $(uname -m), $TH search threads, $CTH checker threads"

# the targets T mod S of the classes 619, 605 and 628 (leafq.py with no leaves writes only the target)
for c in 619 605 628; do mkdir -p "$W/q$c" && python3 -I "$HERE/leafq.py" "$I/seeded334.tsv" $c /dev/null "$W/q$c" > /dev/null || bad "0: leafq.py for class $c"; done

# 1
"$HERE/csolve" "$W/q619/qS_c619.t" "$HERE/gate/monster_c619.a" --pairsym --gauge --threads "$CTH" > "$W/g1.res" 2> "$W/g1.err"
r=$(awk '{v[$1]++; for(i=1;i<=NF;i++) if($i=="nodes") n+=$(i+1)} END{printf "UNSAT %d of %d, nodes %d", v["UNSAT"], NR, n}' "$W/g1.res")
[ "$r" = "UNSAT 64 of 64, nodes 1514678" ] && ok "1 csolve on 64 costly leaves: $r" || bad "1 csolve on 64 costly leaves: $r (expected UNSAT 64 of 64, nodes 1514678)"

# 2
"$HERE/leafcheck" "$W/q619/qS_c619.t" --in "$HERE/gate/inst126_c619.a" --threads "$CTH" --gauge > "$W/g2.out" 2> "$W/g2.err"
r=$(head -1 "$W/g2.out" | sed -E 's/; [0-9.]+s on .*//')
want="leaves 2000: hyperplane fail 0, refuted at the root 615, passed on 1385 (UNSAT 1385, SAT 0, ABORT 0); nodes 297683"
[ "$r" = "$want" ] && ok "2 leafcheck on 2,000 leaves: $r" || bad "2 leafcheck on 2,000 leaves: $r (expected: $want)"

# 3
"$HERE/csolve" "$W/q605/qS_c605.t" "$HERE/gate/sat_c605.a" --pairsym --gauge --threads "$CTH" --timelimit 10 > "$W/g3.res" 2> "$W/g3.err"
r=$(awk '{v[$1]++} /^SAT/ && / verified 1 /{g++} END{printf "SAT %d (multiplied out %d), over the limit %d, refuted %d", v["SAT"], g, v["ABORT"], v["UNSAT"]}' "$W/g3.res")
if awk '{v[$1]++} /^SAT/ && / verified 1 /{g++} END{exit !(NR == 200 && v["UNSAT"] == 0 && v["SAT"] >= 80 && g == v["SAT"])}' "$W/g3.res"; then ok "3 leaves with a completion: $r"
else bad "3 leaves with a completion: $r (expected: none refuted, at least 80 found, each multiplied out; the Mac: SAT 159, over the limit 41)"; fi

# 4
"$HERE/exp/oneleaf" "$W/q628/qS_c628.t" --raw "$I/seeded334.tsv" 628 --in "$HERE/gate/open_c628.txt" --threads "$CTH" --gauge > "$W/g4.out" 2> "$W/g4.err"
r=$(head -1 "$W/g4.out" | sed -E 's/^(UNSAT|SAT) raw: .*\| nodes ([0-9]+) time.*/\1 nodes \2/')
[ "$r" = "UNSAT nodes 2309384" ] && ok "4 oneleaf on one leaf of class 628: $r" || bad "4 oneleaf on one leaf of class 628: $r (expected UNSAT nodes 2309384)"

# 5
mkdir -p "$W/c658" && cd "$W/c658" || exit 2
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
"$B/mkipS9" "$I/seeded334.tsv" 658 24 ip.txt --raise "$RAISE" --maxgroup 2048 > mkip.log 2>&1
s=$(sha ip.txt)
[ "$s" = 929e6c0ceddfbd3e9b7e59281d81a8aea07af0f987c8dedda56efc31b0eed00d ] && ok "5a the IP of class 658 at L = 24 (mkipS9): the checksum of the Mac's" || bad "5a the IP of class 658: checksum $s (expected 929e6c0c...0d)"
cp "$HERE/gate/frontier3_c658.txt" frontier3.txt
O="--lp 1 20 --sepmode 1 --inherit 1 --lpadd 10 --donate 12 --sibk 4"
DUMPFRONTIER=fr_new.txt DUMPONLY=1 "$HERE/lp/lineenum9vrf" ip.txt $O --threads "$TH" --frontier 3 --seed 1 > dump.log 2>&1
if cmp -s fr_new.txt frontier3.txt; then ok "5b the job list at depth 3: equal to the first list of the Mac"; else echo "note 5b: the job list made now has $(grep -c . fr_new.txt) jobs and is not the first list of the Mac (8,768 jobs): the LP options and the floating-point LP decide which nodes at depth 3 are pruned; the tests go on with the Mac's lists"; fi
"$HERE/lp/lineenum9vrf" ip.txt $O --threads "$TH" --seed 1 --frontierfile frontier3.txt --jobs "$HERE/lp/bench/jobs60.txt" --state st60.txt --out lv60.txt > run60.log 2>&1
n=$(grep -c . lv60.txt)
[ "$n" = 78165 ] && grep -q '^DONE frontier run' run60.log && ok "5c the 60 benchmark jobs: $n leaves" || bad "5c the 60 benchmark jobs: $n leaves (expected 78165)"
"$HERE/lp/lineenum9vrf" ip.txt $O --threads "$TH" --seed 1 --frontierfile "$HERE/gate/frontier3_c658_B.txt" --jobs "$HERE/lp/bench/jobsB.txt" --state stB.txt --out /dev/null > runB.log 2>&1
r=$(python3 - stB.txt "$HERE/lp/bench/jobsB_ref.txt" <<'PY'
import sys
def rd(p): return {int(l.split()[0]): int(l.split()[2]) for l in open(p) if len(l.split()) == 4}
a, b = rd(sys.argv[1]), rd(sys.argv[2])
bad = [k for k in b if a.get(k) != b[k]]
print('%d of %d jobs with the leaf count of the reference, %d leaves in all' % (len(b) - len(bad), len(b), sum(a.values())))
PY
)
[ "$r" = "14 of 14 jobs with the leaf count of the reference, 4515614 leaves in all" ] && ok "5d the 14 leaf-rich jobs: $r" || bad "5d the 14 leaf-rich jobs: $r (expected 14 of 14, 4515614 leaves)"
cd "$HERE" || exit 2

# 6
R="$W/c658" TH=4 GPU=$GPU bash "$HERE/test_plane4.sh" "$W/tp4" > "$W/g6.out" 2>&1; rc=$?
[ $rc -eq 0 ] && grep -q '^all tests passed' "$W/g6.out" && ok "6 test_plane4.sh: all tests passed" || bad "6 test_plane4.sh (rc $rc): $(grep -E '^FAIL|SOME TESTS' "$W/g6.out" | head -3 | tr '\n' ' ')"

# 7
mkdir -p "$W/c640_L23/bin"
B334=$B334 RP4_DIR="$W/c640_L23" CTH=$CTH GPU=$GPU bash "$HERE/run_plane4.sh" 640 23 "$TH" > "$W/g7.out" 2>&1
r=$(cut -c1-400 "$W/c640_L23/result.txt" 2> /dev/null)
case "$r" in "c640 L=23 RAISED to 24"*" 247623 leaves"*) ok "7 class 640 from 23 to 24: $(echo "$r" | cut -c1-150)";; *) bad "7 class 640 from 23 to 24: $(echo "$r" | cut -c1-200) (expected RAISED to 24 with 247623 leaves)";; esac

# 8
mkdir -p "$W/c707_L25/bin"
B334=$B334 RP4_DIR="$W/c707_L25" CTH=$CTH GPU=0 GAUGE=0 bash "$HERE/run_plane4.sh" 707 25 "$TH" > "$W/g8.out" 2>&1
r=$(cut -c1-400 "$W/c707_L25/result.txt" 2> /dev/null)
case "$r" in "c707 L=25 RAISED to 26"*" 1 leaves; leaves checked 1 "*) ok "8 point 707 at L = 25: $(echo "$r" | cut -c1-60) .. $(echo "$r" | sed -E 's/.*state: //' | cut -c1-120)";; *) bad "8 point 707 at L = 25: $(echo "$r" | cut -c1-240) (expected RAISED to 26 with 1 leaf)";; esac

# 8b: the same point search in pieces: the first 300 jobs alone (--jobs through LPOPTS: the options that run_plane4.sh
# gives the search of a point IP, and the job selection), then the script again with SPLIT=2
mkdir -p "$W/c707_L25s/bin"; seq 0 299 > "$W/j300.txt"
B334=$B334 RP4_DIR="$W/c707_L25s" CTH=$CTH GPU=0 GAUGE=0 LPOPTS="--inherit 1 --lpadd 40 --look 8 --donate 12 --jobs $W/j300.txt" \
  bash "$HERE/run_plane4.sh" 707 25 "$TH" > "$W/g8b1.out" 2>&1
r1=$(cut -c1-80 "$W/c707_L25s/result.txt" 2> /dev/null); s1=$(grep -c . "$W/c707_L25s/state.txt" 2> /dev/null)
B334=$B334 RP4_DIR="$W/c707_L25s" CTH=$CTH GPU=0 GAUGE=0 SPLIT=2 bash "$HERE/run_plane4.sh" 707 25 "$TH" > "$W/g8b2.out" 2>&1
r=$(cut -c1-400 "$W/c707_L25s/result.txt" 2> /dev/null); nj=$(grep -c . "$W/c707_L25s/frontier3.txt" 2> /dev/null)
ns=$(awk '{print $1}' "$W/c707_L25s/state.txt" 2> /dev/null | sort -u | grep -c .); nl=$(awk '{l+=$3} END{print l+0}' "$W/c707_L25s/state.txt" 2> /dev/null)
if [ "$s1" = 300 ] && [ -s "$W/c707_L25s/split1.txt" ] && [ "$ns" = "$nj" ] && [ "$(grep -c . "$W/c707_L25s/state.txt")" = "$nj" ] && [ "$nl" = 1 ]; then
  case "$r" in "c707 L=25 RAISED to 26"*) ok "8b point 707 at L = 25 in pieces: 300 jobs, then SPLIT=2: $nj jobs, each once, 1 leaf, RAISED to 26";; *) bad "8b point 707 at L = 25 in pieces: $(echo "$r" | cut -c1-200)";; esac
else bad "8b point 707 at L = 25 in pieces: after the first run $s1 jobs ($r1); at the end $ns of $nj jobs, $nl leaves: $(echo "$r" | cut -c1-160)"; fi

# 9 (FULL=1)
if [ "${FULL:-0}" = 1 ]; then
  mkdir -p "$W/c659_L24/bin"; t0=$(date +%s)
  B334=$B334 RP4_DIR="$W/c659_L24" CTH=$CTH GPU=$GPU bash "$HERE/run_plane4.sh" 659 24 "$TH" > "$W/g9.out" 2>&1
  r=$(cut -c1-400 "$W/c659_L24/result.txt" 2> /dev/null)
  case "$r" in "c659 L=24 RAISED to 25"*" 332847553 leaves"*) ok "9 class 659 from 24 to 25 in $(( $(date +%s) - t0 )) s (the Mac: 4,536 s): $(echo "$r" | sed -E 's/.*state: //' | cut -c1-160)";; *) bad "9 class 659 from 24 to 25: $(echo "$r" | cut -c1-240) (expected RAISED to 25 with 332847553 leaves)";; esac
fi

[ $fail = 0 ] && echo "ALL GATES PASSED" || echo "GATES FAILED"
exit $fail
