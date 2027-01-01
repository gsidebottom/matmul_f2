#!/bin/bash
# gate.sh: the gates of endphase.sh, each case in a fresh folder under gate/w (removed first), every program under a
# time limit (timeout).  Cases 1 to 7 use small leaf sets in the form "tag: v1 .. vR" (RAW=0) with the verdicts and
# node counts of csolve --pairsym --gauge as the reference.  Cases 8 to 10 use a copy of the files of the running raise
# of class 619 (its leaves as 9-bit labels, RAW=1); they never touch that raise's folder or its processes.
# Version 2 (2026-12-26 21:45): the first version ran csolve without a time limit on all 200 leaves of
# gate/sat_c605.a, leaves with a completion or over 10 s each in earlier gates, and hung for 4 hours.
set -u
TO=/opt/homebrew/bin/timeout
G=$(cd "$(dirname "$0")" && pwd); E=$(dirname "$G"); R=$(cd "$E/../../.." && pwd)   # R = matmul/r334
W=$G/w; rm -rf "$W"; mkdir -p "$W/dummy" || exit 2
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
REAL=$R/runs/raise4/c619_L24
pass=0; fail=0
ok() { echo "  ok   $*"; pass=$((pass + 1)); }
bad() { echo "  FAIL $*"; fail=$((fail + 1)); }
sha() { shasum -a 256 "$1" | cut -c1-16; }
echo "gates of endphase.sh, $(date '+%F %T') on $(uname -sm)"
echo "  leafcheck $(sha "$E/leafcheck"), oneleaf $(sha "$E/oneleaf"), endphase.sh $(sha "$E/endphase.sh"), endphase_leaf.sh $(sha "$E/endphase_leaf.sh")"

T619=$REAL/qS_c619.t
mkdir -p "$W/q605" && $TO 60 python3 -I "$R/leafq.py" "$I/seeded334.tsv" 605 /dev/null "$W/q605" > /dev/null || { echo "leafq.py failed"; exit 2; }
T605=$W/q605/qS_c605.t
head -80 "$R/gate/sat_c605.a" > "$W/sat80_c605.a"
$TO 120 "$R/csolve" "$T619" "$R/gate/monster_c619.a" --pairsym --gauge --threads 4 > "$W/ref619.txt" 2> /dev/null \
  || { echo "reference of class 619: csolve failed or ran over 120 s"; exit 2; }
$TO 300 "$R/csolve" "$T605" "$W/sat80_c605.a" --pairsym --gauge --threads 4 --timelimit 10 > "$W/ref605.txt" 2> /dev/null \
  || { echo "reference of class 605: csolve failed or ran over 300 s"; exit 2; }
# reference: "VERDICT<TAB>leaf<TAB>nodes", the leaf as in the input line (ABORT: over csolve's limit of 10 s)
ref() { sed -E -n 's/^(UNSAT|SAT|ABORT) (.*)\| nodes ([0-9]+) time.*/\1	\2	\3/p' "$1" | sed -E 's/ +	/	/'; }
ref "$W/ref619.txt" > "$W/r619.tsv"; ref "$W/ref605.txt" > "$W/r605.tsv"
echo "  reference: class 619 $(cut -f1 "$W/r619.tsv" | sort | uniq -c | tr '\n' ' '), class 605 $(cut -f1 "$W/r605.tsv" | sort | uniq -c | tr '\n' ' ')"
[ "$(grep -c '^UNSAT' "$W/r619.tsv")" = 64 ] || { echo "the reference of class 619 does not have 64 UNSAT lines"; exit 2; }

# mkrun DIR CLASS TARGET REF_TSV "LINE NUMBERS OF THE REFERENCE" K: a raise that has ended, with the ABORT lines of the
# given leaves (the first twice) and verdict lines for the first K of them; its result line as run_plane4.sh writes it
mkrun() {
  local d=$1 c=$2 t=$3 rt=$4 sel=$5 k=$6 i=0 n
  mkdir -p "$d/open_leaves" && cp "$t" "$d/qS_c$c.t"
  : > "$d/completions.txt"; : > "$d/open_leaves/decided.txt"
  for n in $sel; do
    l=$(sed -n "${n}p" "$rt" | cut -f2); echo "ABORT $l" >> "$d/completions.txt"
    [ "$i" = 0 ] && echo "ABORT $l" >> "$d/completions.txt"
    [ "$i" -lt "$k" ] && echo "UNSAT $l | nodes $(sed -n "${n}p" "$rt" | cut -f3) time 1.0s" >> "$d/open_leaves/decided.txt"
    i=$((i + 1))
  done
  echo "c$c L=24 OPEN: $i leaves over the limit of 900 s; search: (a test)" > "$d/result.txt"
}
# check DIR REF_TSV: every verdict line of the script has the verdict of the reference, and for UNSAT its node count
# (a leaf over csolve's limit, ABORT in the reference, may have either verdict); prints "LINES DIFFERING"
check() {
  awk -F'\t' 'NR==FNR {v[$2]=$1; n[$2]=$3; next}
    / \((leafcheck|exp\/oneleaf) / { s=$0; vd=s; sub(/ .*/, "", vd); l=s; sub(/^[A-Z]+ /, "", l); sub(/ \| nodes .*/, "", l);
      nn=s; sub(/.*\| nodes /, "", nn); sub(/ .*/, "", nn); k++;
      if (!(l in v)) {bad++; print "    not in the reference: " s > "/dev/stderr"; next}
      if (v[l] == "ABORT") next
      if (v[l] != vd || (vd == "UNSAT" && n[l] != nn)) {bad++; print "    differs: " s > "/dev/stderr"} }
    END {printf "%d %d\n", k, bad}' "$2" "$1/open_leaves/decided.txt"
}
leftover() { pgrep -f "$E/(leafcheck|oneleaf|endphase)" | grep -c .; }
seqs() { awk -v a="$1" -v b="$2" 'BEGIN{for(i=a;i<=b;i++) printf "%d ", i}'; }
EP() { RAW=${RAW:-0} POLL=1 NT=${NT:-4} DRYRUN=${DRYRUN:-0} CHECKER=${CHECKER:-/no/such/checker} $TO "$@"; }   # EP SECS bash endphase.sh ...

# 1. 64 costly leaves of class 619, 3 of them decided before; a stand-in for mopup_open.sh with a child
D=$W/d1; mkrun "$D" 619 "$T619" "$W/r619.tsv" "$(seqs 1 64)" 3
printf '#!/bin/bash\nsleep 600\n' > "$W/dummy/mopup_open.sh"; sleep 0.2
bash "$W/dummy/mopup_open.sh" "$D" 619 5 --gauge & MPID=$!; sleep 0.5; MKID=$(pgrep -P $MPID)
t0=$(date +%s); EP 600 bash "$E/endphase.sh" "$D" 619 $MPID 4 5400 > "$W/d1.out" 2>&1; rc=$?; t1=$(date +%s)
r=$(check "$D" "$W/r619.tsv"); nd=$(grep -c '^UNSAT ' "$D/open_leaves/decided.txt")
alive=0; kill -0 $MPID 2> /dev/null && alive=1; kill -0 $MKID 2> /dev/null && alive=$((alive + 2))
[ "$rc" = 0 ] && [ "$r" = "61 0" ] && [ "$nd" = 64 ] && [ "$alive" = 0 ] && grep -q '^UNSAT: all 64 leaves' "$D/open_decided.txt" \
  && ! grep -q 'NO GPU' "$D/open_leaves/endphase/endphase.log" \
  && ok "1 pass 1 on 64 costly leaves of class 619 (3 decided before), 4 at a time: rc 0, 61 lines of leafcheck with the GPU and the reference's verdicts and node counts, the stand-in and its child stopped, $((t1 - t0)) s" \
  || bad "1 pass 1: rc $rc, lines/differing $r, UNSAT lines $nd, alive $alive, $(cut -c1-80 "$D/open_decided.txt" 2> /dev/null)"
kill $MPID $MKID 2> /dev/null

# 2. 6 of them over a limit of 0.001 s: all to exp/oneleaf on 4 threads
D=$W/d2; mkrun "$D" 619 "$T619" "$W/r619.tsv" "$(seqs 1 6)" 0
EP 300 bash "$E/endphase.sh" "$D" 619 0 4 0.001 > "$W/d2.out" 2>&1; rc=$?
r=$(check "$D" "$W/r619.tsv"); n2=$(grep -c 'exp/oneleaf --gauge, 4 threads' "$D/open_leaves/decided.txt")
[ "$rc" = 0 ] && [ "$r" = "6 0" ] && [ "$n2" = 6 ] && grep -q '^UNSAT: all 6 leaves' "$D/open_decided.txt" \
  && ok "2 six leaves over a limit of 0.001 s: rc 0, all six by exp/oneleaf on 4 threads with the reference's node counts" \
  || bad "2 over the limit: rc $rc, lines/differing $r, oneleaf lines $n2"

# 3. class 605: three leaves over csolve's 10 s and one with a completion, all four at once: exit 3, a SAT line, the
#    three others stopped, nothing left running
hs=$(awk -F'\t' '$1=="ABORT"{print NR}' "$W/r605.tsv" | head -3 | tr '\n' ' '); ss=$(awk -F'\t' '$1=="SAT"{print $3, NR}' "$W/r605.tsv" | sort -n | head -1 | cut -d' ' -f2)
if [ "$(echo $hs | wc -w | tr -d ' ')" = 3 ] && [ -n "$ss" ]; then
  D=$W/d3; mkrun "$D" 605 "$T605" "$W/r605.tsv" "$hs $ss" 0
  EP 400 bash "$E/endphase.sh" "$D" 605 0 4 120 > "$W/d3.out" 2>&1; rc=$?
  sleep 1; r=$(check "$D" "$W/r605.tsv"); lo=$(leftover); st=$(grep -c 'stopped xargs' "$D/open_leaves/endphase/endphase.log")
  [ "$rc" = 3 ] && grep -q '^SAT: ' "$D/open_decided.txt" && grep -q '^SAT ' "$D/open_leaves/decided.txt" && [ "${r#* }" = 0 ] && [ "$lo" = 0 ] && [ "$st" = 1 ] \
    && ok "3 a leaf with a completion beside three costly leaves (class 605, leaves $hs$ss): rc 3, $(cut -c1-60 "$D/open_decided.txt"), the others stopped, every line as the reference ($r), no program left" \
    || bad "3 SAT: rc $rc, lines/differing $r, left $lo, stop lines $st, $(cut -c1-60 "$D/open_decided.txt" 2> /dev/null)"
else bad "3 the reference of class 605 lacks three leaves over 10 s and one with a completion (ABORT: $hs, SAT: $ss)"; fi

# 4. a SAT line in completions.txt: nothing to do, exit 3
D=$W/d4; mkrun "$D" 619 "$T619" "$W/r619.tsv" "1 2" 0; echo "SAT a test" >> "$D/completions.txt"
EP 60 bash "$E/endphase.sh" "$D" 619 0 4 5400 > /dev/null 2>&1; rc=$?
[ "$rc" = 3 ] && [ ! -s "$D/open_leaves/decided.txt" ] && ok "4 a SAT line in completions.txt: rc 3, no leaf run" || bad "4 rc $rc"

# 5. an interim open_decided.txt of mopup_open.sh (UNSAT, fewer leaves): no end; both leaves run; the line written anew
D=$W/d5; mkrun "$D" 619 "$T619" "$W/r619.tsv" "1 2" 0; echo "UNSAT: all 1 leaves over the time limit have no completion (a test)" > "$D/open_decided.txt"
EP 120 bash "$E/endphase.sh" "$D" 619 0 4 5400 > /dev/null 2>&1; rc=$?
r=$(check "$D" "$W/r619.tsv")
[ "$rc" = 0 ] && [ "$r" = "2 0" ] && grep -q '^UNSAT: all 2 leaves' "$D/open_decided.txt" \
  && ok "5 an interim open_decided.txt (UNSAT): rc 0, both leaves decided as the reference, the line written anew" || bad "5 rc $rc, lines/differing $r, $(cut -c1-60 "$D/open_decided.txt")"

# 5b. open_decided.txt starts with SAT: exit 3, no leaf run, the file unchanged
D=$W/d5b; mkrun "$D" 619 "$T619" "$W/r619.tsv" "1 2" 0; echo "SAT: a test" > "$D/open_decided.txt"
EP 60 bash "$E/endphase.sh" "$D" 619 0 4 5400 > /dev/null 2>&1; rc=$?
[ "$rc" = 3 ] && [ ! -s "$D/open_leaves/decided.txt" ] && [ "$(cat "$D/open_decided.txt")" = "SAT: a test" ] \
  && ok "5b open_decided.txt starts with SAT: rc 3, no leaf run, the file unchanged" || bad "5b rc $rc"

# 5c. a SAT line in decided.txt (no result line yet): exit 3 while it waits, no leaf run
D=$W/d5c; mkrun "$D" 619 "$T619" "$W/r619.tsv" "1 2" 0; rm -f "$D/result.txt"; echo "SAT a test | nodes 1 time 1.0s" > "$D/open_leaves/decided.txt"
EP 60 bash "$E/endphase.sh" "$D" 619 0 4 5400 > /dev/null 2>&1; rc=$?
[ "$rc" = 3 ] && [ "$(grep -c . "$D/open_leaves/decided.txt")" = 1 ] && ok "5c a SAT line in decided.txt while it waits: rc 3, no leaf run" || bad "5c rc $rc"

# 6. the pid is not mopup_open.sh of the folder: exit 1, that process untouched
D=$W/d6; mkrun "$D" 619 "$T619" "$W/r619.tsv" "1 2" 0
sleep 300 & SP=$!
EP 60 bash "$E/endphase.sh" "$D" 619 $SP 4 5400 > /dev/null 2>&1; rc=$?
kill -0 $SP 2> /dev/null && al=1 || al=0
[ "$rc" = 1 ] && [ "$al" = 1 ] && [ ! -s "$D/open_leaves/decided.txt" ] && ok "6 a pid that is not mopup_open.sh: rc 1, the process untouched, no leaf run" || bad "6 rc $rc alive $al"
kill $SP 2> /dev/null

# 7. it waits for the final result line and for the end of the leaf checker; a line of a stopped search is no end
D=$W/d7; mkrun "$D" 619 "$T619" "$W/r619.tsv" "7 8" 0; rm -f "$D/result.txt"; mkdir -p "$D/bin"
bash -c 'sleep 12; true' standin "$D/bin/leafcheck" & CK=$!
CHECKER=$D/bin/leafcheck EP 120 bash "$E/endphase.sh" "$D" 619 0 4 5400 > "$W/d7.out" 2>&1 & EPID=$!
L7=$D/open_leaves/endphase/endphase.log
sleep 3; e3=$(grep -c 'the raise has ended' "$L7")
echo "c619 L=24 search stopped cleanly (5 of 9 jobs done): run this script again to resume" > "$D/result.txt"
sleep 3; e6=$(grep -c 'the raise has ended' "$L7"); w6=$(grep -c 'no final line' "$L7")
echo "c619 L=24 OPEN: 2 leaves over the limit of 900 s; search: (a test)" > "$D/result.txt"
sleep 3; e9=$(grep -c 'the raise has ended' "$L7")
wait $EPID; rc=$?; e=$(grep -c 'the raise has ended' "$L7"); kill -0 $CK 2> /dev/null && ck=1 || ck=0
[ "$rc" = 0 ] && [ "$e3" = 0 ] && [ "$e6" = 0 ] && [ "$w6" = 1 ] && [ "$e9" = 0 ] && [ "$e" = 1 ] && [ "$ck" = 0 ] && grep -q '^UNSAT: all 2 leaves' "$D/open_decided.txt" \
  && ok "7 it waited: no result line at 3 s, a stopped search's line at 6 s (noted, no end), the final line at 9 s while the checker ran; then both leaves" \
  || bad "7 rc $rc, ended-lines at 3 s $e3, 6 s $e6 (noted $w6), 9 s $e9, at the end $e, checker alive $ck"

# 8. a copy of the running raise's files (its leaves as labels, an interim open_decided.txt, no result line): it waits
mkcopy() { mkdir -p "$1/open_leaves" && cp "$REAL/qS_c619.t" "$REAL/completions.txt" "$1/" && cp "$REAL/open_leaves/decided.txt" "$1/open_leaves/" \
  && cp "$REAL/open_decided.txt" "$1/" 2> /dev/null; true; }
D=$W/d8; mkcopy "$D"
RAW=1 EP 60 bash "$E/endphase.sh" "$D" 619 0 16 5400 > "$W/d8.out" 2>&1 & EPID=$!
sleep 6; kill -0 $EPID 2> /dev/null && al=1 || al=0; nl=$(grep -c . "$D/open_leaves/endphase/endphase.log")
kids=$(pgrep -P $EPID | tr '\n' ' '); kill $EPID 2> /dev/null; for k in $kids; do pkill -P $k 2> /dev/null; kill $k 2> /dev/null; done; sleep 1
[ "$al" = 1 ] && [ "$nl" = 1 ] && [ "$(leftover)" = 0 ] && [ -s "$D/open_decided.txt" ] \
  && ok "8 a copy of the raise's files with an interim open_decided.txt ($(cut -c1-40 "$D/open_decided.txt")...), no result line: still waiting at 6 s, only its start line" \
  || bad "8 alive $al, log lines $nl, left $(leftover)"

# 9. the same copy with a final result line, DRYRUN=1: its list of the leaves without a verdict, against an
#    independent count (python3)
D=$W/d9; mkcopy "$D"; echo "c619 L=24 OPEN: (a test)" > "$D/result.txt"
RAW=1 DRYRUN=1 EP 60 bash "$E/endphase.sh" "$D" 619 0 16 5400 > "$W/d9.out" 2>&1; rc=$?
got=$(sed -E -n 's/.* ([0-9]+) distinct leaves over the time limit, ([0-9]+) of them without a verdict.*/\1 \2/p' "$D/open_leaves/endphase/endphase.log")
want=$(python3 -I - "$D" <<'EOF_PY'
import sys
d = sys.argv[1]
ab = sorted({l[6:].rstrip('\n') for l in open(d + '/completions.txt') if l.startswith('ABORT ')})
dec = set()
for l in open(d + '/open_leaves/decided.txt'):
    if ' | ' in l: dec.add(l.split(' | ')[0].split(' ', 1)[1])
print(len(ab), sum(1 for a in ab if a not in dec))
EOF_PY
)
[ "$rc" = 0 ] && [ -n "$got" ] && [ "$got" = "$want" ] && [ ! -e "$D/open_leaves/endphase/hashes.txt" ] \
  && ok "9 the copy with a final line, DRYRUN=1: $got (distinct leaves, without a verdict), as python3 counts them; no leaf run" \
  || bad "9 rc $rc, the script $got, python3 $want"

# 10. four leaves of that copy without a verdict, as labels (RAW=1), over a limit of 3 s, DRYRUN=2: leafcheck takes the
#     labels, uses the GPU and reports each over the limit with a node count
D=$W/d10; mkcopy "$D"; echo "c619 L=24 OPEN: (a test)" > "$D/result.txt"
python3 -I - "$D" <<'EOF_PY'
import sys
d = sys.argv[1]
dec = {l.split(' | ')[0].split(' ', 1)[1] for l in open(d + '/open_leaves/decided.txt') if ' | ' in l}
ab = [l for l in open(d + '/completions.txt') if l.startswith('ABORT ') and l[6:].rstrip('\n') not in dec]
open(d + '/completions.txt', 'w').writelines(ab[:4])
EOF_PY
nb=$(grep -c . "$D/open_leaves/decided.txt")
RAW=1 DRYRUN=2 EP 120 bash "$E/endphase.sh" "$D" 619 0 4 3 > "$W/d10.out" 2>&1; rc=$?
L10=$D/open_leaves/endphase/endphase.log
no=$(grep -c . "$D/open_leaves/endphase/over.txt"); ng=$(grep -c -E 'over the limit of 3 s after [1-9][0-9]* nodes \(GPU\)' "$L10")
[ "$rc" = 0 ] && [ "$no" = 4 ] && [ "$ng" = 4 ] && [ "$(leftover)" = 0 ] && [ "$(grep -c . "$D/open_leaves/decided.txt")" = "$nb" ] \
  && ok "10 four of the raise's leaves as labels over a limit of 3 s: rc 0, all four over the limit with a node count, on the GPU; $(grep 'over the limit' "$L10" | head -1 | sed -E 's/.*after ([0-9]+) nodes.*/\1/') nodes in the first" \
  || bad "10 rc $rc, over.txt $no, lines with nodes and GPU $ng, left $(leftover)"

echo "gates of endphase.sh: $pass passed, $fail failed"
[ "$fail" = 0 ] && echo "ENDPHASE GATE PASSED" || echo "ENDPHASE GATE FAILED"
