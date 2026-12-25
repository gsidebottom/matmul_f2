#!/bin/bash
# test_plane4.sh WORKDIR : run_plane4.sh (the search, the pipe, leafcheck) on the 60 benchmark jobs of class 658, L = 24.
#   1. a whole run with the GPU, and one on the CPU alone (GPU=0): 60 jobs, the benchmark's 78,165 leaves, and the leaf
#      counts of the file pipeline (leafroot --raw, then csolve --pairsym of the commit before this one): 76,556 leaves
#      refuted at the root, 1,609 passed on, 88,547 nodes of the completion search, no completion;
#   1b. a whole run with leafcheck --gauge (GAUGE=1; the run folders of this test have no mkip.log, so the other cases
#      run without it): the same leaves, no completion, every leaf refuted at the root or below it (the nodes differ:
#      the rule gives another tree);
#   1c. the same with LEVELS3=1 (leafcheck --levels 3 --gpugauge: a third level of the completion search on the GPU,
#      and the rule in the GPU's test): the counts line of case 1b, node count included;
#   2. the search killed (kill -9) after K1 seconds, then the script again;
#   3. leafcheck killed (kill -9) after K2 seconds, then the script again;
#   4. a clean stop (the file STOP) after K3 seconds, then the script again;
#   5. a leaf checker that starts 10 s late, on two raises whose search takes a second: class 620 at L = 21 (no job:
#      the search has no node at depth 3) and class 596 at L = 22 (20 jobs, 1 leaf).  The search has ended and the
#      script has closed its end of the pipe before the checker reads: the result line must come, every job must have
#      its state line and the leaf its verdict.  (Until 2026-12-22 leafcheck opened the pipe by its name; in this
#      case the leaves were gone and the run waited without end: two short raises of a survey beside a full load.)
#   6. SPLIT.  A run of the first 30 jobs only (--jobs through LPOPTS: the script ends with "search not finished"),
#      then the script again with SPLIT=2: the other 30 jobs are cut two levels deeper, and of the new list only the
#      first 2,000 jobs run; then the script with SPLIT=1: the open sub-jobs are cut once more, and all of them run.
#      After it: every job of the last list once in state.txt, the 78,165 leaves, RAISED, the lists before each cut
#      kept, and a folder with the mark SPLITTING (an exchange of the lists that was cut off) is refused.
# After every resume: state.txt has each of the 60 jobs once, its leaf counts add up to 78,165, the result is RAISED.
# R: the folder with ip.txt and frontier3.txt of class 658 (default runs/raise/c658_L24: run_plane.sh 658 24 writes
# them; the benchmark's job numbers lp/bench/jobs60.txt are lines of that frontier3.txt).
# TSECS (default 600): the time after which a search of the cases 1 to 4 stops cleanly; a whole run takes about 15 s
# on a free machine, and minutes at background priority beside a full load (then give more, or the run is not whole).
set -u
W=${1:?work folder (made new)}; HERE=$(cd "$(dirname "$0")" && pwd); R=${R:-$HERE/runs/raise/c658_L24}
K1=${K1:-4}; K2=${K2:-4}; K3=${K3:-3}; TH=${TH:-4}; fail=0
mkdir -p "$W" || exit 2
setup() {   # a fresh run folder with the 60 jobs
  rm -rf "$W/$1"; mkdir -p "$W/$1" && cp "$R/ip.txt" "$W/$1/" || exit 2
  awk 'NR==FNR{j[n++]=$1; next} {l[FNR-1]=$2} END{for(k=0;k<n;k++) print k, l[j[k]]}' "$HERE/lp/bench/jobs60.txt" "$R/frontier3.txt" > "$W/$1/frontier3.txt"
}
check() {   # NAME: the state and the result of a finished run
  local d=$W/$1 jobs leaves
  jobs=$(awk '{print $1}' "$d/state.txt" | sort -n | uniq | grep -c .); leaves=$(awk '{l+=$3} END{print l+0}' "$d/state.txt")
  if [ "$jobs" = 60 ] && [ "$(grep -c . "$d/state.txt")" = 60 ] && [ "$leaves" = 78165 ] && grep -q 'RAISED to 25' "$d/result.txt" && [ ! -s "$d/completions.txt" ]; then
    echo "ok   $1: 60 jobs once, 78165 leaves, RAISED; runs of leafcheck: $(grep -c '^leaves' "$d/leafcheck.runs"), leaves checked in all $(awk '/^leaves /{gsub(/:/,""); l+=$2} END{print l}' "$d/leafcheck.runs")"
  else echo "FAIL $1: jobs $jobs, state lines $(grep -c . "$d/state.txt"), leaves $leaves, result: $(cat "$d/result.txt")"; fail=1; fi
}
run() { ( cd "$HERE" && RP4_DIR="$W/$1" SECS=${TSECS:-600} CTH=2 GPU=${2:-1} bash run_plane4.sh 658 24 "$TH" ) > "$W/$1.out" 2>&1; }
want="leaves 78165: hyperplane fail 0, refuted at the root 76556, passed on 1609 (UNSAT 1609, SAT 0, ABORT 0); nodes 88547;"
for g in 1 0; do
  n=whole_gpu$g; setup $n; run $n $g; check $n
  case "$(head -1 "$W/$n/leafcheck.out")" in "$want"*) echo "ok   $n: the counts of the file pipeline";; *) echo "FAIL $n: $(head -1 "$W/$n/leafcheck.out" | cut -c1-160)"; fail=1;; esac
done
n=whole_gauge; setup $n; ( cd "$HERE" && RP4_DIR="$W/$n" SECS=${TSECS:-600} CTH=2 GPU=1 GAUGE=1 bash run_plane4.sh 658 24 "$TH" ) > "$W/$n.out" 2>&1; check $n
if head -1 "$W/$n/leafcheck.out" | awk '{gsub(/[:,;()]/," "); ok = ($2 == 78165 && $5 == 0 && $10 + $13 == 78165 && $15 == $13 && $17 == 0 && $19 == 0 && $0 ~ /with --gauge$/); exit !ok}'; then
  echo "ok   $n: 78165 leaves, all refuted, with --gauge: $(head -1 "$W/$n/leafcheck.out" | cut -c1-150)"
else echo "FAIL $n: $(head -1 "$W/$n/leafcheck.out" | cut -c1-200)"; fail=1; fi
# 1c. three levels on the GPU with the rule in its test (LEVELS3=1): the counts line of the run with --gauge
n=whole_l3; setup $n; ( cd "$HERE" && RP4_DIR="$W/$n" SECS=${TSECS:-600} CTH=2 GPU=1 GAUGE=1 LEVELS3=1 bash run_plane4.sh 658 24 "$TH" ) > "$W/$n.out" 2>&1; check $n
a=$(head -1 "$W/whole_gauge/leafcheck.out" | sed -E 's/; [0-9.]+s on .*//'); b=$(head -1 "$W/$n/leafcheck.out" | sed -E 's/; [0-9.]+s on .*//')
if [ -n "$a" ] && [ "$a" = "$b" ] && { grep -q -- '--levels 3 --gpugauge' "$W/$n/times.txt" || ! grep -q '^GPU:' "$W/$n/leafcheck.log"; }; then echo "ok   $n: the counts of the run with --gauge: $(echo "$b" | cut -c1-120)"
else echo "FAIL $n: $(echo "$b" | cut -c1-160) (with --gauge alone: $(echo "$a" | cut -c1-160))"; fail=1; fi
n=kill_search; setup $n; run $n & sleep "$K1"
p=$(pgrep -P "$(cat "$W/$n/search.pid" 2> /dev/null)" 2> /dev/null | head -1); [ -n "$p" ] && kill -9 "$p"; wait
echo "     $n: search killed after $K1 s: $(cat "$W/$n/result.txt" | cut -c1-120)"; run $n; check $n
n=kill_leafcheck; setup $n; run $n & sleep "$K2"
p=$(cat "$W/$n/leafcheck.pid" 2> /dev/null); [ -n "$p" ] && kill -9 "$p"; wait
echo "     $n: leafcheck killed after $K2 s: $(cat "$W/$n/result.txt" | cut -c1-120)"; run $n; check $n
n=clean_stop; setup $n; run $n & sleep "$K3"; touch "$W/$n/STOP"; wait
echo "     $n: STOP after $K3 s: $(cat "$W/$n/result.txt" | cut -c1-120)"; run $n; check $n
# 5. the late checker (its own classes; the IPs come from Tomar's table, not from R)
late=$W/late_leafcheck.sh; printf '#!/bin/bash\nsleep 10\nexec %s/leafcheck "$@"\n' "$HERE" > "$late"; chmod +x "$late"
for cl in "620 21" "596 22"; do
  set -- $cl; n=late_c$1; d=$W/$n; rm -rf "$d"
  ( cd "$HERE" && RP4_DIR="$d" SECS=600 LEAFSECS=${LATELEAF:-600} CTH=1 GPU=0 LEAFCHECK="$late" timeout ${LATELIMIT:-900} bash run_plane4.sh "$1" "$2" 1 ) > "$d.out" 2>&1; rc=$?
  nj=$(grep -c . "$d/frontier3.txt"); ns=$(grep -c . "$d/state.txt"); sl=$(grep '^FINAL' "$d/search.log" | tail -1 | sed -E 's/.* leaves ([0-9]+) heavy.*/\1/')
  cl2=$(awk '/^leaves /{gsub(/:/,""); l+=$2} END{print l+0}' "$d/leafcheck.runs" 2> /dev/null)
  if [ $rc = 0 ] && [ "$ns" = "$nj" ] && [ "$sl" = "$cl2" ] && grep -q -E 'RAISED|OPEN' "$d/result.txt"; then
    echo "ok   $n: $nj jobs, $sl leaves checked: $(sed 's/;.*//' "$d/result.txt")"
  else echo "FAIL $n: rc $rc, jobs $ns of $nj, leaves of the search $sl, checked $cl2, result: $(cat "$d/result.txt" 2> /dev/null | cut -c1-100)"; fail=1; fi
done
# 6. SPLIT (LP0: the options that run_plane4.sh gives the search of a plane IP; --jobs F: only the jobs of the list F)
n=split; setup $n; d=$W/$n; LP0="--inherit 1 --lpadd 10 --donate 12"
seq 0 29 > "$W/$n.j1"; seq 0 1999 > "$W/$n.j2"
runs() { ( cd "$HERE" && RP4_DIR="$d" SECS=${TSECS:-600} CTH=2 GPU=0 bash run_plane4.sh 658 24 "$TH" ) >> "$W/$n.out" 2>&1; }
: > "$W/$n.out"
LPOPTS="$LP0 --jobs $W/$n.j1" runs; r1=$(cut -c1-90 "$d/result.txt"); s1=$(grep -c . "$d/state.txt")
SPLIT=2 LPOPTS="$LP0 --jobs $W/$n.j2" runs; r2=$(cut -c1-90 "$d/result.txt"); s2=$(grep -c . "$d/state.txt"); f2=$(grep -c . "$d/frontier3.txt")
SPLIT=1 runs
jobs=$(awk '{print $1}' "$d/state.txt" | sort -n | uniq | grep -c .); leaves=$(awk '{l+=$3} END{print l+0}' "$d/state.txt"); f3=$(grep -c . "$d/frontier3.txt")
if [ "$s1" = 30 ] && [ "$s2" = 2000 ] && [ "$f2" -gt 2000 ] && [ "$f3" -gt "$f2" ] && [ "$jobs" = "$f3" ] && [ "$(grep -c . "$d/state.txt")" = "$f3" ] \
   && [ "$leaves" = 78165 ] && grep -q 'RAISED to 25' "$d/result.txt" && [ ! -s "$d/completions.txt" ] && [ ! -e "$d/SPLITTING" ] \
   && [ "$(grep -c . "$d/frontier3.before_split1.txt")" = 60 ] && [ "$(grep -c . "$d/state.before_split1.txt")" = 30 ] \
   && [ "$(grep -c . "$d/frontier3.before_split2.txt")" = "$f2" ] && [ "$(grep -c . "$d/state.before_split2.txt")" = 2000 ] && [ -s "$d/split2.txt" ]; then
  echo "ok   $n: 30 of 60 jobs, then SPLIT=2 ($f2 jobs, 2000 run), then SPLIT=1 ($f3 jobs): each once, 78165 leaves, RAISED"
else echo "FAIL $n: after the first run: $s1 jobs ($r1); after SPLIT=2: $s2 of $f2 jobs ($r2); at the end: $jobs of $f3 jobs, state lines $(grep -c . "$d/state.txt"), leaves $leaves, result: $(cut -c1-100 "$d/result.txt")"; fail=1; fi
touch "$d/SPLITTING"; runs; rc=$?
if [ $rc = 1 ] && grep -q 'was cut off' "$d/result.txt"; then echo "ok   $n: a folder with the mark SPLITTING is refused"; else echo "FAIL $n: the mark SPLITTING: rc $rc, $(cut -c1-100 "$d/result.txt")"; fail=1; fi
rm -f "$d/SPLITTING"; runs
[ $fail = 0 ] && echo "all tests passed" || echo "SOME TESTS FAILED"
exit $fail
