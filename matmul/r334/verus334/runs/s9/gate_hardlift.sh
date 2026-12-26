#!/bin/bash
# The gate of the node limits of lift mode (2026-12-26).  A leaf that its first completion search does not refute
# within the node limit is a hard leaf.  In lift mode the hard leaves are searched again after the rounds, one after
# another, each on one thread, with a second limit (src/ip_par.rs): lift mode cannot cut a leaf into pieces.  Before
# 2026-12-26 the drivers gave a lift step --maxnodes (default 2,000,000) as its first limit and --hardmax (default
# 1,000,000, the size of a piece in a normal raise) as its second, so no hard leaf of a lift step could be refuted.
# Now rank334 and raise_v give a lift step --liftmax (default: none) as both limits: every leaf of a lift step is
# searched to its end in its job, in the rounds, and a leaf over --liftmax ends the step with NOT PROVED.  The test
# driver liftjobs_v keeps --maxnodes as the first limit and takes --liftmax as the second, so that the path of the
# hard leaves in lift mode can be run; no earlier gate had a hard leaf in lift mode.
#  1. liftjobs_v on the four leaves of class 708 at L = 26 with a completion (the input of runs/s9/gate_liftjobs.sh),
#     lift mode, --maxnodes 10: 4 hard leaves, all refuted on one thread: ALL REFUTED; the nodes of the completion
#     search are at least the 3,434 of the four whole searches of runs/s9/gate_liftjobs.txt;
#  2. the same with --liftmax 100 (each leaf needs more than 200 nodes): NOT ALL REFUTED, with an open leaf of answer
#     2 (the node limit);
#  3. rank334 on the route `lift 707 P` (P: the point IP of class 707 at L = 25 made by ../ip334), --maxnodes 1: the
#     lift step does not take --maxnodes: NO LIFT class 707 (no small lift of 25 now), no hard leaf, the one leaf
#     refuted in its job with its 14 nodes, as in runs/s9/gate_raise.txt; the call itself returns false, as the
#     route has no last step;
#  4. rank334 on the same route with --liftmax 5 (the leaf needs 14 nodes): NOT PROVED no lift of class 707;
#  5. raise_v, the step lift:P:707, --liftmax 5: NOT PROVED.
# usage: [TH=4] bash runs/s9/gate_hardlift.sh [WORK]      (about 15 minutes on 4 threads)
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
W=${1:-$(mktemp -d)}; mkdir -p "$W"; cd "$W" || exit 2
TH=${TH:-4}
OUT=$HERE/runs/s9/gate_hardlift.txt
fails=0
say() { echo "$*" | tee -a "$OUT"; }
ok() { say "ok   $*"; }
bad() { say "FAIL $*"; fails=$((fails+1)); }
: > "$OUT"
rm -f l1.log l2.log g3.log g4.log g5.log r3.txt
say "gate of the node limits of lift mode, $(date '+%Y-%m-%d %H:%M'), $TH threads"
( cd "$HERE/oracle" && cargo build -j 3 --release --offline > "$W/build.log" 2>&1 ) || { say "FAIL build"; exit 1; }
for b in liftjobs_v rank334 raise_v; do cp "$HERE/oracle/target/release/$b" "$W/" || exit 2; done
T=$I/table_v2.tsv
IP8=$R/runs/raise4/c708_L26/ip.txt
C8=$R/runs/raise4/c708_L26/completions.txt
# 1 and 2: the four leaves of class 708, each a hard leaf
nice -n 10 ./liftjobs_v "$IP8" "$C8" 84 --lift --threads "$TH" --maxnodes 10 > l1.log 2>&1; rc=$?
kn=$(sed -nE 's/.*nodes of the completion search ([0-9]+);.*/\1/p' l1.log)
if [ $rc = 0 ] && grep -q "^ALL REFUTED" l1.log && grep -q "^lift mode: every job ran true; leaves 4 refuted [0-9]* with a completion 0 .*; hard leaves 4;" l1.log && [ "${kn:-0}" -ge 3434 ]; then
  ok "1 liftjobs_v, lift mode, every leaf hard: $(grep '^lift mode' l1.log | cut -c1-230)"
else bad "1 liftjobs_v, lift mode, every leaf hard: status $rc, $(grep -v '^open' l1.log | tail -2 | tr '\n' ' ' | cut -c1-300)"; fi
nice -n 10 ./liftjobs_v "$IP8" "$C8" 84 --lift --threads "$TH" --maxnodes 10 --liftmax 100 > l2.log 2>&1; rc=$?
if [ $rc = 0 ] && grep -q "^NOT ALL REFUTED" l2.log && grep -q "^open leaf (answer 2)" l2.log && ! grep -q "^open leaf (answer [13])" l2.log; then
  ok "2 liftjobs_v, lift mode with --liftmax 100: NOT ALL REFUTED, $(grep -c '^open leaf (answer 2)' l2.log) open leaf at the node limit"
else bad "2 liftjobs_v, lift mode with --liftmax 100: status $rc, $(tail -2 l2.log | tr '\n' ' ' | cut -c1-300)"; fi
# 3 to 5: the one leaf of class 707 at L = 25, through the route driver and the raise driver
"$R/ip334" "$I/seeded334.tsv" "$T" 707 25 ip707_25.txt > mkip.log 2>&1 || { say "FAIL ip334 (see $W/mkip.log)"; exit 1; }
printf 'lift 707 ip707_25.txt\n' > r3.txt
nice -n 10 ./rank334 "$T" r3.txt --threads "$TH" --maxnodes 1 > g3.log 2>&1; rc=$?
if [ $rc = 1 ] && grep -q "node limit of a leaf: none" g3.log && grep -q "^step 0: NO LIFT class 707 (no small lift of 25 now);" g3.log \
   && grep -q "hard leaves 0, " g3.log && grep -q " leaves 1 dropped " g3.log && grep -q "refuted 1 with a completion 0 over the limit 0 " g3.log \
   && grep -q "completion nodes 14 " g3.log && grep -q "^NOT PROVED: the call returned false" g3.log; then
  ok "3 rank334, lift 707 with --maxnodes 1: $(grep '^step 0: NO LIFT' g3.log | sed -E 's/; R .*jobs/; jobs/' | cut -c1-260)"
else bad "3 rank334, lift 707 with --maxnodes 1: status $rc, $(grep '^step 0' g3.log | tail -1 | cut -c1-300)"; fi
nice -n 10 ./rank334 "$T" r3.txt --threads "$TH" --liftmax 5 > g4.log 2>&1; rc=$?
if [ $rc = 1 ] && grep -q "node limit of a leaf: 5)" g4.log && grep -q "^step 0: NOT PROVED no lift of class 707" g4.log && grep -q "^  open leaf (answer 2)" g4.log; then
  ok "4 rank334, lift 707 with --liftmax 5: $(grep '^step 0: NOT PROVED' g4.log | cut -c1-90); $(grep -c '^  open leaf (answer 2)' g4.log) open leaf at the node limit"
else bad "4 rank334 with --liftmax 5: status $rc, $(grep '^step 0' g4.log | tail -1 | cut -c1-300)"; fi
nice -n 10 ./raise_v "$T" lift:ip707_25.txt:707 --threads "$TH" --liftmax 5 > g5.log 2>&1; rc=$?
if [ $rc = 1 ] && grep -q "^NOT PROVED no lift of class 707 at R = 25" g5.log; then
  ok "5 raise_v, lift:P:707 with --liftmax 5: $(grep '^NOT PROVED' g5.log | cut -c1-120)"
else bad "5 raise_v with --liftmax 5: status $rc, $(grep -E '^(NOT|NO LIFT|stage)' g5.log | tail -2 | tr '\n' ' ' | cut -c1-300)"; fi
[ $fails = 0 ] && say "LIFT LIMIT GATE PASSED" || say "LIFT LIMIT GATE: $fails FAILED"
