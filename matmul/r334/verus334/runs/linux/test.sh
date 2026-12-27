#!/bin/bash
# The Linux test of the verified crate and its drivers (in the container rust:1.94-bookworm, no network).
set -u
cd /work/verus334/oracle || exit 2
uname -a; rustc --version
( cargo build --release --offline -j 2 2>&1 | tail -2 ) || { echo "FAIL build"; exit 1; }
K=/work/verus334/oracle/target/release
I=/work/in
fails=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fails=$((fails+1)); }
# the profile search alone: two jobs of class 658, the leaves of the unverified search
for j in j1:ref_j377 j5a:ref_j5; do jf=${j%%:*}; rf=${j##*:}
  r=$($K/ipsearch $I/ip658.txt $I/frontier3.txt $I/$jf.txt --out /tmp/o_$jf.txt --tuned 2>&1 | grep '^jobs')
  if cmp -s <(sort /tmp/o_$jf.txt) $I/$rf.txt && echo "$r" | grep -q "failed their check 0 "; then ok "ipsearch $jf: $r"; else bad "ipsearch $jf: $r"; fi
done
# raises through the verified ladder, with the spill
r=$($K/raise_v $I/table_v2.tsv $I/ip132.txt:132 $I/ip221.txt:221 --threads 2 2>&1 | grep -E '^RAISED|^NOT')
echo "$r"
echo "$r" | grep -q "RAISED class 132 from 18 to 19: 1 leaves" && echo "$r" | grep -q "RAISED class 221 from 21 to 22: 6 leaves" && ok "raise_v 132 and 221" || bad "raise_v 132 and 221"
# the second pass (2026-12-27): every leaf hard (--maxnodes 1), all refuted by the second pass
r=$($K/raise_v $I/table_v2.tsv $I/ip132.txt:132 $I/ip221.txt:221 --threads 2 --maxnodes 1 --secondmax 1000000 2>&1 | grep -E '^RAISED|^NOT|^second pass')
echo "$r"
echo "$r" | grep -q "RAISED class 221 from 21 to 22: 6 leaves" && echo "$r" | grep -q "^second pass: leaves 6 refuted 6 with a completion 0 over the limit 0 " && ok "raise_v 132 and 221, every leaf hard: refuted by the second pass" || bad "raise_v, the second pass"
# the one call on a short route with planted bounds (a test), and without one of them
printf 'raise 132 ip132.txt\nraise 221 ip221.txt\nlast 707 708\n' > $I/route.txt
r=$($K/rank334 $I/table_v2.tsv $I/route.txt --threads 2 --set 707=27,708=27 2>&1 | tail -1)
echo "$r" | grep -q "^PROVED" && ok "rank334 with planted bounds: PROVED" || bad "rank334 with planted bounds: $r"
r=$($K/rank334 $I/table_v2.tsv $I/route.txt --threads 2 --set 707=27 2>&1 | tail -1)
echo "$r" | grep -q "^NOT PROVED" && ok "rank334 without the planted bound of 708: NOT PROVED" || bad "rank334 without the bound of 708: $r"
[ $fails = 0 ] && echo "LINUX TEST PASSED" || echo "LINUX TEST: $fails FAILED"
