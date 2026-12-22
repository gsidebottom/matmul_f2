#!/bin/bash
# bench/m4f_tests.sh WORKDIR : tests of lineenum9m4f (lineenum9vrf with label caps up to 4, derived by mk_m4f.py).
#   1. an IP without a cap of 4 (class 658, L = 24, the 60 benchmark jobs): the node counts, the LP counts and the
#      leaves of lineenum9vrf, on one thread (on several threads the LP counts of two runs of one program differ by a
#      few: a thread keeps the duals of its earlier jobs for the tests at the same depth);
#   2. the 12 sub-problems of bench/m4f_sub.txt (plane 683, L = 24, where a label may occur four times; 30 labels
#      forbidden, so that Tomar's lineenum9m4 finishes in seconds): the leaves of his lineenum9m4 with his options,
#      each once, and the same leaves with a label four times;
#   3. on two of them: the build with -DCHECKNEED (the popcount needs and the weighted dual check against his code,
#      at every node), and the work sharing (--donate 12, 6 threads): the same leaves.
# R: the folder with ip.txt and frontier3.txt of class 658 (default ../runs/raise/c658_L24, as bench/run.sh).
# B334: Tomar's search archive (programs in bin/, inputs in src/search/inputs; default ~/projects/rank444-f2-search).
# PARTS: the parts to run (default "1 2 3").
set -u
W=${1:?work folder}; HERE=$(cd "$(dirname "$0")/.." && pwd); R=${R:-$(cd "$HERE/.." && pwd)/runs/raise/c658_L24}
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
SH=$HERE/../../r22/tomar_port_2026-12-08/shim; H=${HIGHS_LIB:-$(brew --prefix 2> /dev/null)/lib}
mkdir -p "$W" && cd "$W" || exit 2
E="env INHTAU=0.5 WARMX=1 WXI=1e-8 FREEX=1 SKIPX=2"; O="--sepmode 1 --inherit 1 --lpadd 10 --sibk 4 --seed 1"; fail=0
PARTS=" ${PARTS:-1 2 3} "
if [ "${PARTS/ 1 /}" != "$PARTS" ]; then
echo "== 1. class 658, L = 24, the 60 benchmark jobs (no label cap of 4), 1 thread"
for b in lineenum9vrf lineenum9m4f; do
  $E "$HERE/$b" "$R/ip.txt" --lp 1 23 $O --threads 1 --frontierfile "$R/frontier3.txt" --jobs "$HERE/bench/jobs60.txt" --state st_$b.txt --out lv_$b.txt > run_$b.log 2>&1
  echo "$b: nodes $(grep -E '^depth hist' run_$b.log | sed 's/depth hist: //' | tr ' ' '\n' | awk '{s+=$1} END{print s}'), $(grep -E '^warm LPs' run_$b.log | cut -c1-95), leaves $(grep -c . lv_$b.txt)"
done
if cmp -s <(sort lv_lineenum9vrf.txt) <(sort lv_lineenum9m4f.txt) && cmp -s <(sort -n st_lineenum9vrf.txt | awk '{print $1,$2,$3}') <(sort -n st_lineenum9m4f.txt | awk '{print $1,$2,$3}') \
   && [ "$(grep -E '^depth hist|^warm LPs' run_lineenum9vrf.log)" = "$(grep -E '^depth hist|^warm LPs' run_lineenum9m4f.log)" ]; then
  echo "ok   the same leaves, the same nodes and leaves of every job, the same nodes by depth and LP counts"
else echo "FAIL lineenum9m4f differs from lineenum9vrf"; fail=1; fi
fi
if [ "${PARTS/ 2 /}" != "$PARTS" ] || [ "${PARTS/ 3 /}" != "$PARTS" ]; then
echo "== 2. plane 683, L = 24: the sub-problems of bench/m4f_sub.txt, his lineenum9m4 against lineenum9m4f (3 threads)"
RAISE=$(python3 -I - "$I/seeded334.tsv" <<'PY'
import csv, sys
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
s = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
print(','.join('%d=%d' % (c, s[c] + 1) for c in RL + PL))
PY
)
"$B/mkipS9" "$I/seeded334.tsv" 683 24 ip683.txt --raise "$RAISE" --maxgroup 2048 > mkip683.log 2>&1 || { echo "FAIL mkipS9"; exit 1; }
echo "$(tail -2 mkip683.log | head -1)"
python3 - "$HERE/bench/m4f_sub.txt" <<'PY'
import sys
T = open('ip683.txt').read().split('\n')
g = next(i for i, l in enumerate(T) if l.startswith('G'))
for ln in open(sys.argv[1]):
    if ln.startswith('#') or not ln.strip(): continue
    name, labs = ln.split(':'); U = list(T); U[g:g] = ['C 4 0 1 %s' % l for l in labs.split()]
    open(name.strip() + '.txt', 'w').write('\n'.join(U))
PY
tot=0; tot4=0
for t in 0 1 2 3 4 5 6 7 8 9 10 11; do
  "$B/lineenum9m4" k_$t.txt --lp 1 23 --sepmode 1 --inherit 0 --lpadd 50 --sibk 4 --threads 3 --frontier 3 --seed 1 --out k_$t.his > k_$t.hislog 2>&1
  $E "$HERE/lineenum9m4f" k_$t.txt --lp 1 23 $O --threads 3 --frontier 3 --out k_$t.m4f > k_$t.m4flog 2>&1
  r=$(python3 - k_$t.his k_$t.m4f <<'PY'
import sys, collections
def load(f): return collections.Counter(tuple(sorted(map(int, l.split()))) for l in open(f) if l.strip() and not l.startswith('#'))
a, b = load(sys.argv[1]), load(sys.argv[2])
f4 = lambda c: {k for k in c if max(collections.Counter(k).values()) >= 4}
ok = a and set(a) == set(b) and max(a.values()) == 1 and max(b.values()) == 1 and f4(a) == f4(b) and len(f4(a)) > 0
print('%s %d %d' % ('ok' if ok else 'FAIL', sum(b.values()), len(f4(b))))
PY
)
  set -- $r; [ "$1" = ok ] || fail=1; tot=$((tot+$2)); tot4=$((tot4+$3))
  echo "$1   k_$t: leaves $2 (his $(grep -c . k_$t.his)), with a label four times $3; nodes: his $(grep -E '^depth hist' k_$t.hislog | sed 's/depth hist: //' | tr ' ' '\n' | awk '{s+=$1} END{print s}'), lineenum9m4f $(grep -E '^depth hist' k_$t.m4flog | sed 's/depth hist: //' | tr ' ' '\n' | awk '{s+=$1} END{print s}')"
done
echo "all 12: $tot leaves, $tot4 with a label four times"
fi
if [ "${PARTS/ 3 /}" != "$PARTS" ]; then
echo "== 3. on k_8 and k_11: the build with -DCHECKNEED, and the work sharing on 6 threads"
clang++ -O3 -mcpu=native -std=c++17 -pthread -DNW=1 -DFASTLP -DCHECKNEED -I"$SH" -I"$HERE" "$HERE/lineenum9m4f.cc" -o m4f_chk -L"$H" -lhighs -Wl,-rpath,"$H" || { echo "FAIL build"; exit 1; }
for t in 8 11; do
  $E ./m4f_chk k_$t.txt --lp 1 23 $O --threads 3 --frontier 3 --out k_$t.chk > k_$t.chklog 2>&1; rc=$?
  if [ $rc = 0 ] && cmp -s <(sort k_$t.chk) <(sort k_$t.m4f); then echo "ok   k_$t with -DCHECKNEED: no mismatch, the same leaves"; else echo "FAIL k_$t with -DCHECKNEED (rc $rc)"; fail=1; fi
  $E "$HERE/lineenum9m4f" k_$t.txt --lp 1 23 $O --donate 12 --threads 6 --frontier 3 --out k_$t.don > k_$t.donlog 2>&1; rc=$?
  if [ $rc = 0 ] && cmp -s <(sort k_$t.don) <(sort k_$t.m4f); then echo "ok   k_$t with --donate 12 on 6 threads: the same leaves"; else echo "FAIL k_$t with --donate 12 (rc $rc)"; fail=1; fi
done
fi
[ $fail = 0 ] && echo "all tests passed" || echo "SOME TESTS FAILED"
exit $fail
