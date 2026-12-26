#!/bin/bash
# The gate of stage S9b (the completion search in lift mode) through examples/ksolve_v.rs --lift:
#  1. the four leaves of class 708 at L = 26 with a completion (../runs/scratch_keep_2026-12-25/allc/r4/four.a, read
#     only): refuted in lift mode, with the node counts and the numbers of completions of ../exp/allcomp: with the pair
#     symmetry 269, 2,459, 370, 336 nodes and 2 completions each; with the root rule only 58,081, 567,953, 45,097,
#     36,365 nodes (those of Tomar's own search) and 1,440, 104, 104, 192 completions;
#  2. 600 point leaves of class 707 (runs/s7/set/pt600.a), which have no completion: in lift mode every line (verdict
#     and node count) as in the normal mode;
#  3. planted: leaf 1 of class 708 with a full target in which its first completion has a lift that leaves a remainder
#     of rank 1, and one of rank 0 (made here from the SAT line of ../runs/raise4/c708_L26/completions.txt): the search
#     in lift mode finds a completion (SAT); the symmetry rules are off there (GL4 does not keep such a target, which
#     the verified check keeps_full finds).
# usage: bash runs/s9/gate_search.sh [WORK]
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
I=${I:-$HOME/projects/rank444-f2-search/src/search/inputs}
W=${1:-$(mktemp -d)}; mkdir -p "$W"
OUT=$HERE/runs/s9/gate_search.txt
( cd "$HERE" && cargo build -j 3 --release --offline --example ksolve_v > "$W/build.log" 2>&1 ) || { echo "FAIL build"; exit 1; }
cp "$HERE/target/release/examples/ksolve_v" "$W/ksolve_v" || exit 2; K=$W/ksolve_v
F=$R/runs/scratch_keep_2026-12-25/allc/r4/four.a
fails=0
: > "$OUT"
say() { echo "$1" | tee -a "$OUT"; }
say "S9b gate (the completion search in lift mode), $(date '+%Y-%m-%d %H:%M')"
counts() { grep -o "^[A-Z]* leaf[0-9]\|nodes [0-9]* lifts [0-9]*" "$1" | paste -d' ' - - | tr '\n' ';'; }
"$K" "$I/seeded334.tsv" 708 "$F" --lift --pairsym > "$W/four_pairsym.txt" 2> "$W/four_pairsym.err"
c=$(counts "$W/four_pairsym.txt")
if [ "$c" = "UNSAT leaf1 nodes 269 lifts 2;UNSAT leaf2 nodes 2459 lifts 2;UNSAT leaf3 nodes 370 lifts 2;UNSAT leaf4 nodes 336 lifts 2;" ]; then say "ok   four leaves, pair symmetry: $c"
else say "FAIL four leaves, pair symmetry: $c"; fails=$((fails+1)); fi
"$K" "$I/seeded334.tsv" 708 "$F" --lift > "$W/four_root.txt" 2> "$W/four_root.err"
c=$(counts "$W/four_root.txt")
if [ "$c" = "UNSAT leaf1 nodes 58081 lifts 1440;UNSAT leaf2 nodes 567953 lifts 104;UNSAT leaf3 nodes 45097 lifts 104;UNSAT leaf4 nodes 36365 lifts 192;" ]; then say "ok   four leaves, root rule only: $c"
else say "FAIL four leaves, root rule only: $c"; fails=$((fails+1)); fi
"$K" "$I/seeded334.tsv" 707 "$HERE/runs/s7/set/pt600.a" --pairsym > "$W/pt600_normal.txt" 2> "$W/pt600_normal.err"
"$K" "$I/seeded334.tsv" 707 "$HERE/runs/s7/set/pt600.a" --pairsym --lift > "$W/pt600_lift.txt" 2> "$W/pt600_lift.err"
n1=$(grep -c "^UNSAT" "$W/pt600_normal.txt")
if cmp -s <(grep -v "^TOTAL" "$W/pt600_normal.txt" | sed -E 's/ seconds.*//') <(grep -v "^TOTAL" "$W/pt600_lift.txt" | sed -E 's/ lifts 0$//; s/ seconds.*//') && [ "$n1" = 600 ]; then
  say "ok   pt600 (class 707): every line as in the normal mode, $n1 refuted, $(grep "^TOTAL" "$W/pt600_lift.txt" | grep -o 'nodes [0-9]*')"
else say "FAIL pt600: lines differ or not all refuted ($n1)"; fails=$((fails+1)); fi
for rank in 1 0; do
  python3 - "$R/runs/raise4/c708_L26/completions.txt" 84 $rank > "$W/full_planted$rank.txt" <<'PY'
import sys, random
random.seed(20261225)
line = [l for l in open(sys.argv[1]) if l.startswith('SAT')][0].split()
v = int(sys.argv[2]); rank = int(sys.argv[3])
def field(key, stop):
    i = line.index(key) + 1; out = []
    while i < len(line) and line[i] not in (stop, '|'):
        out.append(int(line[i])); i += 1
    return out
a = field('SAT', '|'); b = field('B', 'C'); c = field('C', '|')
lam = [random.random() < 0.5 for _ in a]
ts = [0] * 108
def add(av, bv, cv):
    for x in range(9):
        if (av >> x) & 1:
            for y in range(12):
                if (bv >> y) & 1:
                    ts[12 * x + y] ^= cv
for t in range(len(a)):
    add(a[t] ^ (v if lam[t] else 0), b[t], c[t])
if rank == 1:
    add(v, random.randrange(1, 4096), random.randrange(1, 4096))
print(' '.join(map(str, ts)))
PY
  head -1 "$F" > "$W/leaf1.a"
  "$K" "$I/seeded334.tsv" 708 "$W/leaf1.a" --lift --liftfull "$W/full_planted$rank.txt" > "$W/planted$rank.txt" 2> "$W/planted$rank.err"
  if grep -q "^SAT leaf1" "$W/planted$rank.txt" && grep -q "symmetry rules are off" "$W/planted$rank.err"; then say "ok   planted rank $rank: $(grep -o '^SAT leaf1\|nodes [0-9]* lifts [0-9]*' "$W/planted$rank.txt" | tr '\n' ' ')(symmetry rules off)"
  else say "FAIL planted rank $rank: $(grep -o '^[A-Z]* leaf1\|nodes [0-9]* lifts [0-9]*' "$W/planted$rank.txt" | tr '\n' ' ')"; fails=$((fails+1)); fi
done
[ $fails = 0 ] && say "S9b GATE PASSED" || say "S9b GATE: $fails FAILED"
