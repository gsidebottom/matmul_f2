#!/bin/bash
# runs/caps/used.sh DIR OUT : which class bounds does each IP of make.sh use?  Makes every IP again in the folder OUT
# (outside the repository; it is created) with the --raise list of DIR and --rowcls, compares it with the IP of
# DIR, and prints for every step the classes of its rows: the dimension, the number of rows, the bound of the class
# in the --raise list and the cap L - bound.  A class with the bound 0 gives rows that say nothing (cap L).
set -u
D=${1:?the folder of make.sh}; O=${2:?a folder for the copies}
B334=${B334:-$HOME/projects/rank444-f2-search}; B=$B334/bin; I=$B334/src/search/inputs
D=$(cd "$D" && pwd); mkdir -p "$O" || exit 2; O=$(cd "$O" && pwd)
n=0
grep '^raise' "$D/route.txt" | while read -r _ c f; do
  n=$((n + 1)); L=$(head -1 "$D/$f" | cut -d' ' -f2)
  "$B/mkipS9" "$I/seeded334.tsv" "$c" "$L" "$O/$f" --raise "$(cat "$D/raise_$n.txt")" --maxgroup 2048 --rowcls "$O/rowcls_$n.txt" > /dev/null 2>&1 || { echo "mkipS9 failed at step $n"; exit 1; }
  cmp -s "$D/$f" "$O/$f" || { echo "step $n: the IP made again DIFFERS from $f"; exit 1; }
  python3 -I - "$I/seeded334.tsv" "$D/raise_$n.txt" "$O/rowcls_$n.txt" "$n" "$c" "$L" "$f" <<'PY'
import csv, sys, collections
dim = {int(r['idx']): int(r['dim']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
b = dict((int(e.split('=')[0]), int(e.split('=')[1])) for e in open(sys.argv[2]).read().strip().split(','))
rows = collections.Counter(int(l) for l in open(sys.argv[3]))
n, c, L, f = sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
used = sorted(k for k in rows if b[k] > 0); zero = sorted(k for k in rows if b[k] == 0)
print(f'step {n}: class {c} at L = {L} ({f}, made again: equal): {sum(rows.values())} rows of {len(rows)} classes; '
      f'{len(used)} classes with a bound above 0, {len(zero)} with the bound 0 {zero}')
for d in sorted({dim[k] for k in used}):
    print(f'  dimension {d}: ' + ', '.join(f'{k}={b[k]}' for k in used if dim[k] == d))
PY
done
