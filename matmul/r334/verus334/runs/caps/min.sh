#!/bin/bash
# runs/caps/min.sh DIR OUT : each raise of make.sh again in a call of its own, with the smallest table that its IP
# allows.  DIR is the folder of make.sh, OUT the folder of used.sh (it has rowcls_<step>.txt, the class of every row).
# For step n the table is: the bound of raise_<n>.txt for every class that a row of its IP names and for the class
# of the step, and 0 for every other class (--set gives all 710 values, so nothing of table_v2.tsv but the bases is
# left).  A class with the bound 0 is no premise: every decomposition has 0 terms at least.  So the result line of
# call n is conditional on the listed classes alone.  The calls of the steps 3 and 4 take the bounds that earlier
# steps raised (689=23, 690=23, 412=22) as values of their tables.
# Output in DIR: set_min_<n>.txt (the table, c=b for every class), route_min_<n>.txt, min_<n>.log and
# min_<n>.record (the driver's lines), min.txt (a summary: per call the premise by dimension and the result line).
# TH threads (default 4) at nice 10, at most 2 hours a call.  Every call ends with "NOT PROVED" and the exit code 1,
# as run.sh does: the route has no last step.
set -u
D=${1:?the folder of make.sh}; O=${2:?the folder of used.sh}
HERE=$(cd "$(dirname "$0")/../.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
BIN=$HERE/oracle/target/release/rank334
O=$(cd "$O" && pwd); cd "$D" || exit 2
: > min.txt
n=0
grep '^raise' route.txt | while read -r _ c f; do
  n=$((n + 1))
  python3 -I - "$I/seeded334.tsv" "raise_$n.txt" "$O/rowcls_$n.txt" "$c" > "set_min_$n.txt" 2> "min_prem_$n.txt" <<'PY' || { echo "the table of call $n failed"; exit 1; }
import csv, sys
dim = {int(r['idx']): int(r['dim']) for r in csv.DictReader(open(sys.argv[1]), delimiter='\t')}
b = dict((int(e.split('=')[0]), int(e.split('=')[1])) for e in open(sys.argv[2]).read().strip().split(','))
used = {int(l) for l in open(sys.argv[3])} | {int(sys.argv[4])}
t = {k: (b[k] if k in used else 0) for k in sorted(b)}
print(','.join('%d=%d' % (k, v) for k, v in t.items()))
nz = [k for k, v in t.items() if v > 0]
sys.stderr.write(f'premise: {len(nz)} classes with a bound above 0 (every other class: 0)\n')
for d in sorted({dim[k] for k in nz}):
    sys.stderr.write(f'  dimension {d}: ' + ', '.join(f'{k}={t[k]}' for k in nz if dim[k] == d) + '\n')
PY
  echo "raise $c $f" > "route_min_$n.txt"
  rm -f "min_$n.log" "min_$n.record"
  t0=$(date +%s)
  nice -n 10 timeout 7200 "$BIN" "$I/table_v2.tsv" "route_min_$n.txt" --threads "${TH:-4}" --set "$(cat "set_min_$n.txt")" --record "min_$n.record" > "min_$n.log" 2>&1
  rc=$?
  { echo "call $n: class $c with $f; exit code $rc; $(( $(date +%s) - t0 )) s; $(date '+%F %T')"
    cat "min_prem_$n.txt"
    grep -E "^step 0: (RAISED|NOT RAISED)" "min_$n.log" | sed 's/^/  result: /'
    grep "^bounds above the table" "min_$n.log" | sed 's/.*has its bound): /  bounds above the table of the call at its end: /'
  } >> min.txt
  rm -f "min_prem_$n.txt"
done
