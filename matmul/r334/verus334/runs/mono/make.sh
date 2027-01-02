#!/bin/bash
# runs/mono/make.sh DIR : the route of ../caps with its three set values as steps of the verified call.
#   mono 689 596, mono 690 601, mono 706 691 : the classes 689, 690 and 706 get 22, 22 and 24 by a containment
#   raise 689, raise 690, raise 412, raise 706 : the four raises of ../caps, with the same IP files
# Two tables for the run (run.sh):
#   --set 690=0        Tomar's table_v2.tsv, the column cert_lb (no value: 0), without its value 23 for class 690;
#   set_min.txt        the smallest table: the cert_lb of every class that a row of the four IPs names, but the
#                      classes 689, 690 and 706, and 0 for every other class.  It is the table of the fourth call of
#                      ../caps/min.sh (../caps/rec/set_min_4.txt) with 689, 690 and 706 at 0 and class 412 at its
#                      cert_lb 21, which the route raises itself.
# The IP files are made by ../caps/make.sh and must have the sha256 values of ../caps/rec/sha256.txt.
# Output in DIR: the files of ../caps/make.sh, route_mono.txt, set_min.txt, sha256_mono.txt.
set -u
D=${1:?the folder for the IP files and the route}
HERE=$(cd "$(dirname "$0")" && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
bash "$HERE/../caps/make.sh" "$D" || exit 1
D=$(cd "$D" && pwd); cd "$D" || exit 2
shasum -a 256 -c "$HERE/../caps/rec/sha256.txt" > sha256_check.txt 2>&1 || { echo "an IP file differs from the record of ../caps (see sha256_check.txt)"; exit 1; }
{ echo "# the table: --set 690=0, or the smallest table set_min.txt"
  echo "# the three values that ../caps set, as steps: a containment gives each class the bound of a class above it"
  echo "mono 689 596"
  echo "mono 690 601"
  echo "mono 706 691"
  echo "# the four raises of ../caps"
  grep '^raise' route.txt; } > route_mono.txt
python3 -I - "$I/table_v2.tsv" "$HERE/../caps/rec/set_min_4.txt" > set_min.txt <<'PY' || { echo "the smallest table failed"; exit 1; }
import csv, sys
t = list(csv.DictReader(open(sys.argv[1]), delimiter='\t'))
cert = [int(r['cert_lb']) if r['cert_lb'].strip().isdigit() else 0 for r in t]
used = dict((int(e.split('=')[0]), int(e.split('=')[1])) for e in open(sys.argv[2]).read().strip().split(','))
assert len(cert) == 710 and len(used) == 710
out = {}
for c in range(710):
    v = cert[c] if used[c] > 0 else 0
    if c in (689, 690, 706): v = 0
    out[c] = v
# every value is the cert_lb of its class or 0, and the three classes above the containments are there
assert all(v in (0, cert[c]) for c, v in out.items()) and out[596] == 22 and out[601] == 22 and out[691] == 24 and out[412] == 21
print(','.join('%d=%d' % (c, v) for c, v in out.items()))
sys.stderr.write('set_min.txt: %d classes with a bound above 0\n' % sum(1 for v in out.values() if v > 0))
PY
shasum -a 256 route_mono.txt set_min.txt > sha256_mono.txt
echo "route_mono.txt: $(grep -c '^mono' route_mono.txt) containments, $(grep -c '^raise' route_mono.txt) raises"
