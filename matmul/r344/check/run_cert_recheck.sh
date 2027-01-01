#!/bin/bash
# run_cert_recheck.sh WP IN : the independent check of the certificates of ../out (S32 of ../ANALYSIS.md), about one
# minute on one thread, each step at nice 10 with a time limit; the output goes to out/cert_recheck.out.
#   WP   the unpacked repository of Wu and Peng (only the row comparison reads it)
#   IN   the folder with seeded334.tsv and table_v2.tsv of Tomar's search archive (only the row comparison)
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
WP=${1:?the repository of Wu and Peng}; IN=${2:?the folder of Tomar inputs}
OUT="$HERE/../out"
CD="11:6,13:4,14:1,15:1,16:1,17:1,18-32:0"
CK="9:0,11:6,13:4,14:1,15:1,16:1,17:1,18:1,19-32:0"
TMP=$(mktemp -d)
mkdir -p "$HERE/out"
lim() { perl -e 'alarm shift; exec @ARGV' "$@"; }
chk() { echo; echo "##### cert_recheck.py $(basename "$1") ${*:2}"; lim 200 nice -n 10 python3 -I "$HERE/cert_recheck.py" "$@"; echo "rc $?"; }
{ date '+%Y-%m-%d %H:%M:%S'
  echo "the certificates (each must HOLD):"
  chk "$OUT/cert_D.txt" --caps $CD --limits 3,1,2
  chk "$OUT/cert_K.txt" --caps $CK --limits 3,1,2
  chk "$OUT/cert_K_lean.txt" --caps $CK --limits 3,1,2
  chk "$OUT/cert_K_lean.txt" --caps $CK --limits 3,1,2 --no-x7
  echo; echo "negative controls (each must be REJECTED):"
  python3 -I - "$OUT/cert_D.txt" "$TMP" <<'PY'
import sys
from pathlib import Path
src, out = Path(sys.argv[1]), Path(sys.argv[2])
lines = src.read_text().splitlines()
body = [i for i, l in enumerate(lines) if l and not l.startswith('#')]
k = body[len(body) // 2]
f = lines[k].split(' ', 3)
num, den = f[2].split('/')
mod = list(lines); mod[k] = ' '.join([f[0], f[1], '%d/%s' % (2 * int(num), den), f[3]])
(out / 'cert_D_doubled.txt').write_text('\n'.join(mod) + '\n')
mod = [l for l in lines if not l.endswith("('x5',)")]
assert len(mod) == len(lines) - 1
(out / 'cert_D_no_x5.txt').write_text('\n'.join(mod) + '\n')
k = body[-3]
f = lines[k].split(' ', 3)
mod = list(lines); mod[k] = ' '.join([f[0], f[1], '-' + f[2], f[3]])
(out / 'cert_D_negative.txt').write_text('\n'.join(mod) + '\n')
PY
  chk "$TMP/cert_D_doubled.txt" --caps $CD --limits 3,1,2
  chk "$TMP/cert_D_no_x5.txt" --caps $CD --limits 3,1,2
  chk "$TMP/cert_D_negative.txt" --caps $CD --limits 3,1,2
  chk "$OUT/cert_D.txt" --caps $CD --limits 5,1,2
  chk "$OUT/cert_D.txt" --caps $CD --limits 3,1,2 --no-x6
  chk "$OUT/cert_K_lean.txt" --caps $CK --limits 3,1,2 --no-x6
  echo; echo "##### cert_rows_compare.py"
  lim 300 nice -n 10 python3 -I "$HERE/cert_rows_compare.py" "$WP" "$IN"; echo "rc $?"
  date '+%Y-%m-%d %H:%M:%S'; } > "$HERE/out/cert_recheck.out" 2>&1
rm -rf "$TMP"
grep -E "^#####|^RESULT|^case |^rc " "$HERE/out/cert_recheck.out" | cut -c1-210
