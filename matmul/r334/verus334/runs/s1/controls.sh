#!/bin/bash
# runs/s1/controls.sh [WORKDIR] : negative controls of stage S1.  Each plants one fault in a scratch copy of the crate;
# Verus must then report an error.  Output: controls.txt beside this script (one line a control).
set -u
HERE=$(cd "$(dirname "$0")" && pwd); CR=$(cd "$HERE/../.." && pwd)
W=${1:-$(mktemp -d)}; mkdir -p "$W"; NT=${NT:-3}
OUT=$HERE/controls.txt; : > "$OUT"
# one snapshot of the crate for all controls, so that work on the crate during the run does not change them
rm -rf "$W/base"; mkdir -p "$W/base"; cp -R "$CR/src" "$CR/build.sh" "$W/base/"
( cd "$W/base" && NT=$NT sh build.sh ) > "$W/base.out" 2>&1
BASE=$(grep 'verification results' "$W/base.out")
control() {  # name file python-regex replacement
  local name=$1 file=$2 pat=$3 rep=$4
  rm -rf "$W/c"; mkdir -p "$W/c"; cp -R "$W/base/src" "$W/base/build.sh" "$W/c/"
  python3 -I - "$W/c/src/$file" "$pat" "$rep" <<'PY' || { echo "FAIL $name: the fault could not be planted" >> "$OUT"; return; }
import re, sys
p, pat, rep = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(p).read()
n = len(re.findall(pat, s))
if n != 1:
    sys.exit('pattern found %d times' % n)
open(p, 'w').write(re.sub(pat, rep, s))
PY
  ( cd "$W/c" && NT=$NT sh build.sh ) > "$W/c.out" 2>&1
  r=$(grep 'verification results' "$W/c.out")
  # a control counts only when Verus ran to its end and reported an error of verification (a fault that does not
  # compile says nothing)
  if [ -z "$r" ]; then echo "FAIL $name: Verus gave no result line (the planted text does not compile?)" >> "$OUT"
  elif echo "$r" | grep -q ' 0 errors'; then echo "FAIL $name: Verus did not reject it ($r)" >> "$OUT"
  else echo "ok   $name: rejected ($r)" >> "$OUT"; fi
}
echo "negative controls of stage S1, $(date '+%F %T'); the crate without a fault: $BASE" >> "$OUT"
echo "$BASE" | grep -q ' 0 errors' || { echo "FAIL the crate itself does not verify" >> "$OUT"; cat "$OUT"; exit 1; }
control "check_sym that never compares the image with the target" ip_sym.rs 'if v != trows\[12 \* x \+ y2\] \{' 'if v != trows[12 * x + y2] && false {'
control "nz_exec that leaves out the vector 4095" ip_sym.rs 'for w in 1\.\.4096u16' 'for w in 1..4095u16'
control "check_sym that takes 12 functionals for a first factor" ip_sym.rs 'if k > 9 \|\| prow\.len\(\) != 9 \|\|' 'if k > 12 || prow.len() != 9 ||'
control "the quotient target with slice 8 left out" quo.rs 'while x < 9\n(\s+)invariant\n(\s+)x <= 9,\n(\s+)y < 12,' 'while x < 8\n\1invariant\n\2x <= 9,\n\3y < 12,'
control "the swap lemma for second factors of any size" quot.rs 'forall\|t: int\| 0 <= t < r ==> #\[trigger\] b\[t\] < 4096,\n    ensures\n        decomp_mod\(tswap\(ts\), s, a, c, b, r\),' 'true,\n    ensures\n        decomp_mod(tswap(ts), s, a, c, b, r),'
control "a row of <3,3,4> with the wrong bit" top.rs '1u16 << \(\(3 \* \(y % 4\) \+ x / 3\) as u16\)' '1u16 << ((3 * (y % 4) + x % 3) as u16)'
control "padding with a third factor that may be zero" quot.rs 'cv < 4096 && cp < 4 ==> \(cv \^ cp\) < 4096' 'cv < 4096 && cp < 4 ==> (cv ^ cp) < 8192'
cat "$OUT"
