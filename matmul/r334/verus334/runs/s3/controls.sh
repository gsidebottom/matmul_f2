#!/bin/bash
# runs/s3/controls.sh [WORKDIR] : negative controls of stage S3 (the profile search and its certificates).  Each
# plants one fault in a scratch copy of the crate; Verus must then report an error.  Output: controls.txt beside
# this script (one line a control).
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
echo "negative controls of stage S3, $(date '+%F %T'); the crate without a fault: $BASE" >> "$OUT"
echo "$BASE" | grep -q ' 0 errors' || { echo "FAIL the crate itself does not verify" >> "$OUT"; cat "$OUT"; exit 1; }
# --- the cuts of one row (ip_dfs.rs)
control "a row that ends the node when its bound equals the open slots" ip_dfs.rs 'if c > cap \|\| \(\(cap - c\) as u64 \+ o as u64\) < rem \{' 'if c > cap || ((cap - c) as u64 + o as u64) <= rem {'
control "the bound of the next element one too low" ip_dfs.rs 'if u < \*hi && cut_row_upper\(md, fm, q, i, u, rem, Ghost\(p\)\) \{\n                    \*hi = u \+ 1;' 'if u < *hi && cut_row_upper(md, fm, q, i, u, rem, Ghost(p)) {\n                    *hi = u;'
control "a row with one place left taken as full" ip_dfs.rs 'if c >= md\.cap\[i\] as u32 \{\n        let q2 = i_and_andn' 'if c + 1 >= md.cap[i] as u32 {\n        let q2 = i_and_andn'
# --- the cuts of a dual (ip_dfs.rs, ip_cert.rs)
control "a dual that ends the node when its value equals the open slots" ip_dfs.rs 'let ghost gp = posf\(md, dr, dy\);\n        if b < need \{' 'let ghost gp = posf(md, dr, dy);\n        if b <= need {'
control "the fixing step for a cost equal to the gap" ip_dfs.rs 'if cost > gap \{\n                    let ghost q1 = \*q;' 'if cost >= gap {\n                    let ghost q1 = *q;'
control "the required element for a cost equal to the gap" ip_dfs.rs 'if cost > gap \{\n                proof \{\n                    let d = p\.len\(\) as int;' 'if cost >= gap {\n                proof {\n                    let d = p.len() as int;'
control "the run of the fixing step through first copies" ip_dfs.rs 'while go && cost <= gap && x >= 1 && !i_get\(&md\.first, x\) && \(!has_last \|\| last \+ 1 < x\)' 'while go && cost <= gap && x >= 1 && (!has_last || last + 1 < x)'
control "the run of the required element through first copies" ip_dfs.rs 'while cost <= gap && x \+ 1 < INB && !i_get\(&md\.first, x \+ 1\)' 'while cost <= gap && x + 1 < INB'
control "the bound of the next element from a dual, one too low" ip_dfs.rs 'if ok && u < \*hi \{\n                    \*hi = u \+ 1;' 'if ok && u < *hi {\n                    *hi = u;'
control "a dual whose rows are not added to T" ip_cert.rs '        add_row\(t, &md\.rows\[i\], y, Ghost\(j \* YMAX\)\);\n' ''
control "a dual with the capacity of a row in place of its room" ip_cert.rs 'let room = \(cap - c\) as u64;' 'let room = cap as u64;'
control "a dual without the open elements below the scale" ip_cert.rs 'if v < SC \{\n                qv = qv \+ \(SC - v\);' 'if v < SC && false {\n                qv = qv + (SC - v);'
control "the count of a row over the open elements in place of the prefix" ip_cert.rs 'let a = i_and\(&md\.rows\[i\], pset\);\n    proof \{\n        let rp = md\.rowp\(i as int\);' 'let a = *pset;\n    proof {\n        let rp = md.rowp(i as int);'
# --- the search (ip_dfs.rs, ip_bits.rs)
control "a child that keeps the open elements below its own element" ip_dfs.rs 'let cu = i_and\(&q, &md\.above\[u\]\);\n                    let ghost cc = \*cn;' 'let cu = q;\n                    let ghost cc = *cn;'
control "candidates that must be first copies and follow the prefix at once" ip_dfs.rs 'if i_get\(&md\.first, u\) \|\| follows \{' 'if i_get(&md.first, u) && follows {'
control "a candidate loop that stops one element early" ip_dfs.rs 'while u < hi\n            invariant\n                u <= INB,' 'while u + 1 < hi\n            invariant\n                u <= INB,'
control "a full sequence dropped for a row that it fills exactly" ip_dfs.rs 'if c > md\.cap\[i\] as u32 \{\n                    self\.ndrop' 'if c >= md.cap[i] as u32 {\n                    self.ndrop'
control "children kept when the canonicity test rejects them" ip_dfs.rs 'let okc = cn\.canon_child\(md, &self\.set, d, u\);\n                if okc \{' 'let okc = cn.canon_child(md, &self.set, d, u);\n                if !okc {'
control "the next element of a set, from the word after the next" ip_bits.rs '        w = w \+ 1;\n        if w < IW \{\n            bits = m\[w\];' '        w = w + 2;\n        if w < IW {\n            bits = m[w];'
control "a dual evaluated on the T of the dual before it" ip_cert.rs '        t\.set\(e, 0\);\n        e = e \+ 1;' '        e = e + 1;'
cat "$OUT"
