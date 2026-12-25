#!/bin/bash
# runs/s2/controls.sh [WORKDIR] : negative controls of stage S2.  Each plants one fault in a scratch copy of the crate;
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
echo "negative controls of stage S2, $(date '+%F %T'); the crate without a fault: $BASE" >> "$OUT"
echo "$BASE" | grep -q ' 0 errors' || { echo "FAIL the crate itself does not verify" >> "$OUT"; cat "$OUT"; exit 1; }
# --- the rules of a term, the walk, the systems (kcand.rs, kcount.rs, lsys.rs, kinf.rs)
control "count that leaves out the first second factor of the walk" kcount.rs '1 <= g2 < g && comb\(basis@, gray\(g2\), nf as int\) != 0 ==> !#\[trigger\] self\.grules\(' '2 <= g2 < g && comb(basis@, gray(g2), nf as int) != 0 ==> !#[trigger] self.grules('
control "count that takes a system with a contradiction as one with solutions" kcount.rs 'if !s\.bad \{\n(\s+)let rk = s\.rank\(\);\n(\s+)proof \{\n(\s+)let sh = \(12 - rk\) as u64;\n(\s+)assert\(sh <= 12 ==> \(1u64 << sh\) <= 4096u64 && \(1u64 << sh\) >= 1u64\) by \(bit_vector\);\n(\s+)\}\n(\s+)tot = tot \+ \(1u64 << \(\(12 - rk\) as u64\)\);\n(\s+)if tot > cap \{\n(\s+)return tot;\n(\s+)\}\n(\s+)\} else \{\n(\s+)proof \{\n(\s+)assert forall\|c: u16\| !#\[trigger\] self\.grules' 'if s.bad {\n\1let rk = s.rank();\n\2proof {\n\3let sh = (12 - rk) as u64;\n\4assert(sh <= 12 ==> (1u64 << sh) <= 4096u64 && (1u64 << sh) >= 1u64) by (bit_vector);\n\5}\n\6tot = tot + (1u64 << ((12 - rk) as u64));\n\7if tot > cap {\n\8return tot;\n\9}\n\g<10>} else {\n\g<11>proof {\n\g<12>assert forall|c: u16| !#[trigger] self.grules'
control "list without the particular solution of a system" kcount.rs 'if c != 0 && \(!use_m \|\| cbit_exec\(m, c\)\) \{\n        let ghost prev = out@;\n        out\.push\(\(b, c\)\);' 'if false {\n        let ghost prev = out@;\n        out.push((b, c));'
control "a system of third factors without the equation c . x = 1" kcand.rs 's\.add\(xv, 1\);' 's.add(xv, 0);'
control "a null basis that skips the last place without an equation" lsys.rs 'while f < 12\n(\s+)invariant\n(\s+)f <= 12,\n(\s+)nf <= f,' 'while f < 11\n\1invariant\n\2f <= 12,\n\3nf <= f,'
control "the rule of a functional with slack 1 applied when b is orthogonal to its left kernel" kcand.rs 'if mcur\[q\] != 0 \{' 'if mcur[q] == 0 {'
control "a walk that never changes the vector x of a tight functional" kcand.rs 'let v = xcur\[q\] \^ xb\[q \* 12 \+ j\];' 'let v = xcur[q];'
control "update_info that keeps the old rank" kinf.rs 'i\.rk = rk;' 'i.rk = old_i.rk;'
# --- the rule for equal first factors (gauge.rs, kgauge.rs, kcount.rs)
control "a normal form without the premise that no shorter instance has a completion" gauge.rs 'completion_of\(ts, a, b, c\),\n        short_free\(ts, xl, r\),\n    ensures\n        completion_of\(ts, a, out\.0, out\.1\),' 'completion_of(ts, a, b, c),\n    ensures\n        completion_of(ts, a, out.0, out.1),'
control "a least place of the leading bit that is one too high" kgauge.rs 'let w = hb\(bs\[n - 1\]\) \+ \(ccount\(samev\(a, a\[l\]\), l\) - ccount\(samev\(a, a\[l\]\), n - 1\)\);' 'let w = hb(bs[n - 1]) + (ccount(samev(a, a[l]), l) - ccount(samev(a, a[l]), n - 1)) + 1;'
control "the bits of the terms after l taken as bits that the second factor must not have" kgauge.rs 'if a\[n - 1\] == a\[l\] && n - 1 < l && abit\(asg, n - 1\) \{\n            z \| \(1u16 << \(hb\(bs\[n - 1\]\) as u16\)\)' 'if a[n - 1] == a[l] && n - 1 > l && abit(asg, n - 1) {\n            z | (1u16 << (hb(bs[n - 1]) as u16))'
control "a greatest place of the leading bit without the room for the terms after l" kgauge.rs '11 - \(ccount\(samev\(a, a\[l\]\), r\) - ccount\(samev\(a, a\[l\]\), l\) - 1\)\n' '11 - (ccount(samev(a, a[l]), r) - ccount(samev(a, a[l]), l) - 1) - 1\n'
control "count that keeps the second factors whose leading bit is not allowed" kcount.rs 'let skip = gz && \(b == 0 \|\| \(allowed >> hb_exec\(b\)\) & 1 == 0\);' 'let skip = gz && (b == 0 || (allowed >> hb_exec(b)) & 1 == 1);'
control "the root theorem without the normal form" ksearch.rs 'if self\.opt\.gauge \{\n                let fr = \|t: int\| true;' 'if false {\n                let fr = |t: int| true;'
# --- the symmetry of the pairs and the root rule (ksym.rs, kroot.rs, ksearch.rs)
control "a table element that is not tested against its inverse" ksym.rs '        if comb12\(inv, img\[y\]\) != \(1u16 << \(y as u16\)\) \{\n            return false;\n        \}\n' ''
control "a target that is not compared with its image" ksym.rs '            if w != srow\[12 \* x \+ y2\] \{\n                return false;\n            \}\n' ''
control "a second factor marked as lowered when no element lowers it" ksym.rs '        if low \{\n            oidx\.push\(255\);\n        \} else \{' '        if !low {\n            oidx.push(255);\n        } else {'
control "a third factor kept when an element lowers it" ksym.rs '        let ghost m0 = m@;\n        if !low \{' '        let ghost m0 = m@;\n        if low {'
control "the symmetry for a term that shares its first factor" kroot.rs '            0 <= l < self\.r,\n            self\.lone\(l\),\n            self\.unmixed\(\),\n            self\.prem\(\),\n            self\.least\(l, b2, c2\),\n            sym_pair' '            0 <= l < self.r,\n            self.unmixed(),\n            self.prem(),\n            self.least(l, b2, c2),\n            sym_pair'
control "the symmetry with a group that is assigned in part" ksearch.rs 'if self\.opt\.psym && self\.gsz\[self\.grp\[l\] as usize\] == 1 && self\.unmixed_x\(\) \{' 'if self.opt.psym && self.gsz[self.grp[l] as usize] == 1 {'
control "the symmetry with elements that fix only the second factors of the assigned terms" ksearch.rs 'if comb12\(&sy\.gb\[g\], bt\) != bt \|\| comb12\(&sy\.gc\[g\], ct\) != ct \{' 'if comb12(&sy.gb[g], bt) != bt {'
control "children that keep the pairs that an element lowers and drop the others" ksearch.rs 'if b1 < b \|\| \(b1 == b && c1 < c\) \{\n                        keep = false;' 'if b1 > b || (b1 == b && c1 > c) {\n                        keep = false;'
control "the root rule for a term that shares its first factor" ksearch.rs '                if self\.gsz\[self\.grp\[l\] as usize\] == 1 \{\n                    proof \{\n                        self\.lemma_gsz_lone\(l as int\);\n                    \}\n                    ord\[n\] = l;' '                if true {\n                    proof {\n                        self.lemma_gsz_lone(l as int);\n                    }\n                    ord[n] = l;'
control "a root count that passes over a second factor of the list" kroot.rs 'tot == 0 ==> forall\|i2: int, c: u16\| 0 <= i2 < i ==> !#\[trigger\] self\.rules\(l as int, sy\.omin\[i2\], c\),\n            decreases no - i,\n        \{\n            let b = sy\.omin\[i\];\n            if bs\.holds0\(b\) \{' 'tot == 0 ==> forall|i2: int, c: u16| 0 <= i2 < i ==> !#[trigger] self.rules(l as int, sy.omin[i2], c),\n            decreases no - i,\n        {\n            let b = sy.omin[i];\n            if bs.holds0(b) && i != 3 {'
cat "$OUT"
