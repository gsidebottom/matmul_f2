#!/usr/bin/env python3
"""certs_negative.py KCERT CERTS OUT: theorems with wrong certificates, which the kernel must refuse.  KCERT: the
theorem file of GenKLeaves.lean with certificates (kernel/KCert_0_100.lean); CERTS: the certificate file of the same
leaves (leancal --knat --improve --certs --certs-out).  OUT: the head of KCERT, the theorem of leaf 2 unchanged (it
must pass), and four theorems with one wrong record each (kinds of ../../runs/knat_certs/cert_negative.py), then
#print axioms.  Run: kernel/watch.sh 8 300 lake env lean OUT."""
import re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'runs' / 'knat_certs'))
from cert_negative import parse, encode, kinds

src = open(sys.argv[1]).read()
head, rest = src.split('/-- leaf 0:', 1)
thms = {int(t.split(':')[0]): '/-- leaf ' + t for t in ('/-- leaf 0:' + rest).split('/-- leaf ')[1:]}
lines = open(sys.argv[2]).read().split('\n')
K = dict(kinds())

def bad_theorem(leaf, kind):
    n, h, c, nb = lines[leaf].split()
    recs = parse(int(c, 16), int(nb))
    for ri, rc in enumerate(recs):
        if rc is None: continue
        b = K[kind](rc)
        if b is None: continue
        recs[ri] = b
        cs, nbits = encode(recs)
        m = re.search(r'theorem kleaf_\d+ : checkCert kt460 (\d+) (\d+) (\d+) (\w+) (\d+) (\d+) = true', thms[leaf])
        assert m and int(m.group(6)) == int(c, 16)
        name = kind.replace('-', '_')
        return (f"/-- leaf {leaf} with a wrong certificate ({kind}, record {ri}): the kernel must refuse it -/\n"
                f"theorem kleaf_{leaf}_{name} : checkCert kt460 {m.group(1)} {m.group(2)} {m.group(3)} {m.group(4)} "
                f"{m.group(5)} {cs} = true := by decide +kernel\n\n")

out = [head, thms[2], bad_theorem(2, 'e-vector'), bad_theorem(2, 'drop-witness'), bad_theorem(4, 'group-order'),
       bad_theorem(2, 'func-beyond'),
       '#print axioms kleaf_2\n#print axioms Leancal.KNat.checkCert\n']
open(sys.argv[3], 'w').write(''.join(out))
