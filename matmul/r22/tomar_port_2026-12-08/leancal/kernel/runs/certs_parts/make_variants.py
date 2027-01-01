#!/usr/bin/env python3
"""make_variants.py DEST: copies of this leancal folder in DEST/lc_V for the variants V that price the parts of the
certificate check in the kernel (see the section "Certificates of emptiness" of README.md):
- skip: a dead node with a certificate reads its record but does not check it (unsound: for timing only);
- nocount: a dead node without a certificate does not count (unsound: for timing only);
- funcs2, excl2, groups2, tests2: certCheck computes one part twice, the second time from x ^ 0 copies of its
  inputs, so the kernel cannot take the result from its cache: the functionals (certFuncs), the exclusion by the
  lanes E (oddAll and unionLanes), the groups (certGroups), and the last tests (certTests).
Then build each copy (lake build Leancal) and run run.sh."""
import shutil, sys
from pathlib import Path

src = Path(__file__).resolve().parents[3]
dest = Path(sys.argv[1]).resolve()

old_cert = '''      ⟨nodes, bif !symB && certCheck t nd (faOf lf l) (cs &ₙ (Nat.pow 2 n -ₙ 1)) then 0 else 4, out.killer,
        out.hints, cs >>ₙ n, out.cpos⟩'''
old_count = '''    else ⟨nodes, bif (count t nd (faOf lf l) 0 symB).1 ==ₙ 0 then 0 else 4, out.killer, out.hints, cs >>ₙ 1,
      out.cpos⟩'''
old_f = '''  let f := certFuncs nd ((nd.u +ₙ xp) -ₙ nd.prk) xp w (Nat.pow 2 w -ₙ 1) wb1 wc1 wb0 wc0 nf (rec >>ₙ (oM +ₙ 5 *ₙ m))
    ⟨0, 0, 0, 0, 0⟩'''
old_bs = '''  let bs := (ALL ^ₙ 1) ^ₙ ((ALL ^ₙ 1) &ₙ unionLanes (oddAll (v &ₙ (spread1 el *ₙ 511))))'''
old_s = '''  let s := certGroups rec bs (spread1 pm) lin g ⟨0, 0, 0, 0⟩'''
old_or = '''  (f.err |ₙ s.err |ₙ (1 -ₙ nf)'''
old_end = '''    certTests nd f s v bs rowsM ((spread1 mm *ₙ M162) ^ₙ rowsM) (spread1 gr) wbs (spread1 (wc1 |ₙ wc0))
      (spread1 (wb1 |ₙ wc1)) (bif lin ==ₙ 1 then Nat.pow 2 g -ₙ 1 else g) lin g) ==ₙ 0'''

variants = {
    'skip': [(old_cert, '''      ⟨nodes, bif !symB && ((cs &ₙ (Nat.pow 2 n -ₙ 1)) &ₙ 1 ==ₙ 1) then 0 else 4, out.killer,
        out.hints, cs >>ₙ n, out.cpos⟩''')],
    'nocount': [(old_count, '''    else ⟨nodes, 0, out.killer, out.hints, cs >>ₙ 1, out.cpos⟩''')],
    'funcs2': [(old_f, old_f + '''
  let f2 := certFuncs nd ((nd.u +ₙ (xp ^ₙ 0)) -ₙ nd.prk) (xp ^ₙ 0) w (Nat.pow 2 w -ₙ 1) wb1 wc1 wb0 wc0 nf
    ((rec ^ₙ 0) >>ₙ (oM +ₙ 5 *ₙ m)) ⟨0, 0, 0, 0, 0⟩'''),
               (old_or, '''  ((f.err ^ₙ f2.err) |ₙ (f.rr ^ₙ f2.rr) |ₙ (f.cnt ^ₙ f2.cnt) |ₙ (f.orr ^ₙ f2.orr) |ₙ (f.used ^ₙ f2.used) |ₙ
    f.err |ₙ s.err |ₙ (1 -ₙ nf)''')],
    'excl2': [(old_bs, old_bs + '''
  let bs2 := (ALL ^ₙ 1) ^ₙ ((ALL ^ₙ 1) &ₙ unionLanes (oddAll ((v ^ₙ 0) &ₙ (spread1 el *ₙ 511))))'''),
              (old_or, '''  ((bs ^ₙ bs2) |ₙ f.err |ₙ s.err |ₙ (1 -ₙ nf)''')],
    'groups2': [(old_s, old_s + '''
  let s2 := certGroups (rec ^ₙ 0) bs (spread1 pm) lin g ⟨0, 0, 0, 0⟩'''),
                (old_or, '''  ((s.err ^ₙ s2.err) |ₙ (s.exp ^ₙ s2.exp) |ₙ (s.vals ^ₙ s2.vals) |ₙ f.err |ₙ s.err |ₙ (1 -ₙ nf)''')],
    'tests2': [(old_end, '''    certTests nd f s v bs rowsM ((spread1 mm *ₙ M162) ^ₙ rowsM) (spread1 gr) wbs (spread1 (wc1 |ₙ wc0))
      (spread1 (wb1 |ₙ wc1)) (bif lin ==ₙ 1 then Nat.pow 2 g -ₙ 1 else g) lin g |ₙ
    (certTests nd f s v bs rowsM ((spread1 mm *ₙ M162) ^ₙ rowsM) (spread1 gr) wbs (spread1 (wc1 |ₙ wc0))
      (spread1 (wb1 |ₙ wc1)) (bif lin ==ₙ 1 then Nat.pow 2 g -ₙ 1 else g) lin g ^ₙ
     certTests nd f s (v ^ₙ 0) (bs ^ₙ 0) (rowsM ^ₙ 0) ((spread1 mm *ₙ M162) ^ₙ rowsM) (spread1 gr) wbs
      (spread1 (wc1 |ₙ wc0)) (spread1 (wb1 |ₙ wc1)) (bif lin ==ₙ 1 then Nat.pow 2 g -ₙ 1 else g) lin g)) ==ₙ 0''')],
}
for v, reps in variants.items():
    d = dest / f'lc_{v}'
    shutil.copytree(src, d, ignore=shutil.ignore_patterns('.lake', 'runs', 'KPer_*.lean', 'KLeaves_*.lean',
                                                           'KCert_*.lean', 'Data460.lean', 'Leaf*.lean'))
    p = d / 'Leancal' / 'KNat.lean'
    s = p.read_text()
    for old, new in reps:
        assert s.count(old) == 1, (v, old[:60])
        s = s.replace(old, new)
    p.write_text(s)
    print('made', d)
