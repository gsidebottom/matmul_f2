#!/usr/bin/env python3
"""make_variants.py DEST: three copies of this leancal folder in DEST (dinfo, dpair, delim), each with KNat.lean
changed to do one part of the search twice.  The kernel then shows the cost of that part.  The second computation
starts from copies of the inputs (xor 0), so the kernel cannot take its result from its cache.
- dinfo: `refresh` computes the information lanes twice;
- dpair: every `pairSet` runs twice;
- delim: each child eliminates its columns twice.
Then, in each copy: lake build Leancal, and copy kernel/K460.lean and kernel/KPer_0_100.lean of this folder to it.
run.sh runs the kernel on KPer_0_100.lean in this folder and in the copies, in turn.
"""
import shutil
import sys
from pathlib import Path

src = Path(__file__).resolve().parents[3]
dest = Path(sys.argv[1]).resolve()
variants = {
    'dinfo': [("""  ⟨nd.res, nd.u, nd.rk, infoLanes t nd.ec nd.er m nd.info, nd.tight, nd.slack, nd.stale ^ₙ m, nd.ec, nd.er⟩""",
               """  let ec2 : EAll := ⟨nd.ec.aug ^ₙ 0, nd.ec.free ^ₙ 0, nd.ec.sels ^ₙ 0⟩
  let er2 : EAll := ⟨nd.er.aug ^ₙ 0, nd.er.free ^ₙ 0, nd.er.sels ^ₙ 0⟩
  ⟨nd.res, nd.u, nd.rk, infoLanes t ec2 er2 m (infoLanes t nd.ec nd.er m nd.info), nd.tight, nd.slack, nd.stale ^ₙ m,
    nd.ec, nd.er⟩""")],
    'dpair': [("""def pairSet (sd : Side) (v : Nat) : Nat :=""", """def pairSet1 (sd : Side) (v : Nat) : Nat :="""),
              ("""  foldLanes sd.nl p &ₙ sd.s0
""", """  foldLanes sd.nl p &ₙ sd.s0

def pairSet (sd : Side) (v : Nat) : Nat :=
  let sd2 : Side := ⟨sd.nl ^ₙ 0, sd.f18 ^ₙ 0, sd.c511 ^ₙ 0, sd.sels ^ₙ 0, sd.combs ^ₙ 0, sd.test ^ₙ 0, sd.restr ^ₙ 0,
    sd.pad ^ₙ 0, sd.s0 ^ₙ 0⟩
  pairSet1 sd v &ₙ pairSet1 sd2 v
""")],
    'delim': [("""  let ec := elimAll t (((res >>ₙ 162) &ₙ t.lm162) |ₙ t.lidaug)
  mkNode t res (nd.u -ₙ xs) (nd.rk ^ₙ ((nd.rk ^ₙ rank8 t ec.free) &ₙ (xs *ₙ 255))) nd.info (nd.stale |ₙ xs) ec""",
               """  let ec := elimAll t (((res >>ₙ 162) &ₙ t.lm162) |ₙ t.lidaug)
  let ec2 := elimAll t ((((res ^ₙ 0) >>ₙ 162) &ₙ t.lm162) |ₙ t.lidaug)
  mkNode t res (nd.u -ₙ xs) (nd.rk ^ₙ ((nd.rk ^ₙ rank8 t (ec.free |ₙ ec2.free)) &ₙ (xs *ₙ 255))) nd.info
    (nd.stale |ₙ xs) ec""")],
}
for v, pairs in variants.items():
    d = dest / v
    shutil.copytree(src, d, ignore=shutil.ignore_patterns('.lake', 'runs', 'K460.lean', 'KPer_*.lean',
                                                          'KLeaves_*.lean', 'Data460.lean', 'Leaf*.lean'))
    p = d / 'Leancal' / 'KNat.lean'
    s = p.read_text()
    for old, new in pairs:
        assert s.count(old) == 1, (v, old[:60])
        s = s.replace(old, new)
    p.write_text(s)
    print('wrote', d)
