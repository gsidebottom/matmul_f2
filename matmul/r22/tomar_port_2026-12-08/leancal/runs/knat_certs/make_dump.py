#!/usr/bin/env python3
"""make_dump.py SRC DEST: copy the leancal folder SRC to DEST and add a trace of every node of the search by the
hints (the check run, not the improve run) to Leancal/KNat.lean: for a dead node (DEAD) its number, depth, hinted
term, symmetry and state; for an inner node (INNER) its number, depth, term, u, ranks, tight and slack sets and
residual.  Then: cd DEST && lake build leancal && .lake/build/bin/leancal --knat --improve --target inputs/q460.t
a100.a 2> TRACE (a100.a: the first 100 leaves of inputs/q460_20k.a), and gen_certs.py TRACE OUT.  SRC must hold
leancal as of commit 0956f9e, before the certificates (git archive 0956f9e): the patterns are of that version."""
import shutil, sys
from pathlib import Path
src = Path(sys.argv[1]).resolve(); dest = Path(sys.argv[2]).resolve()
shutil.copytree(src, dest, ignore=shutil.ignore_patterns('.lake', 'K460.lean', 'KPer_*.lean', 'KLeaves_*.lean',
                                                          'Data460.lean', 'Leaf*.lean', 'runs'))
p = dest / 'Leancal' / 'KNat.lean'
s = p.read_text()
def rep(old, new):
    global s
    assert s.count(old) == 1, old[:70]
    s = s.replace(old, new)
rep('''    ⟨nodes, bif (count t nd (faOf lf l) 0 symB).1 ==ₙ 0 then 0 else 4, out.killer, hints⟩''',
    '''    let hx (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
    let tr : Unit → KOut := fun _ => ⟨nodes, bif (count t nd (faOf lf l) 0 symB).1 ==ₙ 0 then 0 else 4, out.killer, hints⟩
    bif improve then tr () else
    dbgTrace s!"DEAD {nodes} {depth} {l} {symScan} {lf.r} {hx lf.fa} {hx assigned} {hx lf.single} {hx nd.u} {hx nd.rk} {hx nd.tight} {hx nd.slack} {hx nd.res}" tr''')
rep('''    let hints := bif improve then setHint out.hints out.nodes (2 *ₙ l) else out.hints
    branch t lf sub nd l symB assigned keys depth ⟨nodes, 0, out.killer, hints⟩''',
    '''    let hints := bif improve then setHint out.hints out.nodes (2 *ₙ l) else out.hints
    let hx (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
    let tr : Unit → KOut := fun _ => branch t lf sub nd l symB assigned keys depth ⟨nodes, 0, out.killer, hints⟩
    bif improve then tr () else
    dbgTrace s!"INNER {nodes} {depth} {l} {hx nd.u} {hx nd.rk} {hx nd.tight} {hx nd.slack} {hx nd.res}" tr''')
p.write_text(s)
m = dest / 'Main.lean'
s = m.read_text()
rep('''    IO.eprintln s!"knat: layout of the target {(t2 - t1) / 1000000} ms"''',
    '''    IO.eprintln s!"knat: layout of the target {(t2 - t1) / 1000000} ms"
    IO.eprintln s!"TARGET {kt.xl} {kt.k} {kt.sym} {String.ofList (Nat.toDigits 16 kt.orbitMin)}"''')
m.write_text(s)
