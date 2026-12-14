#!/usr/bin/env python3
"""lazy_check.py DEST: copy this leancal folder to DEST and add a check to DEST/Leancal/KNat.lean.

The check runs at every count and at every list of candidate pairs (in `gather`).  For each tight or slack functional
of the term, it compares the information in the node with the information computed again from the residual of the
node: one elimination of the functional (`elim`) and `kmask`, as in the set-up of the target.  It so checks the
information that `refresh` computes when a count needs it (`spaces`, the eliminations of all lanes) and the stale set
(no count reads information that is not current).  It prints one line a gather (ICHK functionals mismatches) to
stderr.  The check is compiled code only; the kernel files do not use it.

Then:
  cd DEST && lake build leancal
  head -300 inputs/q460_20k.a > a300.a && head -30 inputs/ts3k.txt > b30.txt
  .lake/build/bin/leancal --knat --target inputs/q460.t a300.a 2> a300.trace
  .lake/build/bin/leancal --knat b30.txt 2> b30.trace
  awk '$1=="ICHK"{n++; f+=$2; bad+=$3} END {print n, f, bad}' a300.trace
"""
import shutil
import sys
from pathlib import Path

src = Path(__file__).resolve().parents[2]
dest = Path(sys.argv[1]).resolve()
shutil.copytree(src, dest, ignore=shutil.ignore_patterns('.lake', 'K460.lean', 'KPer_*.lean', 'KLeaves_*.lean',
                                                          'Data460.lean', 'Leaf*.lean'))
p = dest / 'Leancal' / 'KNat.lean'
s = p.read_text()


def rep(old, new):
    global s
    assert s.count(old) == 1, old[:70]
    s = s.replace(old, new)


check = '''/-- the check (compiled only): for the functionals of the mask (bit 8X), how many there are, and how many have
information in the node that differs from the information computed from the residual of the node, one elimination and
one `kmask` at a time -/
def checkInfo (t : KTarget) (nd : KNode) (m : Nat) : Nat × Nat := Id.run do
  let mut n := 0
  let mut bad := 0
  for x in [0:t.xl] do
    if (m >>> (8 * x)) &&& 1 == 1 then
      n := n + 1
      let ec := elim (colsOf nd.res x ||| IDAUG)
      let er := elim (rowsOf nd.res x ||| IDAUG)
      if (nd.info >>> (2048 * x)) &&& M2048 != infoOfK t ec.toLane er.toLane then bad := bad + 1
  return (n, bad)

'''
rep('/-- the term with first factor a: its tight functionals, then its slack ones, in increasing order -/',
    check + '/-- the term with first factor a: its tight functionals, then its slack ones, in increasing order -/')
rep('''def gather (t : KTarget) (nd : KNode) (a : Nat) : Gath :=
  let xs := xsOf t a
''', '''def gather (t : KTarget) (nd : KNode) (a : Nat) : Gath :=
  let xs := xsOf t a
  let ck := checkInfo t nd (xs &ₙ (nd.tight |ₙ nd.slack))
  dbgTrace s!"ICHK {ck.1} {ck.2}" fun _ =>
''')
p.write_text(s)
print(f"wrote {dest}; now: cd {dest} && lake build leancal (see the comment at the top of this script)")
