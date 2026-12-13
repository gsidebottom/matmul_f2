#!/usr/bin/env python3
"""pairset_check.py DEST: copy this leancal folder to DEST and add a check to DEST/Leancal/KNat.lean.

The check compares `pairSet` (all functionals of a term in one number) with a loop over the functionals, one at a
time, with `applyMap` and `oddSet`.  It runs at every count and at every list of candidate pairs, for every value of
the side that the search goes through.  It prints one line a count (CHK nt ns side values mismatches) and one line a
list (LCHK nt ns values mismatches) to stderr.  The check is compiled code only; the kernel files do not use it.

Then:
  cd DEST && lake build leancal
  head -300 inputs/q460_20k.a > a300.a && head -30 inputs/ts3k.txt > b30.txt
  .lake/build/bin/leancal --knat --target inputs/q460.t a300.a 2> a300.trace
  .lake/build/bin/leancal --knat b30.txt 2> b30.trace
  awk '$1=="CHK"{n++; v+=$5; bad+=$6} $1=="LCHK"{l++; lbad+=$5} END {print n, v, bad, l, lbad}' a300.trace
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


check = '''
/-- the check (compiled only): the pair set by a loop over the functionals, one at a time, from the same Gath -/
def setScalar (t : KTarget) (g : Gath) (fromB : Bool) (v s0 : Nat) : Nat := Id.run do
  let maps := if fromB then g.tb else g.tc
  let mut s := s0
  for i in [0:g.nt] do
    s := s &&& oddSet t (applyMap ((maps >>> (512 * i)) &&& M324) v)
  for i in [0:g.ns] do
    let col := (g.sc >>> (512 * (g.nt + i))) &&& ALL
    let row := (g.sr >>> (512 * (g.nt + i))) &&& ALL
    if fromB then
      if (col >>> v) &&& 1 == 0 then s := s &&& row
    else
      if (row >>> v) &&& 1 == 0 then s := s &&& col
  return s

/-- the number of values of the set `bits` whose pair set differs from that of the loop -/
def checkSide (t : KTarget) (g : Gath) (fromB : Bool) (sd : Side) (bits : Nat) : Nat := Id.run do
  let mut bad := 0
  for v in [0:512] do
    if (bits >>> v) &&& 1 == 1 then
      if pairSet sd v != setScalar t g fromB v sd.s0 then bad := bad + 1
  return bad

'''
rep('/-- the count from one side: for every value of the set `bits`',
    check + '/-- the count from one side: for every value of the set `bits`')
rep('''  bif cap ==ₙ 0 then anyV t sd bits else cntV t sd cap bits 0
''', '''  let r := bif cap ==ₙ 0 then anyV t sd bits else cntV t sd cap bits 0
  let bad := checkSide t g fromB sd bits
  dbgTrace s!"CHK {g.nt} {g.ns} {if fromB then 1 else 0} {pop512 bits} {bad}" fun _ => r
''')
rep('''  listV t (mkSide g g.tb g.sc g.sr (g.c0 ^ₙ (g.c0 &ₙ 1))) bl 0 0
''', '''  let sd := mkSide g g.tb g.sc g.sr (g.c0 ^ₙ (g.c0 &ₙ 1))
  let bad := checkSide t g true sd bl
  dbgTrace s!"LCHK {g.nt} {g.ns} {pop512 bl} {bad}" fun _ => listV t sd bl 0 0
''')
p.write_text(s)
print(f"wrote {dest}; now: cd {dest} && lake build leancal (see the comment at the top of this script)")
