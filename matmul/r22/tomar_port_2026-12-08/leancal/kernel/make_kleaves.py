#!/usr/bin/env python3
"""make_kleaves.py FIRST COUNT OUT.lean: kernel/K460.lean and a theorem that the kernel evaluates (decide +kernel):
the search of Leancal/KNat.lean on leaves FIRST .. FIRST+COUNT-1 of inputs/q460_20k.a, one killer table as in the
executable from leaf FIRST on, gives UNSAT with the node counts of ckern (runs/gate/class460_20k.ckern.nodes).
The killer table starts empty at leaf FIRST, so for FIRST > 0 the node counts are those of a run from FIRST."""
import os, sys
first, count, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
base = count < 0  # the data alone, for the time of its own type checking
count = max(count, 1) if base else count
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(here)
insts = open(os.path.join(root, 'inputs/q460_20k.a')).read().split('\n')
nodes = open(os.path.join(root, 'runs/gate/class460_20k.ckern.nodes')).read().split('\n')
if first != 0:
    sys.exit('node counts are those of a run from leaf 0: use FIRST = 0')
rows = []
for i in range(first, first + count):
    vals = [int(x) for x in insts[i].split(':')[-1].split()]
    fa = sum(v << (9 * l) for l, v in enumerate(vals))
    f = nodes[i].split()
    assert f[0] == 'UNSAT', nodes[i]
    rows.append(f'({len(vals)}, {fa}, {int(f[1])}, {"true" if "hp" in f[2:] else "false"})')
with open(out, 'w') as h:
    h.write(open(os.path.join(here, 'K460.lean')).read())
    h.write('\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option profiler true\n\n')
    h.write(f'/-- leaves {first} .. {first + count - 1} of inputs/q460_20k.a: terms, first factors (9 bits each), '
            f'nodes of ckern, hyperplane fail -/\n')
    h.write('def kleaves : List (Nat × Nat × Nat × Bool) := [\n  ' + ',\n  '.join(rows) + ']\n\n')
    if not base:
        h.write('theorem kleaves_unsat : checkSeq kt460 kleaves KILL0 = true := by decide +kernel\n\n')
        h.write('#print axioms kleaves_unsat\n')
print(f'{out}: {count} leaves, {sum(int(nodes[i].split()[1]) for i in range(first, first + count))} nodes')
