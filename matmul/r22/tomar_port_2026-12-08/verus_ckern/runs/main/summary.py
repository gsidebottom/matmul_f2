#!/usr/bin/env python3
"""The records of the boxes of stage R5 (box_*.log of run.sh), as a table, with the sums and the gates against
admis, the route's program (../../../admis/README.md): 20,880 sets in case I, 939,185 in case I', and
2,896,155,411 in case II with the type condition.  For the type (18, 0, 4), the one open type with 18 matrices of
rank one, a run of admis on 2026-12-16 (--kmin 18 --kmax 18, the route's other options) lists 27,879,311 sets.
usage: python3 summary.py [DIR]      (DIR holds the box_*.log files; default: the folder of this script)"""
import glob
import os
import re
import sys

d = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
rows = []
for f in sorted(glob.glob(os.path.join(d, 'box_*.log'))):
    txt = open(f).read()
    m = re.search(r'box \((\d+), (\d+), (\d+)\): (PROVED|NOT proved)', txt)
    # a box that started again from its checkpoint (box_*.ck): some of its jobs rest on the record of earlier processes
    ck = re.search(r'PROVED WITH A CHECKPOINT: (\d+) of (\d+) jobs rest on the record of (\d+) earlier processes', txt)
    s = re.search(r'verified search on (\d+) threads.*?\(split (\d+), (\d+) jobs\): nodes (\d+) leaves (\d+) check value ([0-9a-f]+); (\d+) refuted, (\d+) SATISFIABLE, (\d+) over the node limit; (\d+) kernel nodes; hard lists of (\d+) refuted', txt)
    g = re.search(r'group of the model: (\d+) elements, (\d+) passed', txt)
    if not (m and s and g):
        print('%s: no result' % os.path.basename(f))
        continue
    rows.append(dict(box=tuple(int(m.group(i)) for i in (1, 2, 3)), proved=m.group(4) == 'PROVED', jobs=int(s.group(3)),
                     nodes=int(s.group(4)), leaves=int(s.group(5)), check=s.group(6), refuted=int(s.group(7)),
                     sat=int(s.group(8)), over=int(s.group(9)), kn=int(s.group(10)), hard=int(s.group(11)),
                     ng=int(g.group(1)), gok=int(g.group(2)),
                     ck=(int(ck.group(1)), int(ck.group(2)), int(ck.group(3))) if ck else None))
print('box | group elements passed | jobs | nodes | leaves | check value | refuted | with a scheme | over the first limit | kernel nodes | result')
for r in rows:
    res = 'NOT proved'
    if r['proved']:
        res = 'PROVED' if not r['ck'] else 'PROVED WITH A CHECKPOINT (%d of %d jobs from the record of %d earlier processes)' % r['ck']
    print('%d,%d,%d | %d of %d | %d | %d | %d | %s | %d | %d | %d | %d | %s' % (r['box'] + (r['gok'], r['ng'], r['jobs'], r['nodes'], r['leaves'], r['check'], r['refuted'], r['sat'], r['over'], r['kn'], res)))
by = {r['box']: r for r in rows}
def gate(name, got, want):
    print('%s: %s (%d here, %d in admis)' % (name, 'EQUAL' if got == want else 'DIFFERENT', got, want))
if (12, 22, 22) in by:
    gate('case I, leaves of the box 12,22,22', by[(12, 22, 22)]['leaves'], 20880)
if (13, 22, 22) in by:
    gate("cases I and I', leaves of the box 13,22,22", by[(13, 22, 22)]['leaves'], 20880 + 939185)
if (18, 0, 4) in by:
    gate('the type 18,0,4, leaves of its box', by[(18, 0, 4)]['leaves'], 27879311)
exact = [r for r in rows if sum(r['box']) == 22 and r['box'][0] >= 14]
if exact:
    print('case II: %d of 28 exact types; %d PROVED, %d of them with a checkpoint; leaves %d, refuted %d, kernel nodes %d' % (len(exact), sum(r['proved'] for r in exact), sum(1 for r in exact if r['proved'] and r['ck']), sum(r['leaves'] for r in exact), sum(r['refuted'] for r in exact), sum(r['kn'] for r in exact)))
    if len(exact) == 28:
        gate('case II, leaves of the 28 types', sum(r['leaves'] for r in exact), 2896155411)
