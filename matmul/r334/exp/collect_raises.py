#!/usr/bin/env python3
"""collect_raises.py DIR SEEDED_TSV: the bounds that the raise steps of sub_raise.sh in DIR have proved: for each class the chain of
steps s<C>_L<b>/result.txt "RAISED to b+1" from the bound of Tomar's table (a step with a leaf over the time limit
counts when open_decided.txt in its folder starts with UNSAT).  Prints class=bound for the raised classes."""
import csv, os, re, sys
d = sys.argv[1]
seeded = {int(r['idx']): int(r['seeded']) for r in csv.DictReader(open(sys.argv[2]), delimiter='\t')}
step = {}
for name in os.listdir(d):
    m = re.fullmatch(r's(\d+)_L(\d+)', name)
    if not m: continue
    c, b = int(m.group(1)), int(m.group(2))
    try: res = open(os.path.join(d, name, 'result.txt')).readline()
    except OSError: continue
    ok = res.startswith('c%d L=%d RAISED to %d;' % (c, b, b + 1))
    if not ok and res.startswith('c%d L=%d OPEN' % (c, b)):
        try: ok = open(os.path.join(d, name, 'open_decided.txt')).readline().startswith('UNSAT')
        except OSError: ok = False
    if ok: step[(c, b)] = True
out = {}
for c in sorted({c for c, _ in step}):
    b = seeded[c]
    while step.get((c, b)): b += 1
    if b > seeded[c]: out[c] = b
print(','.join('%d=%d' % (c, b) for c, b in sorted(out.items())))
