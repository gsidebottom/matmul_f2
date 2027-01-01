#!/usr/bin/env python3
"""summary.py FILES: the records of certificate files ("NODES HINTS CERTS BITS" a line, hexadecimal; see certCheck in
Leancal/KNat.lean): dead nodes with a certificate or with the count, lanes, functionals, groups, linear ones, bits."""
import sys, collections
st = collections.Counter()
for path in sys.argv[1:]:
    for line in open(path):
        n, h, c, nb = line.split(); cs = int(c, 16); nb = int(nb); pos = 0
        st['instances'] += 1; st['nodes'] += int(n)
        while pos < nb:
            if not (cs >> pos) & 1: st['counts'] += 1; pos += 1; continue
            r = cs >> pos
            nf = (r >> 2) & 63; m = (r >> 8) & 63; g = (r >> 14) & 15
            st['certificates'] += 1; st['lanes'] += m; st['functionals'] += nf; st['groups'] += g
            st['linear'] += (r >> 18) & 1
            pos += 19 + 9 * g + 14 * m + nf * (9 + m)
        st['bits'] += nb
print(' '.join(sys.argv[1:2]).split('/')[-1][:1], dict(st))
