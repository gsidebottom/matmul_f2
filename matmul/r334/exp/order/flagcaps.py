# flagcaps.py IP ORDERFILE...: for an order, the caps of the subspaces spanned by its first 3, 7, 15, 31 labels (when they are subspaces)
import sys
ip = sys.argv[1]
L = open(ip).read().split('\n')
N = int(L[0].split()[3]); vecs = [int(x) for x in L[1].split()]
rows = {}
ub = [99] * N
for ln in L[2:]:
    p = ln.split()
    if not p or p[0] != 'C': continue
    k, cap, n = int(p[1]), int(p[2]), int(p[3]); ls = [int(x) for x in p[4:4 + n]]
    if n == 1: ub[ls[0]] = min(ub[ls[0]], cap)
    else: rows[frozenset(ls)] = cap
for f in sys.argv[2:]:
    o = [int(x) for x in open(f).read().split()]
    caps = []
    for n in (3, 7, 15, 31):
        s = frozenset(o[:n]); caps.append(str(rows.get(s, '-')))
    print('%-28s caps of the first 3, 7, 15, 31 labels: %s; label caps of the first 7: %s' % (f.split('/')[-1], ' '.join(caps), ' '.join(str(ub[l]) for l in o[:7])))
from collections import Counter
c = Counter((len(s), cap) for s, cap in rows.items())
print('rows by (labels, cap):', sorted(c.items()))
print('label caps:', sorted(Counter(ub).items()))
