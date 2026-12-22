# mkorders.py IP OUTDIR: label orders for lineenum9vrf --order (a file of N label indices: position -> label)
import sys, random
ip, out = sys.argv[1], sys.argv[2]
L = open(ip).read().split('\n')
R, N = int(L[0].split()[1]), int(L[0].split()[3])
vecs = [int(x) for x in L[1].split()]
rows = []
for ln in L[2:]:
    p = ln.split()
    if not p or p[0] != 'C': continue
    k, cap, n = int(p[1]), int(p[2]), int(p[3]); ls = [int(x) for x in p[4:4 + n]]
    if n > 1: rows.append((k, cap, ls))
bits = sorted({b for v in vecs for b in range(9) if (v >> b) & 1})
assert len(bits) == 6 and len(vecs) == 63
def coord(v): return sum(((v >> b) & 1) << i for i, b in enumerate(bits))
co = [coord(v) for v in vecs]
assert sorted(co) == list(range(1, 64))
def write(name, order):
    assert sorted(order) == list(range(N))
    open('%s/%s.txt' % (out, name), 'w').write(' '.join(map(str, order)) + '\n')
write('default', list(range(N)))
write('reverse', list(range(N - 1, -1, -1)))
cnt = [0] * N; tight = [0.0] * N; mincap = [99] * N
for k, cap, ls in rows:
    for l in ls:
        cnt[l] += 1; tight[l] += 1.0 / (1 + cap); mincap[l] = min(mincap[l], cap)
write('rows_desc', sorted(range(N), key=lambda l: (-cnt[l], l)))
write('rows_asc', sorted(range(N), key=lambda l: (cnt[l], l)))
write('tight_desc', sorted(range(N), key=lambda l: (-tight[l], l)))
write('tight_asc', sorted(range(N), key=lambda l: (tight[l], l)))
def rank6(m):
    m = list(m); r = 0
    for c in range(6):
        p = next((i for i in range(r, len(m)) if (m[i] >> c) & 1), None)
        if p is None: continue
        m[r], m[p] = m[p], m[r]
        for i in range(len(m)):
            if i != r and (m[i] >> c) & 1: m[i] ^= m[r]
        r += 1
    return r
def flag_order(M):   # rows of M: 6 functionals; new coordinate i of v = parity(M[i] & v); order by the new value
    key = lambda l: sum((bin(M[i] & co[l]).count('1') & 1) << i for i in range(6))
    return sorted(range(N), key=lambda l: (key(l), l))
rng = random.Random(1)
for s in range(8):
    while True:
        M = [rng.randrange(1, 64) for _ in range(6)]
        if rank6(M) == 6: break
    write('flag%d' % s, flag_order(M))
for s in range(2):
    o = list(range(N)); rng.shuffle(o); write('rand%d' % s, o)
print('labels', N, 'rows', len(rows), 'coordinates bits', bits, '; rows per label min %d max %d' % (min(cnt), max(cnt)))
print('caps by k:', sorted({(k, cap) for k, cap, ls in rows}))
