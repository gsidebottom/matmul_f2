# An upper bound for every class of Tomar's <3,3,4> table: T mod U is four copies of the tensor of the space U^perp of
# 3x3 matrices, so rank(T mod U) <= 4 m, where m is the least dimension of a space of 3x3 matrices that contains
# U^perp and is spanned by rank-one matrices.
import csv, sys
from collections import defaultdict
seeded = sys.argv[1]
def rank3(x):
    rows = [(x >> (3 * i)) & 7 for i in range(3)]
    r = 0
    for b in (4, 2, 1):
        p = next((k for k in range(r, 3) if rows[k] & b), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for k in range(3):
            if k != r and rows[k] & b: rows[k] ^= rows[r]
        r += 1
    return r
R1 = [x for x in range(1, 512) if rank3(x) == 1]
assert len(R1) == 49
def par(x): return bin(x).count('1') & 1
def span_dim(vs):
    bas = []
    for v in vs:
        for b in bas: v = min(v, v ^ b)
        if v: bas.append(v)
    return len(bas)
def reduce_basis(vs):
    bas = []
    for v in vs:
        for b in bas: v = min(v, v ^ b)
        if v: bas.append(v); bas.sort(reverse=True)
    return bas
def m_of(basisU):
    d = span_dim(basisU)
    perp = [x for x in range(512) if all(par(x & s) == 0 for s in basisU)]     # U^perp, 2^(9-d) elements
    assert len(perp) == 1 << (9 - d)
    # quotient A / U^perp: the image of x is the vector of its products with a basis of U
    bU = reduce_basis(basisU)
    def img(x): return sum(par(x & s) << i for i, s in enumerate(bU))
    by_img = defaultdict(list)
    for r in R1: by_img[img(r)].append(r)
    # subspaces of F2^d as bit masks over its 2^d elements, by dimension
    level = {1}                      # {0}
    for k in range(0, d + 1):
        for W in level:
            rs = [r for v in range(1 << d) if (W >> v) & 1 for r in by_img.get(v, [])]
            if span_dim(rs) == (9 - d) + k: return (9 - d) + k
        nxt = set()
        for W in level:
            for v in range(1, 1 << d):
                if (W >> v) & 1: continue
                W2 = W
                for w in range(1 << d):
                    if (W >> w) & 1: W2 |= 1 << (w ^ v)
                nxt.add(W2)
        level = nxt
    return 9
rows = list(csv.DictReader(open(seeded), delimiter='\t'))
RL = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690]
PL = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671,
      672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
out = []
for r in rows:
    c = int(r['idx']); d = int(r['dim']); bas = [int(x) for x in r['basis'].split(',') if x]
    lb = int(r['seeded']) + (1 if c in RL or c in PL else 0)
    if d == 9: m = 0
    elif d == 0: m = 9
    elif d == 8:
        perp = [x for x in range(1, 512) if all(par(x & s) == 0 for s in bas)]; assert len(perp) == 1; m = rank3(perp[0])
    else: m = m_of(bas)
    out.append((c, d, lb, 4 * m))
    print('%d\t%d\t%d\t%d' % (c, d, lb, 4 * m), flush=True)
