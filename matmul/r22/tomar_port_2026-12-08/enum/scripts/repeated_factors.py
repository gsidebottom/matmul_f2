# repeated_factors.py: in the 17,376 known 23-term schemes for <3,3,3> over F2 (logic matmul/dbcache/all_schemes.txt,
# "name bits", 621 bits = 3 slots x 23 terms x 9 bits), count the factors that occur twice in one slot, by rank.
# A factor v that occurs twice in a slot of a 23-term scheme shows R(T mod span(v)) <= 21.
# Result on 2026-12-09: max multiplicity by rank {1: 2, 2: 1, 3: 2}; 15 slot instances with a repeated rank-3 factor
# (first: i122w213c23ci-000, slot 1, value 477); none with a repeated rank-2 factor; 3,609 of 52,128 slot instances
# hold a rank-3 factor; the fewest rank-one factors in a slot is 12.
import sys
from collections import Counter
def rank3(x):
    bas = []
    for i in range(3):
        r = (x >> (3 * i)) & 7
        for b in bas: r = min(r, r ^ b)
        if r: bas.append(r)
    return len(bas)
RK = [rank3(x) for x in range(512)]
path = sys.argv[1] if len(sys.argv) > 1 else '/Users/greg/projects/logic/matmul/dbcache/all_schemes.txt'
n = 0; rep = Counter(); has3 = 0; maxmult = {1: 0, 2: 0, 3: 0}; first = {}; minn1 = 99
for line in open(path):
    name, bits = line.split(); assert len(bits) == 621; n += 1
    for s in range(3):
        vals = [int(bits[s * 207 + m * 9:s * 207 + m * 9 + 9][::-1], 2) for m in range(23)]
        ranks = Counter(RK[v] for v in vals); minn1 = min(minn1, ranks[1]); has3 += ranks[3] > 0
        for v, k in Counter(vals).items():
            r = RK[v]; maxmult[r] = max(maxmult[r], k)
            if k > 1: rep[r] += 1; first.setdefault(r, (name, s, v, k))
print('schemes', n, 'max multiplicity by rank', maxmult)
print('slot instances with a repeated factor, by rank', dict(rep), 'first', first)
print('slot instances with a rank-3 factor', has3, 'of', 3 * n, '; fewest rank-one factors in a slot', minn1)
