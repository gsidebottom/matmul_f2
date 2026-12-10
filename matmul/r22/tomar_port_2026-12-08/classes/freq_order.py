#!/usr/bin/env python3
"""An order of the labels of an occupation IP from a sample of its solutions: the labels that occur least often first.
usage: freq_order.py IPFILE SOLUTIONS ORDER_OUT   (solutions: the vectors of the labels, comma-separated)"""
import sys
from collections import Counter

ip, sols, out = sys.argv[1], sys.argv[2], sys.argv[3]
f = open(ip)
h = f.readline().split()
R, N = int(h[1]), int(h[3])
vecs = [int(x) for x in f.readline().split()]
G = []
for line in f:
    if line[0] == 'G':
        for _ in range(int(line.split()[1])):
            G.append([int(x) for x in f.readline().split()])
        break
orbit = [-1] * N
norb = 0
for l in range(N):
    if orbit[l] < 0:
        for x in set(P[l] for P in G) | {l}:
            orbit[x] = norb
        norb += 1
lab = {v: i for i, v in enumerate(vecs)}
cnt = Counter()
n = 0
for line in open(sols):
    vs = [int(x) for x in line.replace(',', ' ').split()]
    if len(vs) != R:
        continue
    n += 1
    for v in set(vs):
        cnt[lab[v]] += 1
# the frequency of a label is that of its orbit (the sample holds one set per orbit of solutions)
osum = Counter()
osize = Counter()
for l in range(N):
    osum[orbit[l]] += cnt[l]
    osize[orbit[l]] += 1
freq = [osum[orbit[l]] / osize[orbit[l]] / max(n, 1) for l in range(N)]
order = sorted(range(N), key=lambda l: (freq[l], orbit[l], l))
open(out, 'w').write(' '.join(map(str, order)) + '\n')
print(f"{n} solutions, {norb} orbits; frequency of a label, smallest to largest:",
      ' '.join(f"{freq[l]:.2f}" for l in order[::max(1, N // 16)]))
