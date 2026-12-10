#!/usr/bin/env python3
"""Composition of solutions of an occupation IP by orbit of the labels.
usage: composition.py IPFILE SOLUTIONS   (solutions: one per line, the vectors of its labels, comma-separated)"""
import sys
from collections import Counter

ip, sols = sys.argv[1], sys.argv[2]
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
comp = Counter()
doubles = Counter()
n = 0
per_orbit = [Counter() for _ in range(norb)]
for line in open(sols):
    vs = [int(x) for x in line.replace(',', ' ').split()]
    if len(vs) != R:
        continue
    n += 1
    c = [0] * norb
    for v in vs:
        c[orbit[lab[v]]] += 1
    comp[tuple(c)] += 1
    doubles[sum(1 for v, k in Counter(vs).items() if k >= 2)] += 1
    for o in range(norb):
        per_orbit[o][c[o]] += 1
print(f"{n} solutions; orbits {norb}; composition (elements per orbit 0..{norb-1}) -> count, most common first:")
for c, k in comp.most_common(25):
    print("  ", c, k)
print("labels taken twice per solution:", dict(sorted(doubles.items())))
for o in range(norb):
    print(f"orbit {o}: elements per solution -> solutions:", dict(sorted(per_orbit[o].items())))
