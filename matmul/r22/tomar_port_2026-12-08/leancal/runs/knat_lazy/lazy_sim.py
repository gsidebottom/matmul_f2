#!/usr/bin/env python3
"""lazy_sim.py TRACE: replay the search of commit 3b4c3c5 on its trace, and count the information lanes that it
computes (each child: its changed tight or slack functionals) and that a search computing only what the counts read
would compute.

The trace comes from a copy of the leancal folder at 3b4c3c5, compiled, with three dbgTrace lines in KNat.lean:
- solveOne, after `let lf := load t r fa`:  dbgTrace "R" fun _ =>
- nodeStep, for each child, in place of the call of sub on the child:
    let ch := child t nd a (key >>ₙ 9) (key &ₙ 511)
    let xs := xsOf t a
    dbgTrace s!"C {depth +ₙ 1} {xs} {xs &ₙ ch.tight} {xs &ₙ ch.slack}" fun _ =>
    next (i +ₙ 1) (sub ch assigned keys (depth +ₙ 1) out))
- gather, after `let xs := xsOf t a`:  dbgTrace s!"G {xs &ₙ nd.tight} {xs &ₙ nd.slack}" fun _ =>
Run: .lake/build/bin/leancal --knat --target inputs/q460.t a100.a 2> a100.trace (a100.a: the first 100 leaves of
inputs/q460_20k.a).  A set of functionals is a number with bit 8X for functional X.
"""
import sys


def lanes(m):
    out = set()
    x = 0
    while m:
        if m & 255:
            out.add(x)
        m >>= 8
        x += 1
    return out


eager = eager_t = eager_s = used = lazy = lazy_t = lazy_s = children = 0
stack = []  # one entry a depth: stale set of the lazy search, lanes computed by the eager search {X: [read]}


def close(n):
    global used
    used += sum(1 for v in n['eager'].values() if v[0])


for line in open(sys.argv[1]):
    p = line.split()
    if not p:
        continue
    if p[0] == 'R':
        while stack:
            close(stack.pop())
        stack.append({'stale': set(), 'eager': {}})
    elif p[0] == 'C':
        d = int(p[1])
        xs, nt, ns = lanes(int(p[2])), lanes(int(p[3])), lanes(int(p[4]))
        while len(stack) > d:
            close(stack.pop())
        children += 1
        eager += len(nt | ns)
        eager_t += len(nt)
        eager_s += len(ns)
        stack.append({'stale': stack[-1]['stale'] | xs, 'eager': {x: [False] for x in nt | ns}})
    elif p[0] == 'G':
        t, s = lanes(int(p[1])), lanes(int(p[2]))
        r = t | s
        for x in r:  # the eager search: the lane comes from the nearest node that computed it
            for m in reversed(stack):
                if x in m['eager']:
                    m['eager'][x][0] = True
                    break
        n = stack[-1]
        c = r & n['stale']
        lazy += len(c)
        lazy_t += len(c & t)
        lazy_s += len(c & s)
        n['stale'] = n['stale'] - r
while stack:
    close(stack.pop())
print(f"children {children}")
print(f"each child computes its changed tight or slack functionals: {eager} lanes (tight {eager_t}, slack {eager_s}); "
      f"{used} of them read later ({100.0 * used / eager:.1f}%)")
print(f"computed only when a count reads them, once a node and passed down: {lazy} lanes (tight {lazy_t}, "
      f"slack {lazy_s})")
