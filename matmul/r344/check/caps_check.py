#!/usr/bin/env python3
"""caps_check.py : an independent recomputation of "the caps of the class table exclude level L of class C"
(a check of S27 of ../ANALYSIS.md, written on 2027-01-01 by the session that prepares the paper on <3,3,4>; it
shares no code with the scripts of the folder above).

  python3 -E caps_check.py TOMAR_INPUTS ROUTE_TXT CLASS LEVEL VARIANT [--set C=V,..] [--sat M,..] [--all] [--dump FILE]

A 3x3 matrix over F2 is an integer below 512, entry (i, j) = bit 3 i + j (Tomar's tables).
The bounds: cert_lb of table_v2.tsv (the premise of the verified run), then the steps of the route file of the
verified run (raise C .._L<l>.txt gives l + 1; tr A B gives class A the bound of class B), then 28 for class 709.
VARIANT  v23: 690 as in the premise (23), 689 = 23 (transpose of 690), 706 = 24 (28 - 4)
         v22: 689 = 690 = 22 (Wu and Peng's reading), 706 = 24
         tomar: no route step (Tomar's table alone: cert_lb, 689 = 690 = 22, 706 = 24 as seeded)
Classes without a value get 0 (then the cap is the level itself, so such a class never excludes anything).
--set    bounds that replace those of the variant, for example 412=22
--sat    for each M: "at least M labels meet the caps" as a formula of my own (the caps as clauses, the count by
         Sinz's sequential counter), solved by CaDiCaL; a proof of UNSAT is checked by drat-trim
--all    use every subspace above E of dimension dim E + 1 .. dim E + 3 (not only those that allowed labels span)
It needs numpy and scipy (so -E and not -I), and for --sat the programs cadical and drat-trim.
"""
import csv
import re
import sys
import time
from itertools import combinations
from pathlib import Path

import numpy as np

t0 = time.time()
inputs, route = Path(sys.argv[1]), Path(sys.argv[2])
CL, LEVEL, VARIANT = int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
ALL = '--all' in sys.argv
DUMP = sys.argv[sys.argv.index('--dump') + 1] if '--dump' in sys.argv else None


def rank3(x):
    rows = [(x >> (3 * i)) & 7 for i in range(3)]
    r = 0
    for bit in (4, 2, 1):
        piv = next((k for k in range(r, 3) if rows[k] & bit), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for k in range(3):
            if k != r and rows[k] & bit:
                rows[k] ^= rows[r]
        r += 1
    return r


RANK = [rank3(x) for x in range(512)]


def span(basis):
    out = [0]
    for b in basis:
        assert b not in out, 'dependent basis'
        out = out + [b ^ x for x in out]
    return out


def dim_of(vectors):
    have = {0}
    d = 0
    for v in vectors:
        if v not in have:
            have |= {v ^ x for x in have}
            d += 1
    return d


def hist(elements):
    h = [0, 0, 0, 0]
    for x in elements:
        h[RANK[x]] += 1
    return tuple(h)


# ---- the group G0: x -> P x Q^T, P and Q invertible 3x3 -------------------------------------------------------
def gl3():
    out = []
    for cols in __import__('itertools').product(range(1, 8), repeat=3):
        if dim_of(cols) == 3:
            out.append(cols)            # cols[i] = the image of e_i, as a 3-bit column (bit r = entry r)
    return out


G3 = gl3()
assert len(G3) == 168
units = np.zeros((168 * 168, 9), dtype=np.uint16)
g = 0
for P in G3:
    for Q in G3:
        for i in range(3):
            for j in range(3):
                # P e_i (Q e_j)^T : entry (r, s) = P[i] bit r * Q[j] bit s
                m = 0
                for r in range(3):
                    if P[i] >> r & 1:
                        m |= Q[j] << (3 * r)
                units[g, 3 * i + j] = m
        g += 1
IMG = np.zeros((168 * 168, 512), dtype=np.uint16)
for x in range(1, 512):
    low = x & -x
    IMG[:, x] = IMG[:, x ^ low] ^ units[:, low.bit_length() - 1]
# gate of the action: it keeps ranks
for x in (1, 10, 84, 273, 7, 146):
    assert all(RANK[int(v)] == RANK[x] for v in IMG[::97, x])

# ---- the tables ------------------------------------------------------------------------------------------------
def read_tsv(path):
    with open(path, newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


seeded = read_tsv(inputs / 'seeded334.tsv')
table = read_tsv(inputs / 'table_v2.tsv')
assert len(seeded) == len(table) == 710
BASIS, MEMBER, KEY = [], [], {}
for i, s in enumerate(seeded):
    assert int(s['idx']) == i == int(table[i]['c'])
    basis = [int(b) for b in s['basis'].split(',') if b]
    w = span(basis)
    BASIS.append(basis)
    mem = np.zeros(512, dtype=bool)
    mem[w] = True
    MEMBER.append(mem)
    KEY.setdefault((len(basis), hist(w)), []).append(i)


def num(t):
    return int(t) if t.strip().isdigit() else None


cert = [num(t['cert_lb']) for t in table]
lbused = [num(t['lb_used']) for t in table]
missing = [i for i in range(710) if cert[i] is None]
lb = [c if c is not None else 0 for c in cert]
raised = {}
if VARIANT != 'tomar':
    for line in route.read_text().splitlines():
        f = line.split()
        if not f or f[0].startswith('#'):
            continue
        if f[0] == 'raise':
            level = int(re.search(r'_L(\d+)\.txt$', f[2]).group(1))
            c = int(f[1])
            assert lb[c] <= level + 1, (c, lb[c], level)
            raised[c] = level + 1
            lb[c] = level + 1
        elif f[0] == 'tr':
            a, b = int(f[1]), int(f[2])
            raised[a] = lb[b]
            lb[a] = max(lb[a], lb[b])
    lb[709] = 28
    lb[706] = max(lb[706], 24)            # rank(T) <= rank(T mod E11) + 4
else:
    lb[709] = 27
    lb[706] = 24                          # the seeded value of Tomar's table (final333 + gain), as Wu and Peng read it
if VARIANT == 'v23':
    assert lb[690] == 23
    lb[689] = 23
else:
    lb[689] = lb[690] = 22
if '--set' in sys.argv:
    for item in sys.argv[sys.argv.index('--set') + 1].split(','):
        c_, v_ = item.split('=')
        lb[int(c_)] = int(v_)
        print('   --set: class %s has the bound %s' % (c_, v_))
print('bounds: cert_lb missing for the classes %s; route steps that set a bound: %d; variant %s'
      % (missing, len(raised), VARIANT))
print('   lb of 706, 707, 708, 709, 689, 690, 594, 602:', [lb[c] for c in (706, 707, 708, 709, 689, 690, 594, 602)])

CACHE = {}


def class_of(basis):
    """The class of the subspace with this basis: the one class whose representative some group element reaches.
    Asserts that exactly one class of the candidates (same dimension and rank counts) matches."""
    w = tuple(sorted(span(basis)))
    if w in CACHE:
        return CACHE[w]
    if not basis:
        return 709
    cands = KEY[(len(basis), hist(w))]
    imgs = [IMG[:, b] for b in basis]
    found = []
    for c in cands:
        ok = MEMBER[c][imgs[0]]
        for im in imgs[1:]:
            ok = ok & MEMBER[c][im]
        if ok.any():
            found.append(c)
    assert len(found) == 1, (basis, found)
    CACHE[w] = found[0]
    return found[0]


# gate of the lookup: every representative gets its class; random images of representatives too
rng = np.random.default_rng(344)
for c in range(1, 710):
    assert class_of(BASIS[c]) == c
for _ in range(300):
    c, g = int(rng.integers(1, 709)), int(rng.integers(0, 168 * 168))
    assert class_of([int(IMG[g, b]) for b in BASIS[c]]) == c
print('gate: the class lookup gives every representative and 300 random images their class (%.0f s)' % (time.time() - t0))

# ---- the labels and the caps -----------------------------------------------------------------------------------
E = BASIS[CL]
k = len(E)
e_el = span(E)
reps = sorted({min(m ^ x for x in e_el) for m in range(512)} - {0})
assert len(reps) == 512 // len(e_el) - 1
cap1 = {}
by_class = {}
for m in reps:
    c = class_of(E + [m])
    by_class.setdefault(c, []).append(m)
    cap1[m] = LEVEL - lb[c]
print('class %d, basis %s, level %d: %d labels; by the class of E + label (class: labels, lb, cap):' % (CL, E, LEVEL, len(reps)))
for c in sorted(by_class):
    print('   %d: %d labels, lb %d (cert %s, lb_used %s), cap %d' % (c, len(by_class[c]), lb[c], cert[c], lbused[c], LEVEL - lb[c]))
allowed = [m for m in reps if cap1[m] > 0]
ub = {m: cap1[m] for m in allowed}
print('labels with a positive cap: %d, with multiplicities %d; needed: %d' % (len(allowed), sum(ub.values()), LEVEL))

cons = {}
stats = {}
pool = reps if ALL else allowed
seen = set()
for r in (2, 3):
    for combo in combinations(pool, r):
        if dim_of(E + list(combo)) != k + r:
            continue
        el = frozenset(span(E + list(combo)))
        if el in seen:
            continue
        seen.add(el)
        inside = tuple(m for m in allowed if m in el)
        if len(inside) < 2:
            continue
        c = class_of(E + list(combo))
        cap = LEVEL - lb[c]
        st = stats.setdefault(k + r, [0, 0, {}])
        st[0] += 1
        if cap < sum(ub[m] for m in inside):
            cons[inside] = min(cons.get(inside, 10 ** 9), max(cap, 0))
            st[1] += 1
            key = (c, lb[c], len(inside))
            st[2][key] = st[2].get(key, 0) + 1
for d in sorted(stats):
    st = stats[d]
    print('subspaces of dimension %d above E with 2 or more allowed labels: %d; cap below the labels inside: %d'
          % (d, st[0], st[1]))
    agg = {}
    for (c, b, n), v in st[2].items():
        agg[(b, n)] = agg.get((b, n), 0) + v
    print('   (lb, labels inside): number', sorted(agg.items()))
    print('   by class (class, lb, labels inside): number', sorted(st[2].items()))
print('binding caps: %d (%.0f s)' % (len(cons), time.time() - t0))
if DUMP:
    with open(DUMP, 'w') as f:
        f.write('labels %s\n' % ' '.join('%d:%d' % (m, ub[m]) for m in allowed))
        for inside, cap in sorted(cons.items()):
            f.write('%d %s\n' % (cap, ' '.join(map(str, inside))))

# ---- the largest number of labels that meets the caps: HiGHS ---------------------------------------------------
from scipy.optimize import milp, LinearConstraint, Bounds
idx = {m: j for j, m in enumerate(allowed)}
if sum(ub.values()) < LEVEL:
    print('RESULT: fewer allowed labels than the level: EXCLUDED')
    sys.exit(0)
a = np.zeros((max(len(cons), 1), len(allowed)))
b = np.full(max(len(cons), 1), 1e9)
for r, (inside, cap) in enumerate(sorted(cons.items())):
    for m in inside:
        a[r, idx[m]] = 1
    b[r] = cap
res = milp(-np.ones(len(allowed)), constraints=LinearConstraint(a, -np.inf, b), integrality=np.ones(len(allowed)),
           bounds=Bounds(np.zeros(len(allowed)), np.array([ub[m] for m in allowed], dtype=float)))
assert res.status == 0, res.message
x = [int(round(v)) for v in res.x]
assert all(sum(x[idx[m]] for m in inside) <= cap for inside, cap in cons.items())
best = sum(x)
print('HiGHS: the most labels that meet the caps: %d; needed %d: %s'
      % (best, LEVEL, 'EXCLUDED' if best < LEVEL else 'not excluded'))
print('   one choice:', [(m, x[idx[m]]) for m in allowed if x[idx[m]]])

# ---- my own certificate: "at least m labels meet the caps" as a formula, CaDiCaL, drat-trim --------------------
def cnf_atleast(m):
    """Variables: y[j][t] = copy t of label j is NOT used (t < ub).  Copies are ordered: copy t+1 used implies copy
    t used.  A cap "at most cap of the copies of these labels are used" = every set of cap + 1 copies has an unused
    one.  "At least m used" = at most K = total - m unused: Sinz's sequential counter on the y."""
    var, top, clauses = [], 0, []
    for mm in allowed:
        var.append(list(range(top + 1, top + 1 + ub[mm])))
        top += ub[mm]
    for vs in var:
        for t in range(1, len(vs)):
            clauses.append([-vs[t - 1], vs[t]])          # copy t-1 unused -> copy t unused
    for inside, cap in sorted(cons.items()):
        lits = [v for mm in inside for v in var[idx[mm]]]
        for sub in combinations(lits, cap + 1):
            clauses.append(list(sub))
    ys = [v for vs in var for v in vs]
    n, K = len(ys), len(ys) - m
    assert K >= 0
    if K == 0:
        clauses += [[-y] for y in ys]
        return top, clauses
    s_ = [[0] * (K + 1) for _ in range(n)]
    for i in range(n - 1):
        for j in range(1, K + 1):
            top += 1
            s_[i][j] = top
    clauses.append([-ys[0], s_[0][1]])
    for j in range(2, K + 1):
        clauses.append([-s_[0][j]])
    for i in range(1, n - 1):
        clauses.append([-ys[i], s_[i][1]])
        clauses.append([-s_[i - 1][1], s_[i][1]])
        for j in range(2, K + 1):
            clauses.append([-ys[i], -s_[i - 1][j - 1], s_[i][j]])
            clauses.append([-s_[i - 1][j], s_[i][j]])
        clauses.append([-ys[i], -s_[i - 1][K]])
    clauses.append([-ys[n - 1], -s_[n - 2][K]])
    return top, clauses


if '--sat' in sys.argv:
    import subprocess, tempfile
    targets = [int(v) for v in sys.argv[sys.argv.index('--sat') + 1].split(',')]
    with tempfile.TemporaryDirectory() as tmp:
        for m in targets:
            nv, clauses = cnf_atleast(m)
            cnf, proof = Path(tmp) / ('m%d.cnf' % m), Path(tmp) / ('m%d.drat' % m)
            with open(cnf, 'w') as f:
                f.write('p cnf %d %d\n' % (nv, len(clauses)))
                for c in clauses:
                    f.write(' '.join(map(str, c)) + ' 0\n')
            out = subprocess.run(['cadical', '--no-binary', '-q', str(cnf), str(proof)], capture_output=True,
                                 text=True, timeout=600)
            if out.returncode == 10:
                model = set()
                for line in out.stdout.splitlines():
                    if line.startswith('v '):
                        model |= {int(t) for t in line.split()[1:]}
                xs = {}
                j = 0
                for mm in allowed:
                    cnt = 0
                    for t in range(ub[mm]):
                        j += 1
                        if -j in model:
                            cnt += 1
                    xs[mm] = cnt
                assert sum(xs.values()) >= m and all(sum(xs[mm] for mm in inside) <= cap for inside, cap in cons.items())
                print('my formula "at least %d labels": SAT, and the model meets every cap (%d variables, %d clauses)'
                      % (m, nv, len(clauses)))
            else:
                assert out.returncode == 20, out.returncode
                chk = subprocess.run(['drat-trim', str(cnf), str(proof)], capture_output=True, text=True, timeout=600)
                verdict = [l for l in chk.stdout.splitlines() if l.startswith('s ')]
                print('my formula "at least %d labels": UNSAT (CaDiCaL); drat-trim on the proof (%d bytes): %s '
                      '(%d variables, %d clauses)' % (m, proof.stat().st_size, verdict[-1] if verdict else 'NO VERDICT',
                                                      nv, len(clauses)))
print('%.0f s' % (time.time() - t0))
