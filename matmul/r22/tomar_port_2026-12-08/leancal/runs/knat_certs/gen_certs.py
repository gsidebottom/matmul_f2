#!/usr/bin/env python3
"""gen_certs.py TRACE OUT: the Python version of Leancal/KCert.lean, as a check of it.  TRACE: the dead and inner
nodes of the search by the hints, from a copy of leancal that make_dump.py makes (leancal --knat --improve, its
standard error).  OUT: the hints and the certificates of the leaves, one line a leaf: "NODES HINTS CERTS BITS",
hexadecimal, as leancal --certs-out writes them.  On the first 100 leaves of family A it writes the same lines as
leancal --knat --improve --certs.  A dead node gets the certificate with the fewest lanes + 4 a functional, of at
most 32 lanes; else the record 0 (the count) and its hinted term.  The record layout is that of certCheck in
Leancal/KNat.lean."""
import sys, itertools, collections
from f2 import *

M324 = (1 << 324) - 1

def solve_comb(v, parts):
    """v as a sum of one vector from each span in parts (lists of basis vectors): the vectors, or None"""
    gens = [(i, k) for i, p in enumerate(parts) for k in p]
    # Gaussian elimination tracking combinations
    rows = []   # (pivot, vec, mask of gens)
    for gi, (i, k) in enumerate(gens):
        vec, mk = k, 1 << gi
        for p, b, m in rows:
            if (vec >> p) & 1: vec ^= b; mk ^= m
        if vec:
            p = vec.bit_length() - 1
            rows = [(q, b ^ vec, m ^ mk) if (b >> p) & 1 else (q, b, m) for q, b, m in rows]
            rows.append((p, vec, mk))
    mk = 0
    for p, b, m in rows:
        if (v >> p) & 1: v ^= b; mk ^= m
    if v: return None
    out = [0] * len(parts)
    for gi, (i, k) in enumerate(gens):
        if (mk >> gi) & 1: out[i] ^= k
    return out

def refute(fs, T, b, maxlanes):
    """the fewest lanes that refute value b: a list of (kind, X, vector), kind 'P' or 'K'"""
    for size in range(2, min(4, maxlanes) + 1):
        for ns in (1, 3):
            nq = size - ns
            if nq < 0: continue
            for Sp in itertools.combinations(T, ns):
                v = 0
                for X in Sp: v ^= fs[X].preimages()[b]
                rest = [Y for Y in T if Y not in Sp]
                for Q in itertools.combinations(rest, nq):
                    sol = solve_comb(v, [fs[X].rker for X in Sp] + [fs[Y].rker for Y in Q])
                    if sol is None: continue
                    lanes = [('P', X, fs[X].preimages()[b] ^ sol[i]) for i, X in enumerate(Sp)]
                    lanes += [('K', Y, sol[ns + j]) for j, Y in enumerate(Q)]
                    return lanes
    return None

def refute_shape(fs, T, b, Sp, Q):
    """the lanes of the shape (Sp, Q) that refute value b, or None"""
    v = 0
    for X in Sp: v ^= fs[X].preimages()[b]
    sol = solve_comb(v, [fs[X].rker for X in Sp] + [fs[Y].rker for Y in Q])
    if sol is None: return None
    ns = len(Sp)
    return [('P', X, fs[X].preimages()[b] ^ sol[i]) for i, X in enumerate(Sp)] + \
           [('K', Y, sol[ns + j]) for j, Y in enumerate(Q)]

def refute_linear(fs, T, basis_vals):
    """one shape that refutes every value of the basis: a list of groups (lanes for each basis value), or None"""
    for size in range(2, 5):
        for ns in (1, 3):
            nq = size - ns
            if nq < 0: continue
            for Sp in itertools.combinations(T, ns):
                rest = [Y for Y in T if Y not in Sp]
                for Q in itertools.combinations(rest, nq):
                    gs = []
                    for b in basis_vals:
                        r = refute_shape(fs, T, b, Sp, Q)
                        if r is None: break
                        gs.append(r)
                    else:
                        return gs
    return None

def echelon(vals):
    """a basis of the span of vals with strictly increasing highest bits"""
    bs = sorted(v for _, v in basis(vals))
    return bs

def witnesses(X, Rc, Rp, bp, cp, d):
    """the witness lanes that show X tight at the node (see certCheck): kinds Wb1, Wc1, Wb0, Wc0 on the
    untransposed residual"""
    if d == 0: return []
    lk = [w for w in range(1, 512) if vec_mat(Rp.rows, w) == 0 and PAR[w & bp]]
    rk = [k for k in range(1, 512) if mat_vec(Rp.rows, k) == 0 and PAR[k & cp]]
    if d == 2:
        assert lk and rk; return [('Wb1', X, lk[0]), ('Wc1', X, rk[0])]
    if lk: return [('Wb1', X, lk[0])]
    if rk: return [('Wc1', X, rk[0])]
    x = Rp.preimages().get(bp); y = Rp.copreimages().get(cp)
    assert x is not None and y is not None and not PAR[x & cp] and not PAR[y & bp]
    return [('Wc0', X, x), ('Wb0', X, y)]

def certificate(nd, lanes, fs, a, side, wit):
    """the certificate of the term with first factor a from one side: (cost, record fields) or None"""
    xl = nd['xl']
    F = [X for X in range(1, xl) if PAR[a & X]]
    T = [X for X in F if fs[X].rank == (nd['u'] >> (8 * X)) & 255]
    if not T: return None
    B0 = ALL
    for X in T: B0 &= fs[X].colset
    # exclusion: a basis of the annihilator of B0 from the left kernels, functionals chosen greedily
    need = 9 - len(basis([v for v in range(512) if (B0 >> v) & 1]))
    E = []; vecs = []; used = []
    while len(basis(vecs)) < need:
        X = max((X for X in T if X not in used),
                key=lambda X: (len(basis(vecs + fs[X].lker)), -len(wit(X))))
        used.append(X)
        for w in fs[X].lker:
            if len(basis(vecs + [w])) > len(basis(vecs)): vecs.append(w); E.append(('E', X, w))
    vals = [v for v in range(1, 512) if (B0 >> v) & 1]
    bv = echelon(vals)
    lin = refute_linear(fs, T, bv) if len(bv) >= 2 else None
    groups = None
    if len(vals) <= 8:
        groups = []
        for b in vals:
            r = refute(fs, T, b, 4)
            if r is None: groups = None; break
            groups.append(r)
    linear = 0
    if lin is not None and (groups is None or len(lin) < len(groups)):
        groups = lin; vals = bv; linear = 1
    if groups is None: return None
    funcs = set(X for _, X, _ in E) | set(X for g in groups for _, X, _ in g)
    W = [w for X in sorted(funcs) for w in wit(X)]
    m = 4 * len(groups) + len(E) + len(W)
    if m > 32: return None
    return (m + 4 * len(funcs), side, groups, E, W, sorted(funcs), vals, linear)

def record(side, groups, E, W, funcs, vals, linear):
    """the bits of a certificate record and its length"""
    G = len(groups)
    lanes = []
    for g in groups:
        blk = [l for l in g if l[0] == 'P'] + [l for l in g if l[0] == 'K']
        while len(blk) < 4: blk.append(('K', blk[0][1], 0))
        lanes += blk
    lanes += E + W
    m = len(lanes); nf = len(funcs)
    bits = 1 | (side << 1) | (nf << 2) | (m << 8) | (G << 14) | (linear << 18)
    off = 19
    for i, v in enumerate(vals): bits |= v << (off + 9 * i)
    off += 9 * G
    for i, (_, _, v) in enumerate(lanes): bits |= v << (off + 9 * i)
    off += 9 * m
    for kind in ('P', 'Wb1', 'Wc1', 'Wb0', 'Wc0'):
        mk = sum(1 << i for i, l in enumerate(lanes) if l[0] == kind)
        bits |= mk << off; off += m
    for X in funcs:
        cm = sum(1 << i for i, l in enumerate(lanes) if l[1] == X)
        bits |= (X | (cm << 9)) << off; off += 9 + m
    return bits, off

def main():
    tgt = None; leaves = []; inner = {}
    for line in open(sys.argv[1]):
        if line.startswith('TARGET'):
            f = line.split(); tgt = dict(xl=int(f[1]), orbit=int(f[4], 16))
        elif line.startswith('INNER') or line.startswith('DEAD'):
            f = line.split(); node = int(f[1])
            if node == 1: leaves.append([])
            leaves[-1].append(line)
    xl = tgt['xl']
    out = open(sys.argv[2], 'w'); st = collections.Counter()
    for lines in leaves:
        hints = 0; certs = 0; cpos = 0; inner = {}; nn = 0
        for line in lines:
            f = line.split(); node = int(f[1]); depth = int(f[2]); nn = max(nn, node)
            if f[0] == 'INNER':
                inner[depth] = dict(l=int(f[3]), u=int(f[4], 16), rk=int(f[5], 16), res=int(f[8], 16))
                hints |= (2 * int(f[3])) << (6 * (node - 1))
                continue
            nd = parse_dead(' '.join(f[:2] + f[3:])); nd['xl'] = xl
            lanes = [(nd['res'] >> (324 * X)) & M324 for X in range(xl)]
            fb = [None] + [Func(lanes[X]) for X in range(1, xl)]
            fc = [None] + [Func(lanes[X], True) for X in range(1, xl)]
            p = inner.get(depth - 1) if depth > 0 else None
            if p is None:
                pu, prk, ap, bp, cp, prs = nd['u'], nd['rk'], 0, 0, 0, None
            else:
                ap = (nd['fa'] >> (9 * p['l'])) & 511
                pu, prk, prs = p['u'], p['rk'], p['res']
                X0 = next(X for X in range(1, xl) if PAR[ap & X])
                dd = lanes[X0] ^ ((prs >> (324 * X0)) & M324)
                rows = [(dd >> (18 * y)) & 511 for y in range(9)]
                bp = sum(1 << y for y in range(9) if rows[y]); cp = next(r for r in rows if r)
            wcache = {}
            def wit(X):
                if X not in wcache:
                    inxs = PAR[ap & X]
                    d = ((nd['u'] >> (8 * X)) & 255) + inxs - ((prk >> (8 * X)) & 255)
                    if d == 0: wcache[X] = []
                    else:
                        assert inxs and d in (1, 2)
                        wcache[X] = witnesses(X, fb[X], Func((prs >> (324 * X)) & M324), bp, cp, d)
                return wcache[X]
            best = None
            for l in range(nd['r']):
                if (nd['assigned'] >> l) & 1: continue
                if nd['sym'] and (nd['single'] >> l) & 1: continue
                a = (nd['fa'] >> (9 * l)) & 511
                for side, fs in ((0, fb), (1, fc)):
                    c = certificate(nd, lanes, fs, a, side, wit)
                    if c is not None and (best is None or c[0] < best[0][0]): best = (c, l)
            if best is None:
                st['count'] += 1
                hints |= (2 * nd['l'] + 1) << (6 * (node - 1))
                cpos += 1     # record 0
                continue
            (cost, side, groups, E, W, funcs, vals, linear), l = best
            hints |= (2 * l + 1) << (6 * (node - 1))
            bits, n = record(side, groups, E, W, funcs, vals, linear)
            st['linear'] += linear
            certs |= bits << cpos; cpos += n
            st['certificates'] += 1; st['lanes'] += 4 * len(groups) + len(E) + len(W); st['bits'] += n
        out.write(f"{nn} {hints:x} {certs:x} {cpos}\n")
    print(dict(st))

if __name__ == "__main__":
    main()
