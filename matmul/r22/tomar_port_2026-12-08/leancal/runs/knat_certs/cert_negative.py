#!/usr/bin/env python3
"""cert_negative.py LEANCAL CERTS INSTANCES OUTDIR TARGET: wrong certificates must fail.  CERTS: a file of
leancal --knat --certs-out for the instances INSTANCES of the target TARGET.  For each kind of error, the first leaf
with a certificate where it applies gets one wrong record; leancal --knat --certs-in on that leaf alone must report 0
of 1 instances (flag 4).  The kind 'identity' writes the record unchanged and must pass.  Prints one line a kind."""
import sys, subprocess, os

def parse(cs, nbits):
    recs = []; pos = 0
    while pos < nbits:
        if not (cs >> pos) & 1: recs.append(None); pos += 1; continue
        r = cs >> pos
        side = (r >> 1) & 1; nf = (r >> 2) & 63; m = (r >> 8) & 63; G = (r >> 14) & 15; lin = (r >> 18) & 1
        off = 19
        vals = [(r >> (off + 9 * i)) & 511 for i in range(G)]; off += 9 * G
        vecs = [(r >> (off + 9 * i)) & 511 for i in range(m)]; off += 9 * m
        masks = []
        for k in range(5): masks.append((r >> off) & ((1 << m) - 1)); off += m
        funcs = []
        for j in range(nf):
            e = (r >> off) & ((1 << (9 + m)) - 1); funcs.append([e & 511, e >> 9]); off += 9 + m
        recs.append(dict(side=side, G=G, lin=lin, vals=vals, vecs=vecs, masks=masks, funcs=funcs))
        pos += off
    assert pos == nbits
    return recs

def encode(recs):
    cs = 0; pos = 0
    for rc in recs:
        if rc is None: pos += 1; continue
        m = len(rc['vecs']); nf = len(rc['funcs']); G = rc['G']
        bits = 1 | (rc['side'] << 1) | (nf << 2) | (m << 8) | (G << 14) | (rc['lin'] << 18)
        off = 19
        for i, v in enumerate(rc['vals']): bits |= v << (off + 9 * i)
        off += 9 * len(rc['vals'])
        for i, v in enumerate(rc['vecs']): bits |= v << (off + 9 * i)
        off += 9 * m
        for mk in rc['masks']: bits |= mk << off; off += m
        for X, cm in rc['funcs']: bits |= (X | (cm << 9)) << off; off += 9 + m
        cs |= bits << pos; pos += off
    return cs, pos

def drop_lane(rc, i):
    """the record without lane i"""
    lo = lambda x: (x & ((1 << i) - 1)) | ((x >> (i + 1)) << i)
    rc = dict(rc); rc['vecs'] = rc['vecs'][:i] + rc['vecs'][i + 1:]
    rc['masks'] = [lo(mk) for mk in rc['masks']]
    rc['funcs'] = [[X, lo(cm)] for X, cm in rc['funcs'] if lo(cm)]
    return rc

def wlanes(rc): return rc['masks'][1] | rc['masks'][2] | rc['masks'][3] | rc['masks'][4]

def kinds():
    def e_vector(rc):
        i = 4 * rc['G']
        if i >= len(rc['vecs']) or (wlanes(rc) >> i) & 1: return None
        rc = dict(rc); rc['vecs'] = list(rc['vecs']); rc['vecs'][i] ^= 1; return rc
    def drop_e(rc):
        i = 4 * rc['G']
        if i >= len(rc['vecs']) or (wlanes(rc) >> i) & 1: return None
        return drop_lane(rc, i)
    def value(rc):
        if rc['G'] == 0: return None
        rc = dict(rc); rc['vals'] = [rc['vals'][0] ^ 1] + rc['vals'][1:]; return rc
    def side(rc):
        rc = dict(rc); rc['side'] ^= 1; return rc
    def func(rc):
        rc = dict(rc); rc['funcs'] = [list(f) for f in rc['funcs']]; rc['funcs'][0][0] ^= 1; return rc
    def drop_witness(rc):
        w = wlanes(rc)
        if not w: return None
        i = (w & -w).bit_length() - 1
        return drop_lane(rc, i)
    def lin(rc):
        if rc['G'] < 2: return None
        rc = dict(rc); rc['lin'] ^= 1; return rc
    def p_to_k(rc):
        if rc['G'] == 0: return None
        rc = dict(rc); rc['masks'] = list(rc['masks']); p = rc['masks'][0]; rc['masks'][0] = p ^ (p & -p); return rc
    def two_funcs(rc):
        if len(rc['funcs']) < 2: return None
        rc = dict(rc); rc['funcs'] = [list(f) for f in rc['funcs']]
        cm1 = rc['funcs'][1][1]; rc['funcs'][0][1] |= cm1 & -cm1; return rc
    def g_more(rc):
        if rc['G'] == 0 or rc['lin']: return None
        rc = dict(rc); rc['G'] -= 1; rc['vals'] = rc['vals'][:-1]   # one group too few, its lanes become E/K
        return rc
    def identity(rc): return dict(rc)
    def parity(rc):
        if not rc['masks'][1]: return None
        rc = dict(rc); rc['masks'] = list(rc['masks'])
        rc['masks'][3] |= rc['masks'][1]; rc['masks'][1] = 0; return rc    # Wb1 lanes become Wb0
    def order(rc):
        if rc['G'] < 2 or rc['lin']: return None
        rc = dict(rc); rc['vals'] = [rc['vals'][1], rc['vals'][0]] + rc['vals'][2:]; return rc
    def func_beyond(rc):
        # a functional with lanes E only gets a number beyond the functionals of class 460 (xl = 64): its residual
        # reads as 0, so its lanes E would pass; the check must refuse a functional outside xs(a)
        wl = wlanes(rc); el = ((1 << len(rc['vecs'])) - 1) ^ ((1 << (4 * rc['G'])) - 1) ^ wl
        for i, (X, cm) in enumerate(rc['funcs']):
            if cm & ~el == 0:
                rc = dict(rc); rc['funcs'] = [list(f) for f in rc['funcs']]; rc['funcs'][i][0] = 100 + i
                return rc
        return None
    return [('identity (must pass)', identity), ('func-beyond', func_beyond), ('witness-parity', parity), ('group-order', order),
            ('e-vector', e_vector), ('drop-e', drop_e), ('value', value), ('side', side), ('func', func),
            ('drop-witness', drop_witness), ('lin', lin), ('p-to-k', p_to_k), ('two-funcs', two_funcs),
            ('fewer-groups', g_more)]

def main():
    leancal, certs, insts, outdir = sys.argv[1:5]
    os.makedirs(outdir, exist_ok=True)
    lines = open(certs).read().split('\n'); il = open(insts).read().split('\n')
    target = os.path.join(os.path.dirname(os.path.dirname(leancal)), '..', '..', 'inputs', 'q460.t')
    for name, fn in kinds():
        done = False
        for li, line in enumerate(lines):
            if not line: continue
            n, h, c, nb = line.split()
            recs = parse(int(c, 16), int(nb))
            for ri, rc in enumerate(recs):
                if rc is None: continue
                bad = fn(rc)
                if bad is None: continue
                recs2 = list(recs); recs2[ri] = bad
                cs, nbits = encode(recs2)
                open(f'{outdir}/{name}.a', 'w').write(il[li] + '\n')
                open(f'{outdir}/{name}.c', 'w').write(f'{n} {h} {cs:x} {nbits}\n')
                r = subprocess.run([leancal, '--knat', '--certs-in', f'{outdir}/{name}.c', '--target', sys.argv[5],
                                    f'{outdir}/{name}.a'], capture_output=True, text=True)
                res = [l for l in r.stderr.split('\n') if 'instances give' in l or 'certificate file' in l]
                print(f'{name}: leaf {li}, record {ri}: exit {r.returncode}; {res[0] if res else r.stderr[-300:]}')
                done = True
                break
            if done: break
        if not done: print(f'{name}: no record where it applies')

if __name__ == "__main__":
    main()
