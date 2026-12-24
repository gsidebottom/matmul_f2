#!/usr/bin/env python3
"""supclasses.py SEEDED_TSV CLASS IP_FILE [L]: for a plane class, the class of the 4-dimensional space S + <v> of every
label v of its IP, with the bound of the table, and the cap that the bound gives at length L (default: the R of the IP).
The class of a space: the least packed reduced echelon basis of its images under the group G0 = {a -> P a Q}."""
import csv, sys

def mat(v): return [[(v >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
def mask(m): return sum((m[i][j] & 1) << (3 * i + j) for i in range(3) for j in range(3))
def mul(a, b): return [[(a[i][0] & b[0][j]) ^ (a[i][1] & b[1][j]) ^ (a[i][2] & b[2][j]) for j in range(3)] for i in range(3)]
def det(m): return (m[0][0] & (m[1][1] & m[2][2] ^ m[1][2] & m[2][1])) ^ (m[0][1] & (m[1][0] & m[2][2] ^ m[1][2] & m[2][0])) ^ (m[0][2] & (m[1][0] & m[2][1] ^ m[1][1] & m[2][0]))

def main():
    tab, c, ipf = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    rows = {int(r['idx']): r for r in csv.DictReader(open(tab), delimiter='\t')}
    ip = open(ipf).read().split('\n')
    L = int(sys.argv[4]) if len(sys.argv) > 4 else int(ip[0].split()[1])
    labels = [int(x) for x in ip[1].split()]
    caps = {}
    for ln in ip[2:]:
        f = ln.split()
        if len(f) == 5 and f[0] == 'C' and f[3] == '1': caps[int(f[4])] = int(f[2])
    gl = [mat(v) for v in range(512) if det(mat(v)) == 1]
    assert len(gl) == 168
    bi = []
    for p in range(168):
        for q in range(168):
            bi.append([mask(mul(mul(gl[p], mat(1 << k)), gl[q])) for k in range(9)])
    def canon(basis):
        # the least packed reduced echelon basis of the images of the space (pivots from bit 8 down, full reduction)
        best = None
        bits = [[k for k in range(9) if (v >> k) & 1] for v in basis]
        for b9 in bi:
            rows_ = []
            for bs in bits:
                w = 0
                for k in bs: w ^= b9[k]
                rows_.append(w)
            r = 0; d = len(rows_)
            for bit in range(8, -1, -1):
                piv = -1
                for i in range(r, d):
                    if (rows_[i] >> bit) & 1: piv = i; break
                if piv < 0: continue
                rows_[r], rows_[piv] = rows_[piv], rows_[r]
                pr = rows_[r]
                for i in range(d):
                    if i != r and (rows_[i] >> bit) & 1: rows_[i] ^= pr
                r += 1
            assert r == d
            key = 0
            for i in range(d): key |= rows_[i] << (9 * i)
            if best is None or key < best: best = key
        return best
    sb = [int(x) for x in rows[c]['basis'].split(',')]
    d = int(rows[c]['dim'])
    cls = {}
    for i, r in rows.items():
        if int(r['dim']) == d + 1:
            k = canon([int(x) for x in r['basis'].split(',')])
            assert k not in cls
            cls[k] = i
    print('# class %d (dim %d, basis %s): %d classes of dimension %d; L = %d' % (c, d, sb, len(cls), d + 1, L))
    by = {}
    for li, v in enumerate(labels):
        k = cls[canon(sb + [v])]
        b = int(rows[k]['seeded'])
        assert caps.get(li) == L - b, (li, caps.get(li), L - b)
        by.setdefault((k, b), []).append(li)
    print('# class of S + <v>, its bound in the table, the cap L - bound, the labels (places in the IP)')
    for (k, b), ls in sorted(by.items(), key=lambda e: (e[0][1], e[0][0])):
        print('%4d  bound %2d  cap %d  kind %-22s  %2d labels: %s' % (k, b, L - b, rows[k]['kind'], len(ls), ' '.join(map(str, ls))))

main()
