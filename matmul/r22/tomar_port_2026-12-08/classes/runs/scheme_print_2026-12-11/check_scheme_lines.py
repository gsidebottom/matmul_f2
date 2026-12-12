# check_scheme_lines.py FILE [IPFILE]: reads the SCHEME lines that ipenum prints and checks each scheme from the
# text alone, in a third way.  A line names E by matrices that span it ("E 161,68,10") and lists the terms a:b:c,
# each factor 9 characters, character 3r+s = entry (r,s).
# The check: D = sum_s a_s x b_s x c_s + <3,3,3> over F2, in the coordinates x = 3i+j, y = 3j'+k, z = 3k'+i' of
# IsDecomp (Tomar's lean/RootSound/Tensor.lean), where <3,3,3> has a 1 exactly when j = j', k = k' and i = i'.
# For every (y, z) the vector of D over x must lie in E, which Gaussian elimination decides.
# With IPFILE, whose one solution is its labels each taken cap times, the first factors must be that solution.
import sys


def code(f):
    assert len(f) == 9 and set(f) <= {'0', '1'}
    return sum(int(f[p]) << p for p in range(9))


def in_span(v, basis):
    # basis: echelon form, a dict from the leading bit to the vector
    for h in sorted(basis, reverse=True):
        if (v >> h) & 1:
            v ^= basis[h]
    return v == 0


def echelon(vs):
    basis = {}
    for v in vs:
        for h in sorted(basis, reverse=True):
            if (v >> h) & 1:
                v ^= basis[h]
        if v:
            basis[v.bit_length() - 1] = v
    return basis


expect = None
if len(sys.argv) > 2:
    lines = open(sys.argv[2]).read().split('\n')
    r = int(lines[0].split()[1])
    vecs = [int(t) for t in lines[1].split()]
    caps = {}
    for ln in lines[2:]:
        w = ln.split()
        if w and w[0] == 'C' and w[3] == '1':
            caps[int(w[4])] = int(w[2])
    expect = sorted(v for i, v in enumerate(vecs) for _ in range(caps[i]))
    assert len(expect) == r, 'the caps must add up to R'

n = ok = 0
for line in open(sys.argv[1]):
    if not line.startswith('SCHEME'):
        continue
    n += 1
    head, body = line.split(': ', 1)
    w = head.split()
    e = [int(t) for t in w[w.index('E') + 1].split(',')]
    terms = [tuple(code(f) for f in t.split(':')) for t in body.split()]
    basis = echelon(e)
    ine = True
    for y in range(9):
        for z in range(9):
            v = 0
            for x in range(9):
                d = 0
                for a, b, c in terms:
                    d ^= (a >> x) & (b >> y) & (c >> z) & 1
                i, j = divmod(x, 3)
                j2, k = divmod(y, 3)
                k2, i2 = divmod(z, 3)
                d ^= int(j == j2 and k == k2 and i == i2)
                v |= d << x
            ine = ine and in_span(v, basis)
    first = sorted(a for a, b, c in terms)
    fok = 'not checked' if expect is None else ('ok' if first == expect else 'FAILED')
    ok += ine and fok != 'FAILED'
    print('scheme', n, '(' + ' '.join(w[2:w.index('terms')]) + '):', len(terms), 'terms, E', e,
          '; the difference lies in E:', 'ok' if ine else 'FAILED', '; first factors as the IP:', fok)
print('schemes', n, 'ok', ok)
