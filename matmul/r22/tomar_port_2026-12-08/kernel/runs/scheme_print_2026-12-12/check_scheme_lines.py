# check_scheme_lines.py FILE [INSTFILE]: reads the SCHEME lines that ckern prints and checks each scheme from the
# text alone, in a third way.  A line lists the terms a:b:c, each factor 9 characters, character 3r+s = bit 3r+s of
# the code = entry (r,s).  It names either E by matrices that span it ("E 20,10") or a target file ("target FILE").
# With E: D = sum_s a_s x b_s x c_s + <3,3,3> over F2, in the coordinates x = 3i+j, y = 3j'+k, z = 3k'+i' of IsDecomp
# (Tomar's lean/RootSound/Tensor.lean), where <3,3,3> has a 1 exactly when j = j', k = k' and i = i'.  For every
# (y, z) the vector of D over x must lie in E, which Gaussian elimination decides.
# With a target file: sum_s a_s x b_s x c_s must equal the tensor whose lines "x y z" each add e_x x e_y x e_z.
# With INSTFILE: the first factors, in order, must be the values of the line that the label "line L" names.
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


def ints(line):
    body = line.split(':', 1)[1] if ':' in line else line
    return [int(t) for t in body.replace(',', ' ').split()]


inst = None
if len(sys.argv) > 2:
    inst = open(sys.argv[2]).read().split('\n')

n = ok = 0
for line in open(sys.argv[1]):
    if not line.startswith('SCHEME'):
        continue
    n += 1
    head, body = line.split(': ', 1)
    w = head.split()
    terms = [tuple(code(f) for f in t.split(':')) for t in body.split()]
    d = [[[0] * 9 for _ in range(9)] for _ in range(9)]
    for a, b, c in terms:
        for x in range(9):
            for y in range(9):
                for z in range(9):
                    d[x][y][z] ^= (a >> x) & (b >> y) & (c >> z) & 1
    if 'E' in w:
        e = [int(t) for t in w[w.index('E') + 1].split(',')]
        what = 'E %s, the difference lies in E' % e
        for x in range(9):
            for y in range(9):
                for z in range(9):
                    i, j = divmod(x, 3)
                    j2, k = divmod(y, 3)
                    k2, i2 = divmod(z, 3)
                    d[x][y][z] ^= int(j == j2 and k == k2 and i == i2)
        basis = echelon(e)
        good = all(in_span(sum(d[x][y][z] << x for x in range(9)), basis) for y in range(9) for z in range(9))
    else:
        tf = w[w.index('target') + 1]
        what = 'target %s, the sum equals it' % tf.split('/')[-1]
        for tl in open(tf):
            v = tl.split()
            if len(v) == 3:
                d[int(v[0])][int(v[1])][int(v[2])] ^= 1
        good = not any(d[x][y][z] for x in range(9) for y in range(9) for z in range(9))
    fok = 'not checked'
    if inst is not None:
        ln = int(w[w.index('line') + 1])
        fok = 'ok' if [a for a, b, c in terms] == ints(inst[ln - 1]) else 'FAILED'
    ok += good and fok != 'FAILED'
    print('scheme', n, '(line %s):' % w[w.index('line') + 1], len(terms), 'terms,', what + ':', 'ok' if good else 'FAILED',
          '; first factors as the instance line:', fok)
print('schemes', n, 'ok', ok)
