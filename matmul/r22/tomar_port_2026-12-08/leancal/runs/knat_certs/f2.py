"""F2 linear algebra on 9-bit vectors, and the node data of the dead-node trace."""
ALL = (1 << 512) - 1
PAR = [bin(v).count('1') & 1 for v in range(512)]
ODD = [sum(1 << v for v in range(512) if PAR[v & x]) for x in range(512)]   # the v with v.x odd

def basis(vecs):
    """a reduced basis (list of (pivot, vector)) of the span of vecs"""
    bs = []
    for v in vecs:
        for p, b in bs:
            if (v >> p) & 1: v ^= b
        if v:
            p = v.bit_length() - 1
            bs = [(q, b ^ v) if (b >> p) & 1 else (q, b) for q, b in bs]
            bs.append((p, v))
    return bs

def span_set(vecs):
    """the span as a 512-bit set"""
    s = 1
    for p, b in basis(vecs):
        t = 0
        x = s
        while x:
            lb = x & -x; v = lb.bit_length() - 1; t |= 1 << (v ^ b); x ^= lb
        s |= t
    return s

def kernel_basis(rows):
    """basis of {x : row.x = 0 for every row}"""
    bs = basis(rows)
    piv = {p for p, _ in bs}
    out = []
    for f in range(9):
        if f in piv: continue
        x = 1 << f
        for p, b in bs:
            if (b >> f) & 1: x |= 1 << p
        out.append(x)
    return out

def mat_vec(rows, x):
    """R x: bit y = row_y . x"""
    return sum(PAR[rows[y] & x] << y for y in range(9))

def vec_mat(rows, w):
    """w^T R"""
    s = 0
    for y in range(9):
        if (w >> y) & 1: s ^= rows[y]
    return s

class Func:
    """the residual of one functional: rows (row y over z), cols (column z over y)"""
    __slots__ = ('rows', 'cols', 'rank', 'colset', 'rowset', 'lker', 'rker', 'pre', 'prec')
    def __init__(self, lane, transpose=False):
        self.rows = [(lane >> (18 * y)) & 511 for y in range(9)]
        self.cols = [(lane >> (162 + 18 * z)) & 511 for z in range(9)]
        if transpose: self.rows, self.cols = self.cols, self.rows
        assert self.cols == [sum(((self.rows[y] >> z) & 1) << y for y in range(9)) for z in range(9)]
        self.rank = len(basis(self.rows))
        self.colset = span_set(self.cols)
        self.rowset = span_set(self.rows)
        self.lker = kernel_basis(self.cols)    # w with w^T R = 0 (w . col_z = 0)
        self.rker = kernel_basis(self.rows)    # x with R x = 0
        self.pre = None; self.prec = None
    def preimages(self):
        """b -> one x with R x = b, for b in the column space"""
        if self.pre is None:
            self.pre = {}
            for x in range(512):
                b = mat_vec(self.rows, x)
                if b not in self.pre: self.pre[b] = x
        return self.pre
    def copreimages(self):
        """c -> one y with y^T R = c^T, for c in the row space"""
        if self.prec is None:
            self.prec = {}
            for y in range(512):
                c = vec_mat(self.rows, y)
                if c not in self.prec: self.prec[c] = y
        return self.prec

def parse_dead(line):
    f = line.split()
    assert f[0] == 'DEAD'
    h = lambda s: int(s, 16)
    return dict(node=int(f[1]), l=int(f[2]), sym=f[3] == 'true', r=int(f[4]), fa=h(f[5]), assigned=h(f[6]),
                single=h(f[7]), u=h(f[8]), rk=h(f[9]), tight=h(f[10]), slack=h(f[11]), res=h(f[12]))
