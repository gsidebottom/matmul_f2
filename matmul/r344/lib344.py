#!/usr/bin/env python3
"""lib344.py : shared functions of the <3,4,4> analysis (matmul/r344/ANALYSIS.md).

Standard library only, so that every script that reads the tables of other repositories runs with `python3 -I`.
With -I the folder of a script is not on the module path; a script loads this file by its path (see load_module).

A 3x3 matrix over F2 is an integer below 512: the entry (i, j) is bit 3 i + j, as in Tomar's tables
(1 = E11, 10 = E12 + E21, 84 = E13 + E22 + E31).  A subspace is given by a basis or by the list of its elements.
"""
import csv
import importlib.util
import re
from array import array
from pathlib import Path

HERE = Path(__file__).resolve().parent
R334 = HERE.parent / 'r334'                     # the <3,3,4> folder of this repository (read only)


def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------------------------------------------------------
# linear algebra on 3x3 matrices
# ---------------------------------------------------------------------------------------------------------------
def dimension(vectors):
    basis = {}
    for v in vectors:
        while v:
            pos = v.bit_length() - 1
            if pos not in basis:
                basis[pos] = v
                break
            v ^= basis[pos]
    return len(basis)


def rows_of(x, n=3, m=3):
    return [(x >> (m * i)) & ((1 << m) - 1) for i in range(n)]


def rank_of(x, n=3, m=3):
    return dimension(rows_of(x, n, m))


RANK = [rank_of(x) for x in range(512)]
PAR = bytes(bin(x).count('1') & 1 for x in range(512))


def transpose(x):
    return sum(1 << (3 * j + i) for i in range(3) for j in range(3) if x >> (3 * i + j) & 1)


def span(basis):
    out = [0]
    for b in basis:
        if b not in out:
            out += [b ^ x for x in out]
    return sorted(out)


def basis_of(elements):
    basis, have = [], [0]
    for x in sorted(elements):
        if x not in have:
            basis.append(x)
            have += [x ^ y for y in have]
    return basis


def annihilator(basis):
    """The matrices X with <b, X> = 0 (entrywise pairing) for every b of the basis."""
    return [x for x in range(512) if all(PAR[x & b] == 0 for b in basis)]


def hist(elements):
    h = [0, 0, 0, 0]
    for x in elements:
        h[RANK[x]] += 1
    return tuple(h)


def outer(u, v):
    """The matrix u v^T for column vectors u, v given as 3-bit integers (bit r of u is the entry r)."""
    return sum(v << (3 * r) for r in range(3) if u >> r & 1)


# ---------------------------------------------------------------------------------------------------------------
# the group G0 = GL3 x GL3 acting by X -> P X Q^T
# ---------------------------------------------------------------------------------------------------------------
def gl3():
    out = []
    for a in range(1, 8):
        for b in range(1, 8):
            if b == a:
                continue
            for c in range(1, 8):
                if c not in (a, b, a ^ b):
                    out.append((a, b, c))          # the three columns
    return out


class Group:
    """img[g * 512 + x] is the image of the matrix x under the element g of G0 (28,224 elements)."""

    def __init__(self):
        g3 = gl3()
        assert len(g3) == 168
        self.order = len(g3) ** 2
        img = array('H', bytes(2 * 512 * self.order))
        g = 0
        for p in g3:
            for q in g3:
                base = g * 512
                unit = [outer(p[i], q[j]) for i in range(3) for j in range(3)]
                for x in range(1, 512):
                    low = x & -x
                    img[base + x] = img[base + (x ^ low)] ^ unit[low.bit_length() - 1]
                g += 1
        self.img = img

    def maps_into(self, basis, member):
        """The number of group elements that map every matrix of the basis into the set given by `member`
        (a bytes object of length 512)."""
        img, count = self.img, 0
        b0, rest = basis[0], basis[1:]
        for base in range(0, 512 * self.order, 512):
            if member[img[base + b0]]:
                for b in rest:
                    if not member[img[base + b]]:
                        break
                else:
                    count += 1
        return count


# ---------------------------------------------------------------------------------------------------------------
# the class table
# ---------------------------------------------------------------------------------------------------------------
def read_tsv(path):
    with open(path, newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def num(text):
    return int(text) if text.strip().lstrip('-').isdigit() else None


class Table:
    """The 710 classes of subspaces W of the 3x3 matrices (Tomar's archive), with several sets of lower bounds for
    rank(T334 mod W).

    wp      the bounds that Wu and Peng read from the two files ("strong" of their verifier): their input
    cert    wp, with the printed values of the classes 689 (Wang's table: 23) and 690 (Tomar's search: 23), which
            Tomar's Lean proof does not cover and Wu and Peng replace by 22
    ours    cert, with the 58 bounds of the verified route of matmul/r334/verus334 (class 709 at 28 among them) and
            the exact rank 20 of <2,3,4> (D'Ambrosio) for the classes 594 and 602
    survey  ours, with the 40 bounds of the survey of the low planes (programs that are not formally verified), and
            each class with the larger bound of itself and the class of its transposes
    """

    def __init__(self, wp, inputs, group=None):
        inputs = Path(inputs)
        self.wp_classes = wp.load_classes(inputs)           # (wh, zh, base, strong); their loader checks the hashes
        seeded = read_tsv(inputs / 'seeded334.tsv')
        table = read_tsv(inputs / 'table_v2.tsv')
        assert len(seeded) == len(table) == len(self.wp_classes) == 710
        self.n = 710
        self.basis, self.dim, self.W, self.Z, self.wh, self.zh = [], [], [], [], [], []
        self.base, self.wp, self.cert = [], [], []
        self.rowdim, self.coldim = [], []
        for i, (s, t) in enumerate(zip(seeded, table)):
            assert int(s['idx']) == int(t['c']) == i
            basis = [int(b) for b in s['basis'].split(',') if b]
            w = span(basis)
            z = annihilator(basis)
            assert len(w) == 1 << len(basis) and len(w) * len(z) == 512 and int(s['dim']) == len(basis)
            wh, zh, base, strong = self.wp_classes[i]
            assert hist(w) == wh and hist(z) == zh
            self.basis.append(basis)
            self.dim.append(len(basis))
            self.W.append(w)
            self.Z.append(z)
            self.wh.append(wh)
            self.zh.append(zh)
            self.base.append(base)
            self.wp.append(strong)
            printed = [strong]
            if num(t['cert_lb']) is not None:
                printed.append(num(t['cert_lb']))
            if i == 689:
                printed.append(int(s['wang334']))            # 23, Wang's table
            self.cert.append(max(printed))
            # the spans of the rows and of the columns of the matrices of Z = W^perp
            self.rowdim.append(dimension(r for x in z for r in rows_of(x)))
            self.coldim.append(dimension(r for x in z for r in rows_of(transpose(x))))
        assert self.cert[689] == 23 and self.cert[690] == 23 and self.wp[689] == self.wp[690] == 22
        self.member = [bytes(1 if x in set(w) else 0 for x in range(512)) for w in self.W]
        self.key = {}
        for i in range(710):
            self.key.setdefault((self.dim[i], self.wh[i], self.zh[i]), []).append(i)
        self.group = group
        self._class_cache = {}
        self.ours58 = route_bounds()
        self.survey40 = survey_bounds()
        self.ours = list(self.cert)
        for c, (old, new) in self.ours58.items():
            assert self.wp[c] == old, (c, self.wp[c], old)
            self.ours[c] = max(self.ours[c], new)
        for c in (594, 602):
            self.ours[c] = max(self.ours[c], 20)
        self.survey = None                                   # needs the transposes: see with_survey()
        self.tr = None

    # -- classes of subspaces ----------------------------------------------------------------------------------
    def class_of(self, basis):
        """The class of the subspace with this basis (needs the group)."""
        w = span(basis)
        ck = tuple(w)
        if ck in self._class_cache:
            return self._class_cache[ck]
        basis = basis_of(w)
        key = (len(basis), hist(w), hist(annihilator(basis)))
        cands = self.key.get(key, [])
        found = None
        if len(cands) == 1:
            found = cands[0]
        else:
            for c in cands:
                if not basis or self.group.maps_into(basis, self.member[c]):
                    found = c
                    break
        assert found is not None, (basis, key)
        self._class_cache[ck] = found
        return found

    def transposes(self):
        if self.tr is None:
            self.tr = [self.class_of([transpose(b) for b in self.basis[c]]) for c in range(710)]
            assert all(self.tr[self.tr[c]] == c for c in range(710))
        return self.tr

    def with_survey(self):
        if self.survey is None:
            tr = self.transposes()
            s = list(self.ours)
            for c, (old, new, t) in self.survey40.items():
                assert tr[c] == t, (c, tr[c], t)
                s[c] = max(s[c], new)
            self.survey = [max(s[c], s[tr[c]]) for c in range(710)]
        return self.survey

    def stabilizer_order(self, c):
        return self.group.maps_into(self.basis[c], self.member[c]) if self.basis[c] else self.group.order


def invariant(w):
    """An invariant of the subspace with the elements w under G0: its dimension, the rank counts of w, of its
    annihilator and of its cosets, and for the functionals x, by their rank, the rank counts of the kernel of x in w.
    (Transposed subspaces have the same value.)"""
    basis = basis_of(w)
    z = annihilator(basis)
    sections = {}
    for x in range(1, 512):
        h = [0, 0, 0, 0]
        for y in w:
            if PAR[x & y] == 0:
                h[RANK[y]] += 1
        key = (RANK[x], tuple(h))
        sections[key] = sections.get(key, 0) + 1
    cosets, seen = {}, bytearray(512)
    for y in range(512):
        if not seen[y]:
            h = [0, 0, 0, 0]
            for v in w:
                seen[y ^ v] = 1
                h[RANK[y ^ v]] += 1
            cosets[tuple(h)] = cosets.get(tuple(h), 0) + 1
    return (len(basis), hist(w), hist(z), tuple(sorted(sections.items())), tuple(sorted(cosets.items())))


class FastClasses:
    """The class of a subspace: the invariant gives the candidates, the group decides between them.
    bound(elements, lb) gives lb of the class and asks the group only when the candidates have different bounds."""

    def __init__(self, table):
        self.table = table
        self.inv = {}
        for c in range(710):
            self.inv.setdefault(invariant(table.W[c]), []).append(c)
        self.cache = {}
        self.cache_inv = {}

    def candidates(self, elements):
        key = tuple(elements)
        if key not in self.cache_inv:
            self.cache_inv[key] = self.inv[invariant(elements)]
        return self.cache_inv[key]

    def class_of(self, elements):
        key = tuple(elements)
        if key not in self.cache:
            cands = self.candidates(elements)
            found = cands[0] if len(cands) == 1 else None
            if found is None:
                basis = basis_of(elements)
                for c in cands:
                    if self.table.group.maps_into(basis, self.table.member[c]):
                        found = c
                        break
            assert found is not None
            self.cache[key] = found
        return self.cache[key]

    def bound(self, elements, lb):
        cands = self.candidates(elements)
        values = {lb[c] for c in cands}
        return values.pop() if len(values) == 1 else lb[self.class_of(elements)]

    def gate(self, samples=400, seed=344):
        import random
        rng = random.Random(seed)
        img = self.table.group.img
        assert all(self.class_of(self.table.W[c]) == c for c in range(710))
        for _ in range(samples):                  # images of representatives under random group elements
            c, g = rng.randrange(1, 709), rng.randrange(self.table.group.order)
            assert self.class_of(span([img[512 * g + b] for b in self.table.basis[c]])) == c
        return len(self.inv)


def route_bounds():
    """The 58 bounds of the verified route, from the committed record of the main session's test
    (matmul/r334/runs/gate/wupeng_counting/test_ours.out): class -> (bound of Wu and Peng's reading, our bound)."""
    out = {}
    for line in (R334 / 'runs/gate/wupeng_counting/test_ours.out').read_text().splitlines():
        if re.match(r'\s+dim \d \(\d+\):', line):
            for item in line.split(':', 1)[1].split():
                c, rest = item.split(':')
                old, new = rest.split('>')
                out[int(c)] = (int(old), int(new))
    assert len(out) == 58 and out[709] == (27, 28) and out[707] == (26, 27), len(out)
    return out


def survey_bounds():
    """The 40 bounds of the survey of the low planes (matmul/r334/gate/low_planes.txt; not formally verified):
    class -> (bound of the table, proved bound, class of the transposes)."""
    out = {}
    for line in (R334 / 'gate/low_planes.txt').read_text().splitlines():
        f = line.split()
        if f and not f[0].startswith('#'):
            out[int(f[0])] = (int(f[1]), int(f[2]), int(f[3]))
    assert len(out) == 40
    return out


def upper_bounds():
    """Upper bounds for rank(T334 mod W) from the records of matmul/r334/runs/ub (decompositions found by a walk in
    the flip graph, and 4 m for a class whose annihilator lies in the span of m matrices of rank one), and from
    matmul/r334/README.md for the classes 708 (26, four decompositions) and 709 (29, Smirnov).  No class is above
    29: T334 mod W is a restriction of T334.
    class -> (upper bound, source)."""
    ub = {}

    def put(c, value, source):
        if c not in ub or value < ub[c][0]:
            ub[c] = (value, source)

    for line in (R334 / 'runs/ub/ub_classes.tsv').read_text().splitlines():
        f = line.split('\t')
        put(int(f[0]), int(f[3]), '4m')
    for name in ('planes_ub.txt', 'low_planes_ub_2026-12-24.txt'):
        for line in (R334 / 'runs/ub' / name).read_text().splitlines():
            f = line.split('\t')
            if f and f[0].isdigit():
                put(int(f[0]), int(f[2] if name == 'planes_ub.txt' else f[6]), 'flip graph')
    put(708, 26, 'completions of the point search')
    put(709, 29, 'Smirnov')
    put(594, 20, 'Hopcroft and Kerr')
    put(602, 20, 'Hopcroft and Kerr')
    for c in range(710):                # T334 mod W is a restriction of T334, so its rank is at most 29
        put(c, 29, 'a restriction of the whole tensor (Smirnov)')
    return ub
