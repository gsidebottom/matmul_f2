#!/usr/bin/env python3
"""rows344.py : the linear programs of ANALYSIS.md, section 8, with every coefficient as a fraction.

Standard library only.  The checker of the certificates (cert_check.py) and the program that finds them
(cert_find.py) both take their rows from here, so they speak of one program.  No solver is used here.

A program has
  keys    the unknowns: the entries of the histograms (see matmul/r334/exp/wupeng/wp_lp.py)
  fixed   the unknowns that are 0 (a weight that is not possible)
  ub      rows  sum of coefficient * unknown <= right side,  as (tag, {unknown: coefficient}, right side)
  eq      rows  sum of coefficient * unknown  = right side,  in the same form
and every unknown is >= 0.

The rows of Wu and Peng's relaxation come from wp_lp.build(exact=True) of the main session.  That file imports numpy
and scipy for its solver part.  The row builder does not use them, so where they are missing (python3 -I) empty
stand-ins are put in their place.

The cases:
  D, K, B, G, ...   length 32 with the caps of words.py, as lp344.py defines them (section 8.2 of ANALYSIS.md)
  gate31            length 31 with the constraints of Wu and Peng (the case gate31 of wp_lp.py): no decomposition
                    exists there by their theorem, so the program must have a certificate
  real48, real47    the lengths 48 and 47 with no cap and no label row: real decompositions exist there, so the
                    program is feasible and must have no certificate
"""
import importlib
import importlib.util
import sys
import types
from fractions import Fraction
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent


def _load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


lib = _load(HERE / 'lib344.py', 'lib344')
words = _load(HERE / 'words.py', 'words')


def load_wplp():
    for name, attrs in (('numpy', ()), ('scipy', ()), ('scipy.optimize', ('linprog',)),
                        ('scipy.sparse', ('csr_matrix',))):
        try:
            importlib.import_module(name)
        except ImportError:
            stand_in = types.ModuleType(name)
            for a in attrs:
                setattr(stand_in, a, None)
            sys.modules[name] = stand_in
    return _load(lib.R334 / 'exp/wupeng/wp_lp.py', 'wplp')


class Everything:
    def __contains__(self, item):
        return True


class Program:
    def __init__(self, case, length, caps, mult, labels, note):
        self.case, self.length, self.caps, self.mult, self.labels, self.note = case, length, caps, mult, labels, note
        self.keys, self.fixed, self.ub, self.eq = [], set(), [], []


ALL_LABEL_ROWS = ('x1', 'x2', 'x3', 'x5', 'x6', 'x7')


def case_def(case, table, wplp):
    """(length, caps, limits m1..m3, no rank-one coefficient in a rectangular slot, label rows, note)."""
    survey = table.with_survey()
    if case in ('real48', 'real47'):
        length = int(case[4:])
        return length, {w: 10 ** 9 for w in range(length + 1)}, None, False, (), 'no cap, no label row'
    if case == 'gate31':
        _, caps = wplp.rect_caps(table.wp_classes, 31, (0, 3, 1, 1), 7, 2, bootstrap=False, weights=range(7, 32))
        return 31, caps, [0, 3, 1, 1], True, (), 'the constraints of Wu and Peng at length 31'
    name, _, rows = case.partition('_')
    labels = ALL_LABEL_ROWS if not rows else tuple('x' + d for d in rows.replace('x', ''))
    opts = {'kernels': True}
    if name == 'main':
        lb = [max(table.wp[c], table.ours58[c][1] if c in table.ours58 else 0) for c in range(710)]
        _, caps, _ = words.wp_rules(table, lb, 32, (0, 6, 1, 2), 5)
        return 32, caps, [0, 6, 1, 2], True, (), 'the rules of Wu and Peng with our 58 bounds'
    if name == 'B':
        lb = list(table.ours)
    elif name == 'D':
        lb = list(table.ours)
        lb[706] = 25
    elif name == 'K':
        lb = list(table.ours)
        lb[706] = 25
        opts = {}
    elif name == 'G':
        lb = list(table.ours)
        opts['exclude'] = {5}
    elif name == 'I':
        lb = list(table.ours)
        opts['exclude'] = {5}
        opts['mult3'] = 1
    elif name == 'E':
        lb = list(survey)
        lb[706] = 25
        opts['mult3'] = 1
    else:
        raise SystemExit('unknown case ' + case)
    mult, adm = words.refined_rules(table, lb, 32, opts)
    caps = {w: max(table.zh[c][3] for c in adm[w]) for w in adm}
    return 32, caps, mult, True, labels, 'the refined rules of words.py'


def moment(wp, lp, shape, c, rank, deg, length):
    """The number of sets of `deg` coefficients of a slot whose sum has the given rank, as a linear function of
    the unknowns of that slot: ({unknown: coefficient}, constant).  shape = (a, b), c = the third dimension."""
    a, b = shape
    table = wp.rank_characters(a, b)
    co = {}
    for i in range(1, len(table)):
        for w in range(c * i, length + 1):
            num = table[i][0] * table[rank][i] * wp.binary_character(length, deg, w)
            if num:
                co[lp.var[((*sorted((a, b)), i, w),)]] = Fraction(num, 2 ** (a * b))
    return co, Fraction(table[rank][0] * comb(length, deg), 2 ** (a * b))


def program(case, wp, table, wplp):
    length, caps, mult, n1, labels, note = case_def(case, table, wplp)
    lp = wplp.build(wp, (3, 4, 4), length, caps, n1, exact=True, support=Everything())
    prog = Program(case, length, caps, mult, labels, note)
    for store, tags, rows in ((lp.ub, lp.tags_ub, prog.ub), (lp.eq, lp.tags_eq, prog.eq)):
        for tag, rhs in zip(tags, store[3]):
            rows.append((tag, {}, Fraction(rhs)))
        for r, col, val in zip(store[0], store[1], store[2]):
            assert col not in rows[r][1]
            rows[r][1][col] = Fraction(val)
    prog.fixed = set(lp.fixed0)
    # the rows from the labels, in the order of lp344.py
    if 'x1' in labels:                       # at most 15 coefficients of rank one in the square slot (S12)
        co, const = moment(wp, lp, (4, 4), 3, 1, 1, length)
        prog.ub.append((('x1',), co, 15 - const))
    if 'x2' in labels and 5 in caps:         # at most 15 rank-one tests of weight 5 in the square slot (S20)
        prog.ub.append((('x2',), {lp.var[((4, 4, 1, 5),)]: Fraction(1)}, Fraction(15, 225)))
    if 'x3' in labels:                       # no two equal coefficients in a rectangular slot (S14)
        co, const = moment(wp, lp, (3, 4), 4, 0, 2, length)
        prog.eq.append((('x3',), co, -const))
    if 'x5' in labels:                       # the pairs with a sum of rank one (S15, display (10))
        assert mult[2] == 1                  # (10) needs it: a projection of rank two occurs once, so no pair
        co, const = moment(wp, lp, (3, 4), 4, 1, 2, length)
        for r, per in ((2, Fraction(3 * (mult[1] - 1), 2)), (3, Fraction(4 if mult[3] >= 2 else 0))):
            c2, k2 = moment(wp, lp, (3, 4), 4, r, 1, length)
            for idx, val in c2.items():
                co[idx] = co.get(idx, Fraction(0)) - per * val
            const -= per * k2
        prog.ub.append((('x5',), {k: v for k, v in co.items() if v}, -const))
    if 'x6' in labels:                       # a rank-one test of a rectangular slot has weight >= 7 (S16)
        prog.fixed |= {lp.var[((3, 4, 1, w),)] for w in (4, 5, 6)}
    if 'x7' in labels:                       # a test of rank two of the square slot has weight >= 8 (S17)
        prog.fixed |= {lp.var[((4, 4, 2, w),)] for w in (6, 7)}
    prog.keys = list(lp.keys)
    prog.scale = list(lp.scale)
    return prog


def setup(wp_src, inputs):
    """(wp, table, wplp) from the folder of Wu and Peng's repository and the folder of Tomar's two tables."""
    wp = lib.load_module(Path(wp_src) / 'verify_rectangular_bootstrap.py', 'wp')
    table = lib.Table(wp, inputs, lib.Group())
    return wp, table, load_wplp()


def read_certificate(path):
    """Lines: ub|eq <row number> <multiplier as a fraction> <tag>.  Lines that start with # are comments."""
    cert = []
    for line in Path(path).read_text().splitlines():
        if line and not line.startswith('#'):
            store, idx, mult, tag = line.split(' ', 3)
            cert.append((store, int(idx), Fraction(mult), tag))
    return cert


def write_certificate(path, header, cert):
    with open(path, 'w') as f:
        for line in header:
            f.write('# ' + line + '\n')
        for store, idx, mult, tag in cert:
            f.write('%s %d %s %s\n' % (store, idx, mult, tag))
