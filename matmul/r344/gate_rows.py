#!/usr/bin/env python3
"""gate_rows.py : the rows of rows344.py (fractions) are the rows of lp344.py (floating point).

  python3 -E gate_rows.py WP_SRC TOMAR_INPUTS [CASE ...]

S28 of ANALYSIS.md comes from lp344.py, which gives its rows to HiGHS in floating point.  The certificates are
about the rows of rows344.py.  This gate builds both for a case and compares them: the unknowns with their scales,
the fixed unknowns, the rows with their tags in their order, every coefficient and every right side.  A coefficient
in fractions, rounded, must equal the coefficient in floating point up to 1e-12 of the largest coefficient of its
row.  It needs numpy and scipy because lp344.py does, so it runs with -E.
"""
import sys
from pathlib import Path

import importlib.util
HERE = Path(__file__).resolve().parent


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


rows344 = load(HERE / 'rows344.py', 'rows344')
lp344 = load(HERE / 'lp344.py', 'lp344')


def compare(case, wp, table, wplp):
    prog = rows344.program(case, wp, table, wplp)
    name, _, sel = case.partition('_')
    caps, mult, how = lp344.scenario(name, table)
    if name == 'main':
        labels = []
    else:
        labels = list(rows344.ALL_LABEL_ROWS) if not sel else ['x' + d for d in sel.replace('x', '')]
    lp, n_base = lp344.program(wp, caps, mult, labels)
    assert caps == prog.caps and list(mult) == list(prog.mult), (caps, prog.caps, mult, prog.mult)
    assert lp.keys == prog.keys and lp.scale == prog.scale
    assert set(lp.fixed0) == prog.fixed
    worst, count = 0.0, 0
    for store, tags, rows in ((lp.ub, lp.tags_ub, prog.ub), (lp.eq, lp.tags_eq, prog.eq)):
        assert len(tags) == len(rows) and all(t == row[0] for t, row in zip(tags, rows)), case
        flo = [{} for _ in tags]
        for r, col, val in zip(store[0], store[1], store[2]):
            assert col not in flo[r]
            flo[r][col] = val
        for r, (tag, coefs, rhs) in enumerate(rows):
            big = max([abs(float(v)) for v in coefs.values()] + [abs(float(rhs))]) or 1.0     # a row 0 <= 0
            for col in set(coefs) | set(flo[r]):
                worst = max(worst, abs(float(coefs.get(col, 0)) - flo[r].get(col, 0.0)) / big)
            worst = max(worst, abs(float(rhs) - store[3][r]) / big)
            count += len(coefs)
    assert worst < 1e-12, (case, worst)
    print('case %s: %d unknowns, %d fixed, %d rows <= (%d of them from the labels), %d rows =, %d coefficients: '
          'the same tags in the same order; the largest difference of a coefficient or a right side is %.1e of the '
          'largest coefficient of its row' % (case, len(prog.keys), len(prog.fixed), len(prog.ub),
                                              len(prog.ub) - n_base, len(prog.eq), count, worst))


def main():
    wp, table, wplp = rows344.setup(sys.argv[1], sys.argv[2])
    for case in sys.argv[3:] or ['D', 'K', 'B', 'main', 'D_x5x6']:
        compare(case, wp, table, wplp)
    print('GATE passed: the programs of rows344.py and of lp344.py are the same for these cases')


if __name__ == '__main__':
    main()
