#!/usr/bin/env python3
"""Test of Wu and Peng's double counting (their verify_rectangular_bootstrap.py, read as a module) with the class
bounds of our <3,3,4> route in the place of Tomar's table.

  python3 -I test_ours.py WP_SRC_DIR TOMAR_INPUT_DIR ROUTE_TXT WP_MOD_PY

WP_SRC_DIR       the unpacked repository of Wu and Peng (their verifier and their witness file, unchanged)
TOMAR_INPUT_DIR  seeded334.tsv and table_v2.tsv of Tomar's archive (the pinned files; their verifier checks the hashes)
ROUTE_TXT        route.txt of the verified run (runs/route/make_route.sh): its raise steps give our bounds
WP_MOD_PY        a copy of their verifier in which the projected multiplicities of the <3,4,4> witness check are a
                 variable (made by mk_mod.py)

Nothing here is a proof.  It computes what their counting gives when the bounds change, and whether their rational
witnesses (feasible points of their relaxation, which show that it cannot exclude a length) still pass their checks.
"""
import importlib.util
import json
import re
import sys
import traceback
from fractions import Fraction
from pathlib import Path


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def our_bounds(route):
    """class -> bound after the route: a raise at L gives L + 1, 'tr d c' gives d the bound of c."""
    b = {}
    for line in Path(route).read_text().splitlines():
        f = line.split()
        if not f or f[0].startswith('#'):
            continue
        if f[0] == 'raise':
            level = int(re.search(r'_L(\d+)\.txt$', f[2]).group(1))
            b[int(f[1])] = max(b.get(int(f[1]), 0), level + 1)
        elif f[0] == 'tr':
            b[int(f[1])] = b[int(f[2])]
        else:
            assert f[0] in ('lift', 'lastfine'), f
    b[709] = 28          # the whole tensor: the result of the route
    return b


def rect_caps(classes, length, mult, minimum, which, bootstrap=True, weights=None):
    """<3,4,4> at the given length: for every weight w of a rank-one test of the square slot that the class filter
    allows, the largest number of full-rank disjoint partners in one rectangular slot.  mult[j]: how many terms can
    have one given projected coefficient of rank j.  which: 2 = their base bounds, 3 = the strong bounds."""
    while True:
        caps = {}
        for w in (weights or range(minimum, length + 1)):
            p = 1 if w < 2 * minimum else min(4, w // 3)
            good = []
            for cl in classes:
                wh, zh = cl[0], cl[1]
                d = sum(zh).bit_length() - 1
                if (cl[which] <= length - w - 4 + p and d >= 12 - w
                        and w <= sum(mult[j] * wh[j] for j in range(4))):
                    good.append((d, zh[3]))
            largest = max((d for d, _ in good), default=-100)
            keep = [n for d, n in good if d + largest >= 21 - w]
            if keep:
                caps[w] = max(keep)
        if not bootstrap or not caps or min(caps) == minimum:
            return minimum, caps
        minimum = min(caps)


def coefficient_counts(wp, case):
    """For the three slots of a witness: the shape and the numbers of coefficients of each rank (the quantity
    column_counts of their check_witness, a linear function of the histogram of one slot)."""
    a0, b0, c0 = case['format']
    length, scale = case['length'], int(case['denominator'])
    values = {tuple(sorted(tuple(s) for s in rec[:-1])): int(rec[-1]) for rec in case['entries']}
    out = []
    for a, b, c in ((a0, b0, c0), (b0, c0, a0), (c0, a0, b0)):
        table = wp.rank_characters(a, b)
        counts = []
        for i in range(len(table)):
            for w in ([0] if i == 0 else range(c * i, length + 1)):
                mass = values.get(((*sorted((a, b)), i, w),), 0)
                if mass:
                    counts.append((i, w, table[i][0] * mass))
        out.append(((a, b), [Fraction(sum(n * row[i] * (length - 2 * w) for i, w, n in counts), scale * (1 << (a * b)))
                             for row in table]))
    return out


def main():
    src, inputs, route, modpath = (Path(a) for a in sys.argv[1:5])
    wp = load(src / 'verify_rectangular_bootstrap.py', 'wp')
    wpm = load(modpath, 'wpm')
    classes = wp.load_classes(inputs)                  # (wh, zh, base, strong), the index is the class
    ours = our_bounds(route)
    dim = [9 - (sum(c[1]).bit_length() - 1) for c in classes]
    raised = {c: b for c, b in ours.items() if b > classes[c][3]}
    print('our bounds: %d classes in the route, %d above their strong bound' % (len(ours), len(raised)))
    by_dim = {}
    for c, b in sorted(raised.items()):
        by_dim.setdefault(dim[c], []).append('%d:%d>%d' % (c, classes[c][3], b))
    for d in sorted(by_dim):
        print('  dim %d (%d): %s' % (d, len(by_dim[d]), ' '.join(by_dim[d])))
    notup = {c: (classes[c][3], b) for c, b in ours.items() if b <= classes[c][3]}
    print('  in the route but not above their strong bound:', notup)
    cl_ours = [(wh, zh, max(base, ours.get(i, 0)), max(strong, ours.get(i, 0)))
               for i, (wh, zh, base, strong) in enumerate(classes)]

    print()
    print('=== <3,4,4>: the count of pairs (full-rank test of a rectangular slot, rank-one test of the square slot)')
    size, act = wp.activation_totals(3, 4, 3)
    print('full-rank 4x3 tests: %d; tests that a coefficient of rank 0..3 activates: %s' % (size, act))
    m, caps = rect_caps(classes, 31, (0, 3, 1, 1), 7, 2, bootstrap=False, weights=range(7, 20))
    print('control, length 31, their base bounds, multiplicities 0,3,1,1, minimum weight 7 (their Table 1):', caps)
    assert caps == {9: 0, 13: 0, 14: 4, 15: 4, 16: 1, 17: 1, 18: 1, 19: 1}, caps
    assert wp.rectangular_check(classes) == 4
    print('   lower %d, upper %d' % (16 * size - 31 * max(act[2:]), 225 * max(caps.values())))

    def rect_report(label, cls, length, mult, start):
        m, caps = rect_caps(cls, length, mult, start, 3)
        live = {w: n for w, n in caps.items() if w <= length - 12}       # a full-rank partner needs 12 terms outside
        up = 225 * max(live.values()) if live else 0
        lo_all3 = 16 * size - length * act[3]
        print('%s: length %d, multiplicities %s: minimum weight %s' % (label, length, mult, m))
        print('   caps by weight (weights up to %d can have a full-rank partner): %s' % (length - 12, caps))
        print('   upper count %d; lower count %d + 16 for each coefficient of rank 2 (at most %d)'
              % (up, lo_all3, lo_all3 + 16 * length))
        if not caps:
            print('   NO WEIGHT IS POSSIBLE: a contradiction')
        return m, caps, up, lo_all3

    rect_report("Tomar's table", classes, 31, (0, 3, 1, 1), 7)
    rect_report('our bounds   ', cl_ours, 31, (0, 3, 1, 1), 7)
    rect_report("Tomar's table", classes, 32, (1, 6, 2, 2), 5)
    for mult in ((0, 6, 1, 2), (0, 5, 1, 2), (0, 4, 1, 1)):
        rect_report('our bounds   ', cl_ours, 32, mult, 5)

    print()
    print('=== <4,4,4>: the count of pairs (rank-three test, rank-one test), divided by 3')
    size4, act4 = wp.activation_totals(4, 4, 3)
    print('rank-three 4x4 tests: %d; tests that a coefficient of rank 0..4 activates: %s' % (size4, act4))
    st, b = wp.square_counts(classes, 38, 6)
    assert st == [6, 12] and max(b.values()) == 15
    print('control, length 38, minimum weight 6: stages %s, largest cap %d: lower %d, upper %d'
          % (st, max(b.values()), 20 * size4 - 38 * max(act4), 2 * 225 * max(b.values())))
    for label, cls in (("Tomar's table", classes), ('our bounds   ', cl_ours)):
        for length, start in ((38, 6), (39, 4), (39, 6)):
            try:
                st, b = wp.square_counts(cls, length, start)
            except ValueError as e:                    # min() of an empty result: no weight is possible
                print('%s: length %d, start %d: NO WEIGHT IS POSSIBLE (%s)' % (label, length, start, e))
                continue
            lo = 20 * size4 - length * max(act4)
            worst = max(b.values())
            print('%s: length %d, start %d: stages %s; largest cap %d at weights %s; lower %d, upper %d: %s'
                  % (label, length, start, st, worst, [w for w in b if b[w] == worst], lo, 2 * 225 * worst,
                     'CONTRADICTION' if lo > 2 * 225 * worst else 'no contradiction'))
            print('   caps by weight:', b)

    print()
    print('=== their rational witnesses of the relaxation, checked against the constraints with our bounds')
    cases = json.loads((src / 'disjoint-relaxation-witnesses.json').read_text())

    def check(label, mod, cls, mult, case):
        mod.RECT_MULT = mult
        try:
            mod.check_witness(case, cls)
            return 'FEASIBLE'
        except (AssertionError, KeyError, ValueError) as e:
            tb = traceback.extract_tb(e.__traceback__)
            where = [t for t in tb if t.filename.endswith(Path(mod.__file__).name)][-1]
            return 'NOT feasible (%s at line %d: %s)' % (type(e).__name__, where.lineno, where.line[:90])

    for case in cases:
        fmt, length, model = tuple(case['format']), case['length'], case['model']
        print('witness %s length %d model %s:' % (fmt, length, model))
        print('   control (their table, multiplicities 1,6,2,2):', check('c', wpm, classes, (1, 6, 2, 2), case))
        if fmt == (3, 4, 4):
            for mult in ((1, 6, 2, 2), (0, 6, 1, 2), (0, 5, 1, 2), (0, 4, 1, 1)):
                print('   our bounds, multiplicities %s: %s' % (mult, check('o', wpm, cl_ours, mult, case)))
        else:
            print('   our bounds:', check('o', wpm, cl_ours, (1, 6, 2, 2), case))
        cc = coefficient_counts(wp, case)
        print('   coefficients by rank (0, 1, 2, ..) in its slots: '
              + '; '.join('%dx%d: %s' % (s[0], s[1], ' '.join('%.4f' % float(x) for x in n)) for s, n in cc))
        if fmt == (3, 4, 4) and length == 32:
            # Step 1 of their proof of 32, at length 32: a rectangular coefficient of rank one and four pivots beside
            # it leave 32 - 5 = 27 terms for <3,3,4>.  With the bound 28 that is a contradiction, so a decomposition
            # of length 32 has no rectangular coefficient of rank one.  Their checks do not contain this constraint
            # (with the bound 27 it does not hold).
            worst = max(n[1] for s, n in cc if s != (4, 4))
            print('   A CONSTRAINT THAT THE BOUND 28 ADDS AND THEIR CHECKS DO NOT CONTAIN: no rectangular coefficient of'
                  ' rank one at length 32; this witness has %.4f of them in a rectangular slot: %s'
                  % (float(worst), 'it satisfies the constraint' if worst == 0 else 'IT DOES NOT SATISFY IT'))


if __name__ == '__main__':
    main()
