#!/usr/bin/env python3
"""cert_rows_compare.py : compare, row by row and in fractions, the program that cert_recheck.py builds with the
program of ../rows344.py (the rows of the main session's wp_lp.py and of Wu and Peng's character functions), for
the cases D and K.  Equal programs mean that two implementations agree on every row, and that the gates of the
folder above on real decompositions also speak of the rows of cert_recheck.py.

  python3 -I cert_rows_compare.py WP_SRC TOMAR_INPUTS
"""
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


mine = load(HERE / 'cert_recheck.py', 'mine')
rows344 = load(HERE.parent / 'rows344.py', 'rows344')
wp, table, wplp = rows344.setup(sys.argv[1], sys.argv[2])
bad = 0
for case, caps_text, limits in (('D', '11:6,13:4,14:1,15:1,16:1,17:1,18-32:0', (3, 1, 2)),
                                ('K', '9:0,11:6,13:4,14:1,15:1,16:1,17:1,18:1,19-32:0', (3, 1, 2))):
    prog = rows344.program(case, wp, table, wplp)
    my = mine.build(32, mine.parse_caps(caps_text), limits, True, True)
    same_inputs = prog.caps == mine.parse_caps(caps_text) and list(prog.mult[1:]) == list(limits)
    diff = 0
    for name, theirs, ours in (('ub', prog.ub, my.ub), ('eq', prog.eq, my.eq)):
        if len(theirs) != len(ours):
            diff += abs(len(theirs) - len(ours))
            continue
        for (tag, co, rhs), (tag2, co2, rhs2) in zip(theirs, ours):
            if tag != tag2 or rhs != rhs2 or {prog.keys[j]: v for j, v in co.items() if v} != co2:
                diff += 1
    fixed_equal = {prog.keys[j] for j in prog.fixed} == my.fixed
    print('case %s: caps and limits equal: %s; %d rows <= and %d rows = compared (tag, every coefficient, right '
          'side): %d differ; fixed unknowns equal: %s (%d)'
          % (case, same_inputs, len(prog.ub), len(prog.eq), diff, fixed_equal, len(my.fixed)))
    bad += diff + (not fixed_equal) + (not same_inputs)
print('RESULT: the two programs are %s' % ('EQUAL' if bad == 0 else 'DIFFERENT'))
sys.exit(1 if bad else 0)
