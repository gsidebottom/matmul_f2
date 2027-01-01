#!/usr/bin/env python3
"""cert_lean.py : a certificate for a case that uses as few parts of the program as the script can find.

  python3 -E cert_lean.py WP_SRC TOMAR_INPUTS CASE OUT_CERTIFICATE [--time SECONDS] [--floor T] [--budget SECONDS]

cert_find.py writes a certificate with the rows that HiGHS happened to use.  The step after the certificate is a
written proof of each kind of row, and of each excluded weight, that the certificate uses.  So a certificate that
uses fewer of them makes that step smaller.  A part of the program is
  - the rows of one kind (never "norm" and "mass": the repair of cert_find.py uses them), or
  - one fixed unknown, which is one excluded weight: the script gives it back to the program as a free unknown.
The script asks HiGHS two things, in floating point:
  1. each part alone: is the program still not feasible without it?  If it becomes feasible, every certificate
     needs the part.
  2. the parts that can go alone, one after another in the order of the list: a part stays out if the program is
     still not feasible without all the parts that are out (least common violation above --floor, default 1e-6).
Then it makes the certificate of what is left, with the steps of cert_find.py.  That file is a certificate of the
whole case: it uses rows of the case only, and its combined coefficient is >= 0 on every unknown, also on the
ones that the script freed.  cert_check.py checks it against the case as any other certificate and lists what it
uses.  The answers of the two questions are in floating point and are a guide only; the order of the list decides
which parts stay, so the result is one small set and not the smallest.
It needs numpy and scipy (HiGHS), so it runs with -E.
"""
import sys
import time
from pathlib import Path

import numpy as np

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('cert_find', str(HERE / 'cert_find.py'))
cf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cf)
rows344 = cf.rows344

KIND_ORDER = ('x1', 'x2', 'x3', 'flat', 'x5', 'n1', 'n0', 'cap', 'dims', 'pos1', 'pos2')


def main():
    src, inputs, case, out = sys.argv[1], sys.argv[2], sys.argv[3], Path(sys.argv[4])
    tlimit = float(sys.argv[sys.argv.index('--time') + 1]) if '--time' in sys.argv else 300.0
    floor = float(sys.argv[sys.argv.index('--floor') + 1]) if '--floor' in sys.argv else 1e-6
    budget = float(sys.argv[sys.argv.index('--budget') + 1]) if '--budget' in sys.argv else 900.0
    t0 = time.time()
    wp, table, wplp = rows344.setup(src, inputs)
    prog = rows344.program(case, wp, table, wplp)
    fp = cf.float_program(prog)
    n = len(prog.keys)
    print('case %s (%s): length %d; %d unknowns, %d of them fixed to 0; %d rows <=, %d rows ='
          % (case, prog.note, prog.length, n, len(prog.fixed), len(prog.ub), len(prog.eq)))
    kinds = {}
    for store, rows in (('ub', prog.ub), ('eq', prog.eq)):
        for r, row in enumerate(rows):
            kinds.setdefault(row[0][0], {'ub': [], 'eq': []})[store].append(r)
    print('rows by kind: %s' % {k: len(v['ub']) + len(v['eq']) for k, v in sorted(kinds.items())})
    # the fixed unknowns: the rank-two tests of the square slot first, then the rank-one tests of the square slot
    # from the heavy weights down, then the rank-one tests of a rectangular slot
    fixed_order = sorted(prog.fixed, key=lambda j: (prog.keys[j][0][:3] != (4, 4, 2), prog.keys[j][0][:3] != (4, 4, 1),
                                                    -prog.keys[j][0][3]))
    parts = [('kind', k) for k in KIND_ORDER if k in kinds] + [('fixed', j) for j in fixed_order]

    def name(part):
        return 'the rows %s' % part[1] if part[0] == 'kind' else 'the exclusion of %s' % (prog.keys[part[1]][0],)

    def violation(out_parts):
        """The least common violation without these parts, and the multipliers; None if HiGHS gives no answer."""
        gone = {p[1] for p in out_parts if p[0] == 'kind'}
        freed = {p[1] for p in out_parts if p[0] == 'fixed'}
        keep_ub = np.array(sorted(r for k, v in kinds.items() if k not in gone for r in v['ub']))
        keep_eq = np.array(sorted(r for k, v in kinds.items() if k not in gone for r in v['eq']))
        res, secs, y, z = cf.solve(prog, fp, tlimit, 'highs', fixed=prog.fixed - freed, keep_ub=keep_ub,
                                   keep_eq=keep_eq)
        if res.status != 0:
            return None, y, z, secs
        return float(res.x[n]), y, z, secs

    t_all, y, z, secs = violation([])
    print('the whole program: least common violation %.6e (%.0f s)' % (t_all, secs))
    if t_all is None or t_all <= floor:
        print('RESULT: the whole program is not above the floor: no certificate')
        sys.exit(3)
    print('1. each part alone (floating point):')
    alone = {}
    for part in parts:
        t, _, _, secs = violation([part])
        alone[part] = t
        if t is None:
            verdict = 'no answer from HiGHS: the part stays'
        elif t <= 1e-7:
            verdict = 'FEASIBLE: every certificate needs this part'
        elif t <= floor:
            verdict = 'not feasible, violation %.3e, below the floor: the part stays' % t
        else:
            verdict = 'still not feasible, violation %.3e' % t
        print('   without %s: %s (%.0f s)' % (name(part), verdict, secs))
    print('2. one after another:')
    gone = []
    for part in parts:
        if alone[part] is None or alone[part] <= floor:
            continue
        if time.time() - t0 > budget:
            print('   the time budget of %.0f s is used up: the other parts stay' % budget)
            break
        t, y2, z2, secs = violation(gone + [part])
        if t is not None and t > floor:
            gone.append(part)
            y, z = y2, z2
            print('   %s: out, violation now %.3e (%.0f s)' % (name(part), t, secs))
        else:
            print('   %s: stays (%s) (%.0f s)' % (name(part), 'no answer' if t is None else 'violation %.3e' % t, secs))
    freed = {p[1] for p in gone if p[0] == 'fixed'}
    print('parts that are out: %s' % ([name(p) for p in gone] or 'none'))
    cert = cf.rounded(prog, fp, y, z, fixed=prog.fixed - freed)
    neg = cert.negative()
    print('exact, before the repair: %d rows; right side %.6e; %d unknowns with a negative combined coefficient, '
          'the least %.3e' % (len(cert.mult), float(cert.beta), len(neg),
                              float(min((cert.R[j] for j in neg), default=0))))
    count, largest = cf.repair(cert)
    print('exact repair: %d raises, the largest %.3e; right side now %.6e' % (count, float(largest), float(cert.beta)))
    if cert.beta >= 0:
        print('RESULT: the repair did not keep the right side negative: NO certificate written')
        sys.exit(4)
    removed = cf.prune(cert)
    print('pruning: %d rows removed, %d rows left; right side %.6e' % (removed, len(cert.mult), float(cert.beta)))
    assert not cert.negative() and cert.beta < 0 and all(m >= 0 for (s, i), m in cert.mult.items() if s == 'ub')
    used = {prog.ub[i][0][0] if s == 'ub' else prog.eq[i][0][0] for s, i in cert.mult}
    assert not used & {p[1] for p in gone if p[0] == 'kind'}
    header = ['certificate that the program of case %s has no feasible point (ANALYSIS.md, section 8.4)' % case,
              'made by cert_lean.py from multipliers of HiGHS, with these parts of the program left out:']
    header += ['   ' + name(p) for p in gone]
    header += ['the check is cert_check.py', 'lines: ub|eq  row number  multiplier  tag of the row']
    rows344.write_certificate(out, header, cert.lines())
    print('wrote %s: %d rows, %d bytes; %.0f s in all' % (out.name, len(cert.mult), out.stat().st_size, time.time() - t0))
    print('RESULT: a certificate is written; cert_check.py decides whether it holds')


if __name__ == '__main__':
    main()
