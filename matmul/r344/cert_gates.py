#!/usr/bin/env python3
"""cert_gates.py : the checker of cert_check.py must reject a certificate that is changed.

  python3 -I cert_gates.py WP_SRC TOMAR_INPUTS CASE CERTIFICATE

A checker that accepts is not a gate by itself.  This script takes a certificate that cert_check.py accepts and
changes it, one row at a time:
  removed   the row is left out
  doubled   its multiplier is multiplied by 2
  halved    its multiplier is divided by 2
  negated   its multiplier changes its sign
Every changed certificate goes to the function `check` of cert_check.py as it is.  The script also computes the
verdict of each change by itself from the combined coefficients (only the unknowns of that row change), with the
test that fails first, and the two verdicts must agree for every row and every change.
Four more changes go to `check`: the multiplier of a row "norm" raised by 1 (then (a) and (b) hold and only the
right side (c) fails), a row with the tag of another row, a row that occurs twice, and a row number that does not
exist.
"""
import sys
from fractions import Fraction
from pathlib import Path

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('cert_check', str(HERE / 'cert_check.py'))
cc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cc)
rows344 = cc.rows344

CHANGES = (('removed', Fraction(0)), ('doubled', Fraction(2)), ('halved', Fraction(1, 2)), ('negated', Fraction(-1)))


def main():
    src, inputs, case, path = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    wp, table, wplp = rows344.setup(src, inputs)
    prog = rows344.program(case, wp, table, wplp)
    cert = rows344.read_certificate(path)
    ok, reason, combined, beta = cc.check(prog, cert)
    print('case %s, certificate %s with %d rows: %s' % (case, Path(path).name, len(cert), reason))
    assert ok
    stores = {'ub': prog.ub, 'eq': prog.eq}
    fixed = prog.fixed

    def fast(k, factor):
        """'' if the certificate holds when the multiplier of its row k is multiplied by the factor, else the
        test that fails first: 'a', 'b' or 'c'."""
        store, idx, mult, tag = cert[k]
        new = mult * factor
        if store == 'ub' and new < 0:
            return 'a'
        delta = new - mult
        tag_, coefs, rhs = stores[store][idx]
        if not all(col in fixed or combined[col] + delta * val >= 0 for col, val in coefs.items()):
            return 'b'
        return 'c' if beta + delta * rhs >= 0 else ''

    def slow(k, factor):
        changed = [c for n, c in enumerate(cert) if n != k]
        if factor:
            store, idx, mult, tag = cert[k]
            changed.insert(k, (store, idx, mult * factor, tag))
        ok2, reason2 = cc.check(prog, changed)[:2]
        return '' if ok2 else reason2[1]

    for name, factor in CHANGES:
        why = {'a': 0, 'b': 0, 'c': 0, '': 0}
        for k in range(len(cert)):
            verdict = slow(k, factor)
            assert verdict == fast(k, factor), (name, k, verdict, fast(k, factor))
            why[verdict] += 1
        print('one multiplier %s: the checker rejects %d of the %d changed certificates (by the test (a) %d, '
              '(b) %d, (c) %d) and accepts %d'
              % (name, len(cert) - why[''], len(cert), why['a'], why['b'], why['c'], why['']))
    print('   (a second computation of each verdict, from the combined coefficients, agrees for every row)')

    e = next(e for e, row in enumerate(prog.eq) if row[0][0] == 'norm')
    raised = [c for c in cert if (c[0], c[1]) != ('eq', e)]
    raised.append(('eq', e, dict(((c[0], c[1]), c[2]) for c in cert).get(('eq', e), Fraction(0)) + 1,
                   repr(prog.eq[e][0])))
    ok2, reason2 = cc.check(prog, raised)[:2]
    print('the multiplier of the row eq %d %s raised by 1: %s (%s)'
          % (e, prog.eq[e][0], 'accepted' if ok2 else 'rejected', reason2))
    assert not ok2 and reason2.startswith('(c)')

    s, i, m, t = cert[0]
    other = next(c for c in cert if c[0] == s and c[3] != t)
    tests = (('a row with the tag of another row', [(s, i, m, other[3])] + cert[1:]),
             ('a row that occurs twice', cert + [cert[0]]),
             ('a row number that does not exist', [(s, 10 ** 9, m, t)] + cert[1:]))
    for name, changed in tests:
        ok2, reason2 = cc.check(prog, changed)[:2]
        print('%s: %s (%s)' % (name, 'accepted' if ok2 else 'rejected', reason2))
        assert not ok2
    print('GATE passed: the checker accepts the certificate and rejects the changed ones as listed')


if __name__ == '__main__':
    main()
