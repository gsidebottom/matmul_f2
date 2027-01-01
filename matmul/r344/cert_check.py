#!/usr/bin/env python3
"""cert_check.py : the check of a certificate that a linear program of ANALYSIS.md has no feasible point.

  python3 -I cert_check.py WP_SRC TOMAR_INPUTS CASE CERTIFICATE

The program (rows344.py builds it, every coefficient a fraction):
    sum_j A[r][j] x[j] <= b[r]   for the rows r of "ub",
    sum_j E[e][j] x[j]  = g[e]   for the rows e of "eq",
    x[j] >= 0 for every unknown j, and x[j] = 0 for the unknowns j of "fixed".
A certificate gives a multiplier y[r] for some rows of ub and z[e] for some rows of eq.  The check:
    (a) y[r] >= 0 for every row r of ub that it uses;
    (b) R[j] = sum_r y[r] A[r][j] + sum_e z[e] E[e][j] >= 0 for every unknown j that is not fixed;
    (c) beta = sum_r y[r] b[r] + sum_e z[e] g[e] < 0.
Why this proves that no feasible point exists: for a feasible x the sum of R[j] x[j] over all j is at most beta,
by (a) and the rows.  It is at least 0, by (b), x >= 0 and x = 0 on the fixed unknowns.  And beta < 0 by (c).

Only the standard library and fractions are used, and no solver.  The exit status is 0 if the certificate holds.
The output also lists what the certificate uses: the rows by kind, and the fixed unknowns j with R[j] < 0.
Those are the excluded weights that the certificate needs.
"""
import sys
from fractions import Fraction
from pathlib import Path

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('rows344', str(HERE / 'rows344.py'))
rows344 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rows344)


def check(prog, cert):
    """cert: a list of (store, row number, multiplier, tag).  Returns (holds, reason, R, beta)."""
    combined, beta, seen = {}, Fraction(0), set()
    for store, idx, mult, tag in cert:
        if (store, idx) in seen:
            return False, 'the row %s %d occurs twice' % (store, idx), None, None
        seen.add((store, idx))
        rows = {'ub': prog.ub, 'eq': prog.eq}[store]
        if not 0 <= idx < len(rows) or repr(rows[idx][0]) != tag:
            return False, 'the row %s %d is not the row %s' % (store, idx, tag), None, None
        if store == 'ub' and mult < 0:
            return False, '(a) fails: a negative multiplier at the row ub %d %s' % (idx, tag), None, None
        for col, val in rows[idx][1].items():
            combined[col] = combined.get(col, 0) + mult * val
        beta += mult * rows[idx][2]
    bad = [j for j, v in combined.items() if v < 0 and j not in prog.fixed]
    if bad:
        j = min(bad, key=lambda j: combined[j])
        return False, ('(b) fails at %d unknowns; the least coefficient is %.3e at %s'
                       % (len(bad), float(combined[j]), prog.keys[j])), combined, beta
    if beta >= 0:
        return False, '(c) fails: the right side is %.3e' % float(beta), combined, beta
    return True, 'holds', combined, beta


def usage(prog, cert, combined):
    kinds = {}
    for store, idx, mult, tag in cert:
        kind = {'ub': prog.ub, 'eq': prog.eq}[store][idx][0][0]
        kinds[kind] = kinds.get(kind, 0) + 1
    needed = sorted(prog.keys[j] for j in prog.fixed if combined.get(j, 0) < 0)
    return kinds, needed


def main():
    src, inputs, case, path = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    wp, table, wplp = rows344.setup(src, inputs)
    prog = rows344.program(case, wp, table, wplp)
    cert = rows344.read_certificate(path)
    print('case %s (%s): length %d; %d unknowns, %d of them fixed to 0; %d rows <=, %d rows ='
          % (case, prog.note, prog.length, len(prog.keys), len(prog.fixed), len(prog.ub), len(prog.eq)))
    print('certificate %s: %d rows' % (Path(path).name, len(cert)))
    ok, reason, combined, beta = check(prog, cert)
    if not ok:
        print('RESULT: the certificate is REJECTED: %s' % reason)
        sys.exit(1)
    kinds, needed = usage(prog, cert, combined)
    digits = max(len(str(m.numerator)) + len(str(m.denominator)) for _, _, m, _ in cert)
    print('(a) every multiplier of a row <= is >= 0')
    print('(b) the combined coefficient is >= 0 on each of the %d unknowns that are not fixed (%d of them occur, '
          '%d with the coefficient 0)' % (len(prog.keys) - len(prog.fixed),
                                           sum(1 for j in combined if j not in prog.fixed),
                                           sum(1 for j, v in combined.items() if j not in prog.fixed and v == 0)))
    print('(c) the combined right side is %s, about %.6e, which is < 0'
          % (beta if len(str(beta)) < 60 else 'a fraction', float(beta)))
    print('the multipliers are fractions of at most %d digits (numerator and denominator together)' % digits)
    print('rows that the certificate uses, by kind: %s' % dict(sorted(kinds.items())))
    print('fixed unknowns with a negative combined coefficient (the exclusions that the certificate needs): %d'
          % len(needed))
    by = {}
    for key in needed:
        by.setdefault(key[0][:3], []).append(key[0][3])
    for (a, b, i), ws in sorted(by.items()):
        print('   tests of rank %d of the %dx%d slot: the weights %s' % (i, a, b, ws))
    print('RESULT: the certificate HOLDS: the program of case %s has no feasible point' % case)


if __name__ == '__main__':
    main()
