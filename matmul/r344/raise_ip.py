#!/usr/bin/env python3
"""raise_ip.py : can a class of the table be raised by its caps alone?  (ANALYSIS.md, section 7.)

  python3 -E raise_ip.py WP_SRC TOMAR_INPUTS CLASS:LEVEL [CLASS:LEVEL ...]

E is the subspace of the class, L the level.  Suppose that T334 has a decomposition with exactly L terms outside E.
Each of the L terms has a label: the nonzero coset of its first factor modulo E.  By Tomar's Lemma 4.2, at most
L - lb(S) of the L terms have a first factor in S, for every subspace S above E.  If no multiset of L labels meets
these caps, then rank(T334 mod E) >= L + 1: the class is raised without a search for completions.

The script
1. finds the bound of the class of a subspace with lib344.FastClasses (an invariant made of rank counts, and the
   group where classes share a value; gate: every class representative and 400 random images get their class);
2. lists the subspaces S spanned by E and one, two or three labels, with the labels inside and the cap L - lb(S),
   and keeps the caps that are below the labels inside (a label can occur L - lb(E + label) times);
3. computes the largest number of labels that meets these caps as an integer program (HiGHS through scipy);
4. certifies that number without HiGHS: the statement "at least m labels meet the caps" as a formula in conjunctive
   normal form (the cardinality part by the sequential counter of PySAT); for m = the optimum CaDiCaL finds a
   model, which the script checks against the caps; for m = the optimum + 1 CaDiCaL proves that there is none,
   and drat-trim checks that proof.
Only the subspaces of dimension dim E + 3 and less are used, so "not excluded" says little.
It needs scipy and PySAT, so it runs with -E (see lp344.py), and the programs cadical and drat-trim.

For E = <E11> (class 706) and L = 24 the caps are also those of the 27 outer terms of a rank-one test of weight 5
of the square slot of <3,4,4> (S24), which needs 27 labels.
"""
import subprocess
import sys
import tempfile
import time
from itertools import combinations
from pathlib import Path

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('lib344', str(HERE / 'lib344.py'))
lib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)


def problem(table, fast, lb, level, e_basis):
    """The labels that a term can have (the least matrix of each nonzero coset of E), their multiplicities, and the
    caps (labels inside, cap) of the subspaces spanned by E and two or three labels that are below the labels
    inside."""
    e = lib.span(e_basis)
    k = len(e_basis)
    reps = sorted({min(m ^ x for x in e) for m in range(512)} - {0})
    assert len(reps) == 512 // len(e) - 1
    allow = {}
    for m in reps:
        cap = level - fast.bound(tuple(lib.span(e_basis + [m])), lb)
        if cap > 0:
            allow[m] = cap
    lab = sorted(allow)
    index = {m: j for j, m in enumerate(lab)}
    ub = [allow[m] for m in lab]
    spaces = {}
    for r in (2, 3):
        for combo in combinations(lab, r):
            if lib.dimension(e_basis + list(combo)) != k + r:
                continue
            el = tuple(lib.span(e_basis + list(combo)))
            if el not in spaces:
                bound = fast.bound(el, lb)
                els = set(el)
                inside = tuple(sorted(index[m] for m in lab if m in els))
                spaces[el] = (k + r, bound, inside, level - bound)
    cons, stats = [], {}
    for el, (dim, bound, inside, cap) in spaces.items():
        st = stats.setdefault(dim, [0, 0, {}])
        st[0] += 1
        if cap < sum(ub[j] for j in inside):
            cons.append((inside, max(cap, 0)))
            st[1] += 1
            st[2][(bound, len(inside))] = st[2].get((bound, len(inside)), 0) + 1
    return lab, ub, cons, stats


def highs_max(nlab, cons, ub):
    import numpy as np
    from scipy.optimize import milp, linprog, LinearConstraint, Bounds
    a = np.zeros((len(cons), nlab))
    b = np.zeros(len(cons))
    for r, (mask, cap) in enumerate(cons):
        for j in mask:
            a[r, j] = 1
        b[r] = cap
    res = milp(-np.ones(nlab), constraints=LinearConstraint(a, -np.inf, b), integrality=np.ones(nlab),
               bounds=Bounds(np.zeros(nlab), np.array(ub, dtype=float)))
    assert res.status == 0, res.message
    x = [int(round(v)) for v in res.x]
    assert all(sum(x[j] for j in mask) <= cap for mask, cap in cons) and all(0 <= x[j] <= ub[j] for j in range(nlab))
    rel = linprog(-np.ones(nlab), A_ub=a, b_ub=b, bounds=[(0, u) for u in ub], method='highs')
    return sum(x), x, -rel.fun


def cnf_at_least(nlab, cons, ub, m):
    """Clauses for: x[j] in 0..ub[j], every cap holds, and the sum of x is at least m.
    The variable of the copy t of the label j is var[j][t]; copy t + 1 implies copy t."""
    from pysat.card import CardEnc, EncType
    var, top = [], 0
    for j in range(nlab):
        var.append(list(range(top + 1, top + 1 + ub[j])))
        top += ub[j]
    clauses = []
    for j in range(nlab):
        for t in range(1, ub[j]):
            clauses.append([-var[j][t], var[j][t - 1]])
    for mask, cap in cons:
        lits = [v for j in mask for v in var[j]]
        for sub in combinations(lits, cap + 1):
            clauses.append([-v for v in sub])
    enc = CardEnc.atleast(lits=[v for vs in var for v in vs], bound=m, top_id=top, encoding=EncType.seqcounter)
    clauses += enc.clauses
    return var, max(top, enc.nv), clauses


def sat_run(nlab, cons, ub, m, tmp, tag):
    """(status, model or None, verdict of drat-trim or None, sizes) for 'at least m labels meet the caps'."""
    var, nv, clauses = cnf_at_least(nlab, cons, ub, m)
    cnf, proof = Path(tmp) / ('%s_%d.cnf' % (tag, m)), Path(tmp) / ('%s_%d.drat' % (tag, m))
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(clauses)))
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    out = subprocess.run(['cadical', '--no-binary', '-q', str(cnf), str(proof)], capture_output=True, text=True,
                         timeout=900)
    if out.returncode == 10:
        model = set()
        for line in out.stdout.splitlines():
            if line.startswith('v '):
                model |= {int(t) for t in line.split()[1:] if int(t) > 0}
        x = [sum(1 for v in var[j] if v in model) for j in range(nlab)]
        assert sum(x) >= m and all(sum(x[j] for j in mask) <= cap for mask, cap in cons)
        return 'SAT', x, None, (nv, len(clauses), 0)
    assert out.returncode == 20, (out.returncode, out.stdout[-300:])
    chk = subprocess.run(['drat-trim', str(cnf), str(proof)], capture_output=True, text=True, timeout=900)
    verdict = [line for line in chk.stdout.splitlines() if line.startswith('s ')]
    return 'UNSAT', None, verdict[-1] if verdict else 'no verdict', (nv, len(clauses), proof.stat().st_size)


def main():
    src, inputs = Path(sys.argv[1]), Path(sys.argv[2])
    jobs = [tuple(int(x) for x in a.split(':')) for a in sys.argv[3:]]
    t0 = time.time()
    wp = lib.load_module(src / 'verify_rectangular_bootstrap.py', 'wp')
    table = lib.Table(wp, inputs, lib.Group())
    fast = lib.FastClasses(table)
    nval = fast.gate()
    print('GATE: the invariant has %d values on the 710 classes; with the group for the classes that share a value, '
          'every representative and 400 random images of representatives get their class (%.0f s)'
          % (nval, time.time() - t0))
    ub_known = lib.upper_bounds()
    cautious = list(table.ours)
    cautious[689] = cautious[690] = 22
    tomar = list(table.wp)
    tiers = (('ours', 'our bounds (689 and 690 at 23)', table.ours),
             ('c22', 'our bounds with the classes 689 and 690 at 22 (as Wu and Peng read them)', cautious),
             ('tomar', 'the bounds as Wu and Peng read them from Tomar\'s table alone', tomar),
             ('survey', 'the survey bounds (not verified)', table.with_survey()))
    with tempfile.TemporaryDirectory() as tmp:
        for c, level in jobs:
            for tag, name, lb in tiers:
                print()
                u = ub_known.get(c)
                print('=== class %d (dimension %d, basis %s), level %d, with %s; its bound there is %d%s'
                      % (c, table.dim[c], table.basis[c], level, name, lb[c],
                         ', a decomposition with %d terms is known' % u[0] if u else ''))
                lab, ub, cons, stats = problem(table, fast, lb, level, table.basis[c])
                print('labels that a term can have: %d, with multiplicities %d; %d are needed' % (len(lab), sum(ub), level))
                for dim in sorted(stats):
                    st = stats[dim]
                    print('subspaces of dimension %d above E spanned by such labels: %d, of them with a cap below the '
                          'labels inside: %d' % (dim, st[0], st[1]))
                    print('   (bound of the class, labels inside): number  %s' % sorted(st[2].items()))
                if sum(ub) < level:
                    print('RESULT: fewer labels than terms: EXCLUDED, so the class %d has the bound %d' % (c, level + 1))
                    continue
                best, x, relaxed = highs_max(len(lab), cons, ub)
                print('the most labels that meet these %d caps: %d (HiGHS, integers); the linear relaxation gives %.2f'
                      % (len(cons), best, relaxed))
                print('   one choice of %d: %s' % (best, [(lab[j], x[j]) for j in range(len(lab)) if x[j]]))
                if best >= level + 8:
                    print('RESULT: not excluded by these caps (no certificate made)')
                    continue
                s1 = sat_run(len(lab), cons, ub, best, tmp, '%s_%d' % (tag, c))
                s2 = sat_run(len(lab), cons, ub, best + 1, tmp, '%s_%d' % (tag, c))
                print('   "at least %d": %s (CaDiCaL; the model meets every cap); formula: %d variables, %d clauses'
                      % (best, s1[0], *s1[3][:2]))
                print('   "at least %d": %s (CaDiCaL); drat-trim on its proof (%d bytes): %s'
                      % (best + 1, s2[0], s2[3][2], s2[2]))
                certified = s1[0] == 'SAT' and s2[0] == 'UNSAT' and s2[2] == 's VERIFIED'
                print('RESULT: at most %d labels meet the caps%s; %d are needed: %s'
                      % (best, ' (certified)' if certified else ' (NOT certified)', level,
                         'EXCLUDED, so the class %d has the bound %d' % (c, level + 1) if best < level
                         else 'not excluded by these caps'))
                if c == 706 and level == 24:
                    print('   a rank-one test of weight 5 of the square slot of <3,4,4> needs 27 labels: %s'
                          % ('EXCLUDED' if best < 27 else 'not excluded'))
    print('%.0f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
