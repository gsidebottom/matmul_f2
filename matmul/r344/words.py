#!/usr/bin/env python3
"""words.py : which weights can a rank-one test of the square slot of <3,4,4> have in a decomposition of length n,
and which classes can the two spans of its projected active labels have (ANALYSIS.md, section 5.3, S18 to S22).

  python3 -I words.py WP_SRC TOMAR_INPUTS

A rank-one test Y0 = p q^T of the 4x4 slot has a support I of w terms.  W is the span of the first factors of
those terms, projected along p to 3x3 matrices, and k = dim W; W' and k' are the same for the third factors and q.
The rules (S18 to S21 of ANALYSIS.md give the proofs):

  (span)       k <= w - 3
  (Sylvester)  k + k' <= w - 3
  (class)      lb(W) <= n - w - 4 + e, where e >= 1 is the dimension of the tests p x^T with support in I
  (points)     w <= the sum over the nonzero matrices D of W of mult(D), the largest number of terms with the
               projected first factor D
  (kernels)    when the matrices of the annihilator of W have a common kernel: the same inequality with all tests
               of the two kernels (the rule of the proof of S21)

Two sets of rules:
  "wp"       the rules of Wu and Peng's verifier: e = 1 below twice the least weight and min(4, w // 3) from there,
             and fixed limits mult for the ranks 0 to 3.  Gates: their Table 1 at length 31, and the caps of the main
             session's test at length 32.
  "refined"  e from the weights that are possible (a test space of dimension e on I is a binary code with the
             all-ones word whose words have possible weights, at most one of them the weight 5), mult from the bounds
             of the point classes, and the rule (kernels).
"""
import sys
from pathlib import Path

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('lib344', str(HERE / 'lib344.py'))
lib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)


# ---------------------------------------------------------------------------------------------------------------
# the rules of Wu and Peng's verifier (as in rect_caps of matmul/r334/exp/wupeng/test_ours.py)
# ---------------------------------------------------------------------------------------------------------------
def wp_rules(table, lb, length, mult, minimum, bootstrap=True, weights=None):
    while True:
        caps, adm = {}, {}
        for w in (weights or range(minimum, length + 1)):
            p = 1 if w < 2 * minimum else min(4, w // 3)
            good = [c for c in range(710)
                    if lb[c] <= length - w - 4 + p and table.dim[c] <= w - 3
                    and w <= sum(mult[j] * table.wh[c][j] for j in range(4))]
            if not good:
                continue
            kmin = min(table.dim[c] for c in good)
            keep = [c for c in good if table.dim[c] + kmin <= w - 3]
            if keep:
                caps[w] = max(table.zh[c][3] for c in keep)
                adm[w] = keep
        if not bootstrap or not caps or min(caps) == minimum:
            return minimum, caps, adm
        minimum = min(caps)


# ---------------------------------------------------------------------------------------------------------------
# the refined rules
# ---------------------------------------------------------------------------------------------------------------
def griesmer(length, d, kmax):
    """The largest k <= kmax for which a binary code of dimension k and least weight d fits into this length."""
    k, total = 0, 0
    while k < kmax:
        total += -(-d // (1 << k))
        if total > length:
            break
        k += 1
    return k


def code_with_ones(w, e, weights):
    """Is there a binary code of length w and dimension e that contains the all-ones word, whose nonzero words all
    have a weight of the set `weights`, with at most one word of weight 5?  (Two tests p x^T, p y^T of weight 5
    with one p do not exist: S20.)  Exact for e <= 3."""
    if e == 1:
        return w in weights
    if e == 2:
        return any(a in weights and w - a in weights and not (a == 5 and w - a == 5) for a in range(1, w // 2 + 1))
    if e == 3:
        # the columns are the 4 points of an affine plane with multiplicities m0..m3; the six words that are not
        # constant have the weights mi + mj
        for m0 in range(w + 1):
            for m1 in range(m0, w - m0 + 1):
                for m2 in range(m1, w - m0 - m1 + 1):
                    m3 = w - m0 - m1 - m2
                    if m3 < m2:
                        break
                    ws = [m0 + m1, m2 + m3, m0 + m2, m1 + m3, m0 + m3, m1 + m2]
                    if all(x in weights for x in ws) and ws.count(5) + (w == 5) <= 1:
                        return True
        return False
    return code_with_ones(w, 3, weights)            # e = 4: only the necessary condition


def e_max(w, weights):
    best = 1
    for e in (2, 3, 4):
        if 3 * e > w or not code_with_ones(w, e, weights):
            break
        best = e
    return best


def refined_rules(table, lb, length, options):
    """The possible weights and, for each, the classes that W can have.  options:
    kernels   use the rule (kernels)
    exclude   weights that are excluded by a lemma or by a hypothesis
    mult3     a limit for a projected first factor of rank 3 that replaces the one of the point class 708"""
    tr = table.transposes()
    excl = set(options.get('exclude', ()))
    weights = set(range(5, length + 1)) - excl
    point = {1: 706, 2: 707, 3: 708}
    while True:
        def emax_pos(j):                       # tests p x^T with support in j given positions: at most this dimension
            return griesmer(j, min(weights), 4)
        mult = [0, 0, 0, 0]
        for r in (1, 2, 3):
            j = 0
            while j + 1 <= length - 4 - lb[point[r]] + emax_pos(j + 1):
                j += 1
            mult[r] = j
        if 'mult3' in options:
            mult[3] = min(mult[3], options['mult3'])
        adm = {}
        for w in sorted(weights):
            e1 = e_max(w, weights)
            coloop = any(a in weights and (w + 2 - a) in weights for a in range(5, w // 2 + 2))
            side = {}
            for c in range(710):
                k = table.dim[c]
                if k > w - 3 or k == 0 or w > sum(mult[j] * table.wh[c][j] for j in range(4)):
                    continue
                kap, lam = 1 + 3 - table.rowdim[c], 3 - table.coldim[c]
                if not options.get('kernels') or (kap == 1 and lam == 0):
                    if lb[c] <= length - w - 4 + e1:
                        side[c] = (e1, 0)
                    continue
                ok = None
                # the tests of the first kernel: rank one (a possible weight) or rank two and more (weight >= 6)
                ey_top = e1 if kap == 1 else max(e1, griesmer(w, min(min(weights), 6), 4 * kap))
                for ey in range(1, ey_top + 1):
                    need = lb[c] - length + w + 4 * kap + 4 * lam - ey
                    room = min(4 * lam, griesmer(w + 4 * kap - ey, 6, 4 * lam))
                    if need > room:
                        continue
                    if need == 4 * lam and lam > 0 and kap == 1 and not coloop:
                        # every test of the second kernel has its support in I (no pivot is forced)
                        if 4 * lam > griesmer(w, 6, 4 * lam) or 8 * w < 6 * 15:
                            continue
                    ok = (ey, max(need, 0))
                    break
                if ok:
                    side[c] = ok
            # the third factors: the same rules for the class of the transposes
            if not side:
                continue
            kmin = min(table.dim[c2] for c2 in range(710) if tr[c2] in side)
            pairs = [c for c in side if table.dim[c] + kmin <= w - 3]
            if pairs:
                adm[w] = {c: side[c] for c in pairs}
        new = set(adm)
        if new == weights:
            return mult, adm
        weights = new


def describe(table, lb, ub, c):
    u = ub.get(c)
    return ('class %d dim %d (n1,n2,n3)=%s lb %d upper %s, %d invertible in the annihilator, kernels (%d,%d)'
            % (c, table.dim[c], table.wh[c][1:], lb[c], u[0] if u else '-', table.zh[c][3],
               1 + 3 - table.rowdim[c], 3 - table.coldim[c]))


def report(name, table, lb, ub, length, options, detail=12):
    mult, adm = refined_rules(table, lb, length, options)
    caps = {w: max(table.zh[c][3] for c in adm[w]) for w in adm}
    print()
    print('=== %s: length %d, options %s' % (name, length, options))
    print('limits on equal projected first factors of rank 1, 2, 3:', mult[1:])
    print('possible weights:', sorted(adm))
    print('caps (most full-rank partners in one rectangular slot):', {w: caps[w] for w in sorted(caps)})
    print('upper count of Wu and Peng (225 times the largest cap of a weight that can have a partner): %d'
          % (225 * max([v for w, v in caps.items() if w <= length - 12] or [0])))
    for w in sorted(adm):
        cl = adm[w]
        tight = [c for c in cl if lb[c] == length - w - 4 + cl[c][0] and cl[c][1] == 0]
        line = ('weight %d: %d classes, dimensions %s, cap %d'
                % (w, len(cl), sorted(set(table.dim[c] for c in cl)), caps[w]))
        print(line)
        if w <= detail:
            for c in sorted(cl, key=lambda c: (table.dim[c], c)):
                print('    %s; e = %d%s%s' % (describe(table, lb, ub, c), cl[c][0],
                                               ', second kernel %d' % cl[c][1] if cl[c][1] else '',
                                               '  TIGHT' if c in tight else ''))
        else:
            best = sorted(cl, key=lambda c: -table.zh[c][3])[:3]
            for c in best:
                print('    most partners: %s' % describe(table, lb, ub, c))
    return mult, adm, caps


def main():
    src, inputs = Path(sys.argv[1]), Path(sys.argv[2])
    wp = lib.load_module(src / 'verify_rectangular_bootstrap.py', 'wp')
    table = lib.Table(wp, inputs, lib.Group())
    survey = table.with_survey()
    ub = lib.upper_bounds()

    # ---- gates of the rule set "wp" ----
    m, caps, _ = wp_rules(table, table.base, 31, (0, 3, 1, 1), 7, bootstrap=False, weights=range(7, 20))
    print('GATE 1: length 31, their base bounds, limits (0,3,1,1), least weight 7:', caps)
    assert caps == {9: 0, 13: 0, 14: 4, 15: 4, 16: 1, 17: 1, 18: 1, 19: 1}
    print('   equal to Table 1 of Wu and Peng; upper count 225 * 4 = 900 < 1136')
    lb_main = [max(table.wp[c], table.ours58[c][1] if c in table.ours58 else 0) for c in range(710)]
    m, caps, adm = wp_rules(table, lb_main, 32, (0, 6, 1, 2), 5)
    print('GATE 2: length 32, their bounds with the 58 of our route, limits (0,6,1,2), least weight %d:' % m, caps)
    expect = {5: 72, 7: 24, 9: 0, 10: 16, 11: 12, 12: 12, 13: 6, 14: 6, 15: 4, 16: 4, 17: 1, 18: 1, 19: 1, 20: 1}
    expect.update({w: 0 for w in range(21, 33)})
    assert caps == expect
    print('   equal to the caps of the main session\'s test (matmul/r334/runs/gate/wupeng_counting/lp_test32.out)')
    for w in (5, 7, 9, 10, 11, 12):
        print('   weight %d: %d classes; the classes with most partners:' % (w, len(adm[w])))
        for c in sorted(adm[w], key=lambda c: -table.zh[c][3])[:3]:
            print('      ' + describe(table, lb_main, ub, c))

    # ---- the refined rules ----
    base = {'kernels': True}
    cautious = list(table.ours)
    cautious[689] = cautious[690] = 22
    report('A. our bounds, the classes 689 and 690 at 22 (as Wu and Peng read them)', table, cautious, ub, 32, base)
    report('B. our bounds (689 and 690 at 23, as printed)', table, table.ours, ub, 32, base)
    report('B0. as B without the rule (kernels)', table, table.ours, ub, 32, {})
    report('C. with the survey bounds (not verified)', table, survey, ub, 32, base)
    hyp = list(table.ours)
    hyp[706] = 25
    mult_d, adm_d, caps_d = report('D. our bounds with the class 706 at 25 (the raise by its caps, raise_ip.py)',
                                   table, hyp, ub, 32, base)
    # what the rule (kernels) does to case D: only the weight 9 (and through it the values of e from 18 on)
    mult_0, adm_0 = refined_rules(table, hyp, 32, {'exclude': {9}})          # the weight 9: S21
    caps_0 = {w: max(table.zh[c][3] for c in adm_0[w]) for w in adm_0}
    assert caps_0 == caps_d and mult_0 == mult_d
    print('CHECK: without the rule (kernels), and with the weight 9 excluded by S21, case D has the same possible '
          'weights and the same caps')
    hyp2 = list(survey)
    hyp2[706] = 25
    report('E. class 706 at 25, the survey bounds, and a projected first factor of rank 3 at most once (not verified)',
           table, hyp2, ub, 32, dict(base, mult3=1))
    # control of the refined rules at length 31 with the bounds of Wu and Peng's proof
    report('control: length 31, the bounds that Wu and Peng read (strong)', table, table.wp, ub, 31, base, detail=0)


if __name__ == '__main__':
    main()
