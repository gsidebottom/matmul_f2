#!/usr/bin/env python3
"""gate_real.py : a gate of the linear program on real decompositions.

  python3 -E gate_real.py WP_SRC TOMAR_INPUTS

The rows of the program (matmul/r334/exp/wupeng/wp_lp.py) are necessary conditions for the histograms of a
decomposition, as Wu and Peng state them.  The main session gated the program on their own verifier and witnesses.
This gate is independent of those.  It takes two real decompositions of <3,4,4>:
  - the schoolbook decomposition with 48 terms (every label has rank one);
  - the schoolbook decomposition with Strassen's seven products in the place of the eight terms of one 2x2x2
    block: 47 terms, labels of rank one and two.  (Its histograms are the same as those of its transposed image,
    as gate_proofs.py found: it is no test of the exchange of the two rectangular slots.  gate_proofs.py has one.)
Each is multiplied out and compared with the tensor first.  Then the script computes the histograms of one slot and
of two slots, puts them into the rows of the program built for that length, and reports the largest violation.
The program uses one histogram for the two rectangular slots, so the script takes the mean of the two.
It also checks the function `moment` of lp344.py (the numbers of coefficients and of pairs of coefficients by the
rank of the sum) and the identity of S29 against direct counts.
"""
import sys
from pathlib import Path

import numpy as np

import importlib.util
HERE = Path(__file__).resolve().parent


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


lib = load(HERE / 'lib344.py', 'lib344')
lp344 = load(HERE / 'lp344.py', 'lp344')
wplp = lp344.wplp
PAR16 = np.array([bin(x).count('1') & 1 for x in range(1 << 16)], dtype=np.uint64)
SHAPES = {'A': (3, 4), 'B': (4, 4), 'C': (4, 3)}


def a_(i, j):
    return 1 << (4 * i + j)


def b_(j, k):
    return 1 << (4 * j + k)


def c_(k, i):
    return 1 << (3 * k + i)


def schoolbook():
    return [(a_(i, j), b_(j, k), c_(k, i)) for i in range(3) for j in range(4) for k in range(4)]


def with_strassen():
    """The eight terms with i, j, k in {0, 1} replaced by Strassen's seven products, over F2."""
    rest = [(a_(i, j), b_(j, k), c_(k, i)) for i in range(3) for j in range(4) for k in range(4)
            if not (i < 2 and j < 2 and k < 2)]
    seven = [
        (a_(0, 0) | a_(1, 1), b_(0, 0) | b_(1, 1), c_(0, 0) | c_(1, 1)),     # M1 -> C11, C22
        (a_(1, 0) | a_(1, 1), b_(0, 0), c_(0, 1) | c_(1, 1)),                # M2 -> C21, C22
        (a_(0, 0), b_(0, 1) | b_(1, 1), c_(1, 0) | c_(1, 1)),                # M3 -> C12, C22
        (a_(1, 1), b_(1, 0) | b_(0, 0), c_(0, 0) | c_(0, 1)),                # M4 -> C11, C21
        (a_(0, 0) | a_(0, 1), b_(1, 1), c_(0, 0) | c_(1, 0)),                # M5 -> C11, C12
        (a_(1, 0) | a_(0, 0), b_(0, 0) | b_(0, 1), c_(1, 1)),                # M6 -> C22
        (a_(0, 1) | a_(1, 1), b_(1, 0) | b_(1, 1), c_(0, 0)),                # M7 -> C11
    ]
    return rest + seven


def is_decomposition(terms):
    """Multiply the terms out over F2 and compare with the tensor of tr(XYZ)."""
    got = set()
    for a, b, c in terms:
        for x in range(12):
            if a >> x & 1:
                for y in range(16):
                    if b >> y & 1:
                        for z in range(12):
                            if c >> z & 1:
                                got ^= {(x, y, z)}
    want = {(4 * i + j, 4 * j + k, 3 * k + i) for i in range(3) for j in range(4) for k in range(4)}
    return got == want


def check(name, terms, wp):
    length = len(terms)
    assert is_decomposition(terms)
    print('%s: %d terms, multiplied out: equal to the tensor of <3,4,4>' % (name, length))
    data = {}
    for slot, which in (('A', 0), ('B', 1), ('C', 2)):
        n, m = SHAPES[slot]
        tests = np.arange(1, 1 << (n * m), dtype=np.int64)
        mask = np.zeros(len(tests), dtype=np.uint64)
        for pos, t in enumerate(terms):
            mask |= PAR16[tests & t[which]] << np.uint64(pos)
        rank = np.array([lib.rank_of(int(x), n, m) for x in tests])
        weight = np.array([bin(int(v)).count('1') for v in mask])
        assert weight.min() > 0
        data[slot] = (tests, mask, rank, weight)

    caps = {w: 10 ** 9 for w in range(0, length + 1)}
    lp = wplp.build(wp, (3, 4, 4), length, caps, False)
    x = np.zeros(len(lp.keys))

    def st(shape, i, w):
        return (*sorted(shape), int(i), int(w))

    for slot, (n, m) in SHAPES.items():
        tests, mask, rank, weight = data[slot]
        for i in range(1, min(n, m) + 1):
            sel = rank == i
            for w, cnt in zip(*np.unique(weight[sel], return_counts=True)):
                x[lp.var[(st((n, m), i, w),)]] += cnt / sel.sum()
    # two slots in cyclic order: the pairs of tests with disjoint supports, divided by the number of the pairs of
    # those ranks with the product zero (the scale of the variable)
    for p, q in (('A', 'B'), ('B', 'C'), ('C', 'A')):
        sp, sq = SHAPES[p], SHAPES[q]
        tp, mp, rp, wp_ = data[p]
        tq, mq, rq, wq = data[q]
        code_q = rq * 64 + wq
        acc = {}
        for idx in range(len(tp)):
            disj = (mq & mp[idx]) == 0
            if disj.any():
                key = (int(rp[idx]), int(wp_[idx]))
                acc[key] = acc.get(key, 0) + np.bincount(code_q[disj], minlength=64 * 5)
        for (i, w), counts in acc.items():
            for code in np.nonzero(counts)[0]:
                jr, v = divmod(int(code), 64)
                j = lp.var[tuple(sorted((st(sp, i, w), st(sq, jr, v))))]
                x[j] += counts[code] / lp.scale[j]
    # an entry that two slots (or the two orders of the rectangular slots) feed is their mean: the histogram of
    # the decomposition and of its image under the exchange of the rectangular slots, averaged
    for key, j in lp.var.items():
        if len(key) == 1:
            feeds = 2 if key[0][:2] == (3, 4) else 1
        else:
            kinds = sorted(k[:2] for k in key)
            feeds = 2 if kinds == [(3, 4), (4, 4)] or (kinds == [(3, 4), (3, 4)] and key[0] != key[1]) else 1
        x[j] /= feeds
    a_ub, b_ub, a_eq, b_eq = lp.matrices()
    v_ub = a_ub @ x - b_ub
    v_eq = a_eq @ x - b_eq
    scale_ub = np.maximum(abs(a_ub).max(axis=1).toarray().ravel(), 1.0)
    scale_eq = np.maximum(abs(a_eq).max(axis=1).toarray().ravel(), 1.0)
    worst = int(np.argmax(v_ub / scale_ub))
    print('   rows <= : %d, largest violation (divided by the largest coefficient of the row) %.3e at %s'
          % (len(b_ub), (v_ub / scale_ub).max(), lp.tags_ub[worst]))
    print('   rows =  : %d, largest violation %.3e' % (len(b_eq), abs(v_eq / scale_eq).max()))
    slack = {}
    for tag, val, sc in zip(lp.tags_ub, v_ub, scale_ub):
        slack.setdefault(tag[0], [0, 0])
        slack[tag[0]][0] += 1
        slack[tag[0]][1] += int(abs(val / sc) < 1e-9)
    print('   rows by kind (number, of them met with equality): %s' % {k: tuple(v) for k, v in slack.items()})
    assert (v_ub / scale_ub).max() < 1e-9 and abs(v_eq / scale_eq).max() < 1e-9
    print('   GATE passed: the histograms of this real decomposition satisfy every row of the program')

    # the numbers of coefficients and of pairs by rank, through `moment`, against a direct count
    for slot, c, which in (('A', 4, 0), ('B', 3, 1), ('C', 4, 2)):
        n, m = SHAPES[slot]
        coef = [t[which] for t in terms]
        direct = [[0] * (min(n, m) + 1) for _ in range(2)]
        for u in range(length):
            direct[0][lib.rank_of(coef[u], n, m)] += 1
            for v in range(u):
                direct[1][lib.rank_of(coef[u] ^ coef[v], n, m)] += 1
        if slot == 'C':                      # the program has one histogram for the slots A and C: compare the mean
            other = [t[0] for t in terms]
            for u in range(length):
                direct[0][lib.rank_of(other[u], 3, 4)] += 1
                for v in range(u):
                    direct[1][lib.rank_of(other[u] ^ other[v], 3, 4)] += 1
            direct = [[d / 2 for d in row] for row in direct]
            got = [[None] * 4 for _ in range(2)]
            for deg in (1, 2):
                for r in range(4):
                    co, const = lp344.moment(wp, lp, (3, 4), 4, r, deg, length)
                    got[deg - 1][r] = const + sum(val * x[j] for j, val in co.items())
            assert all(abs(g - d) < 1e-6 for deg in (0, 1) for g, d in zip(got[deg], direct[deg])), (got, direct)
            print('   rectangular slots, mean of the two: coefficients by rank %s, pairs by the rank of the sum %s '
                  '(moment: the same)' % (direct[0], direct[1]))
        elif slot == 'B':
            for deg in (1, 2):
                got = []
                for r in range(5):
                    co, const = lp344.moment(wp, lp, (4, 4), 3, r, deg, length)
                    got.append(const + sum(val * x[j] for j, val in co.items()))
                assert all(abs(g - d) < 1e-6 for g, d in zip(got, direct[deg - 1])), (got, direct)
            print('   square slot: coefficients by rank %s, pairs by the rank of the sum %s (moment: the same)'
                  % (direct[0], direct[1]))

    # the identity of S29: over the full-rank tests X of a rectangular slot,
    # sum w(X)^2 = n * sum w(X) - sum over the pairs of coefficients of act(rank of their sum)
    tests, mask, rank, weight = data['A']
    full = [int(t) for t, r in zip(tests, rank) if r == 3]
    assert len(full) == 2520
    rep = {0: 0, 1: 1, 2: 1 | (1 << 5), 3: 1 | (1 << 5) | (1 << 10)}          # E11, E11 + E22, E11 + E22 + E33
    act = [sum(bin(t & rep[r]).count('1') & 1 for t in full) for r in range(4)]
    assert act == [0, 1344, 1248, 1264]
    coef = [t[0] for t in terms]
    w_full = weight[rank == 3].astype(np.int64)
    s1, s2 = int(w_full.sum()), int((w_full ** 2).sum())
    pairs = sum(act[lib.rank_of(coef[u] ^ coef[v], 3, 4)] for u in range(length) for v in range(u))
    assert s1 == sum(act[lib.rank_of(c, 3, 4)] for c in coef) and s2 == length * s1 - pairs
    print('   the identity of S29 on the full-rank tests of the 3x4 slot: sum of weights %d, sum of squares %d = '
          '%d * %d - %d' % (s1, s2, length, s1, pairs))


def main():
    wp = lib.load_module(Path(sys.argv[1]) / 'verify_rectangular_bootstrap.py', 'wp')
    check('the schoolbook decomposition', schoolbook(), wp)
    check('the schoolbook decomposition with one block by Strassen', with_strassen(), wp)
    print('ALL GATES passed')


if __name__ == '__main__':
    main()
