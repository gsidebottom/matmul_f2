#!/usr/bin/env python3
"""gate_caps.py : a positive control of the caps on the profiles of real decompositions.

  python3 -I gate_caps.py WP_SRC TOMAR_INPUTS

The rule under test (Tomar's Lemma 4.2, used in raise_ip.py): in a decomposition of T334 with exactly L terms
outside a subspace E, at most L - lb(S) of those terms have a first factor in S, for every subspace S above E.
A real decomposition must meet every cap.  The records of matmul/r334 hold real decompositions:
  - the four leaves with a completion of the point search of class 708 (E = the span of the matrix 84 of rank 3,
    L = 26; runs/gate/point708_completions_2026-12-25.txt, each multiplied out by the main session);
  - the decompositions of plane quotients of runs/ub (ub_c<C>_r<R>.txt, checked by exp/check_ub.py).
For each profile the script forms every subspace S spanned by E and up to three first factors (four for the point),
finds the class of S with lib344.FastClasses, and compares the number of terms in S with L - lb(S), for our bounds
and for the survey bounds.  A cap that a real profile breaks would show an error in the class lookup, in the
bounds, or in the rule.
"""
import re
import sys
from itertools import combinations
from pathlib import Path

import importlib.util
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('lib344', str(HERE / 'lib344.py'))
lib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)


def check(name, e_basis, labels, length, fast, tiers, depth):
    """labels: one matrix of each term outside E (its coset counts)."""
    e = set(lib.span(e_basis))
    assert all(x not in e for x in labels) and len(labels) == length
    worst = {t: None for t in tiers}
    seen = set()
    for r in range(1, depth + 1):
        for combo in combinations(sorted(set(labels)), r):
            if lib.dimension(e_basis + list(combo)) != len(e_basis) + r:
                continue
            el = tuple(lib.span(e_basis + list(combo)))
            if el in seen:
                continue
            seen.add(el)
            inside = sum(1 for x in labels if x in set(el))
            for t, lb in tiers.items():
                slack = length - fast.bound(el, lb) - inside
                if worst[t] is None or slack < worst[t][0]:
                    worst[t] = (slack, len(e_basis) + r, inside)
    ok = all(w[0] >= 0 for w in worst.values())
    print('%s: %d terms, %d subspaces above E; least slack (cap - terms inside): %s  %s'
          % (name, length, len(seen), {t: w for t, w in worst.items()}, 'ok' if ok else 'A CAP IS BROKEN'))
    return ok


def main():
    src, inputs = Path(sys.argv[1]), Path(sys.argv[2])
    wp = lib.load_module(src / 'verify_rectangular_bootstrap.py', 'wp')
    table = lib.Table(wp, inputs, lib.Group())
    fast = lib.FastClasses(table)
    print('the class lookup: %d values of the invariant, gate passed' % fast.gate())
    tiers = {'ours': table.ours, 'survey': table.with_survey()}
    ok = True

    text = (lib.R334 / 'runs/gate/point708_completions_2026-12-25.txt').read_text()
    leaves = re.findall(r'SAT ([\d\s]+?)\| cosets', text)
    assert len(leaves) >= 4
    for n, leaf in enumerate(leaves[:4], 1):
        labels = [int(x) for x in leaf.split()]
        ok &= check('class 708, leaf %d with a completion (E = <84>)' % n, [84], labels, 26, fast, tiers, 4)

    seeded = {int(r['idx']): r for r in lib.read_tsv(inputs / 'seeded334.tsv')}
    for f in sorted((lib.R334 / 'runs/ub').glob('ub_c*_r*.txt')):
        c, r = (int(x) for x in re.search(r'ub_c(\d+)_r(\d+)', f.name).groups())
        basis = table.basis[c]
        # the coset coordinates of leafq.py: the reduced echelon basis of E, the coordinates are the other bits
        red = []
        for v in basis:
            for p, b in red:
                if v >> p & 1:
                    v ^= b
            if v:
                p = v.bit_length() - 1
                red = [(pp, bb ^ v if bb >> p & 1 else bb) for pp, bb in red] + [(p, v)]
        comp = [x for x in range(9) if x not in {p for p, _ in red}]
        labels = []
        for line in f.read_text().splitlines():
            if line.strip() and not line.startswith('#'):
                a = int(line.split()[0])
                labels.append(sum(1 << comp[i] for i in range(len(comp)) if a >> i & 1))
        assert len(labels) == r
        ok &= check('class %d, %s (%d terms)' % (c, f.name, r), basis, labels, r, fast, tiers, 3 if len(basis) <= 3 else 2)
    print('GATE %s: %s' % ('passed' if ok else 'FAILED',
                           'every real profile meets every cap' if ok else 'see the lines above'))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
