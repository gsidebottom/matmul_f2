#!/usr/bin/env python3
"""gate_lib.py : gates of lib344.py on known values.

  python3 -I gate_lib.py WP_SRC TOMAR_INPUTS

WP_SRC        the unpacked repository of Wu and Peng (verify_rectangular_bootstrap.py; read as a module)
TOMAR_INPUTS  the folder with seeded334.tsv and table_v2.tsv of Tomar's search archive

1. The group: 28,224 elements; the orbits of the 710 class representatives have, by dimension, the sizes that
   Wu and Peng's paper gives (they sum to the numbers of subspaces of each dimension, 8,283,458 in all).
2. The table: the rank counts of every class equal those of their loader; their verifier, unchanged, gives 4 as the
   largest cap at length 31, and 1136 > 900.
3. The transposes: the class of the transposes of each of the 40 survey classes is the one that the survey's file
   names; the two classes 594 and 602 are transposes of each other.
"""
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
import importlib.util
spec = importlib.util.spec_from_file_location('lib344', str(HERE / 'lib344.py'))
lib = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)


def gauss(n, k):
    num = den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (i + 1)) - 1
    return num // den


def main():
    src, inputs = Path(sys.argv[1]), Path(sys.argv[2])
    t0 = time.time()
    wp = lib.load_module(src / 'verify_rectangular_bootstrap.py', 'wp')
    group = lib.Group()
    table = lib.Table(wp, inputs, group)
    print('group of order %d built in %.1f s' % (group.order, time.time() - t0))
    assert group.order == 28224

    sizes = [0] * 10
    for c in range(710):
        st = table.stabilizer_order(c)
        assert group.order % st == 0
        sizes[table.dim[c]] += group.order // st
    expect = [gauss(9, k) for k in range(10)]
    print('orbit sizes by dimension:', sizes)
    assert sizes == expect == [1, 511, 43435, 788035, 3309747, 3309747, 788035, 43435, 511, 1]
    assert sum(sizes) == 8283458
    print('GATE 1 passed: the 710 orbits have the sizes of Wu and Peng, total', sum(sizes))

    assert wp.rectangular_check(table.wp_classes) == 4
    size, act = wp.activation_totals(3, 4, 3)
    assert (size, act) == (2520, [0, 1344, 1248, 1264])
    assert (16 * size - 31 * max(act[2:]), 225 * 4) == (1136, 900)
    print('GATE 2 passed: their verifier gives the cap 4 at length 31, and 1136 > 900')

    tr = table.transposes()
    assert tr[594] == 602 and tr[602] == 594
    for c, (old, new, t) in table.survey40.items():
        assert tr[c] == t
    self_tr = sum(1 for c in range(710) if tr[c] == c)
    print('GATE 3 passed: the transposes of the survey classes are as its file says; %d classes are their own '
          'transposes, %d are in pairs' % (self_tr, 710 - self_tr))
    differ = [(c, tr[c], table.wp[c], table.wp[tr[c]]) for c in range(710) if c < tr[c] and table.wp[c] != table.wp[tr[c]]]
    print('pairs of transposed classes with different bounds in the reading of Wu and Peng: %d' % len(differ), differ)
    differ = [(c, tr[c], table.ours[c], table.ours[tr[c]]) for c in range(710)
              if c < tr[c] and table.ours[c] != table.ours[tr[c]]]
    print('the same with our bounds: %d' % len(differ), differ)
    print('all gates passed in %.1f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
