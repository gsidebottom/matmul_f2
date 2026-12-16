#!/usr/bin/env python3
"""Worked example of doc/verus_rank23.tex: the scheme that the verified kernel finds for <2,2,2>.

Input: the output of the example driver mm2 (matmul/r22/tomar_port_2026-12-08/verus_ckern/examples/mm2.rs).
It reads the line "Strassen's first factors [...]: b = [...] c = [...]", checks the scheme by multiplying
all 256 pairs of 2x2 matrices over F2, and prints the rows of the table of the paper.

A vector has 9 bits.  Bit 3i+j of a first factor a is the coefficient of x_ij, bit 3j+k of b the coefficient
of y_jk, and bit 3k+i of c says that the product goes to z_ik, for Z = XY and i, j, k in {0, 1}.

usage: python3 verus_rank23_examples.py MM2_OUTPUT
"""
import itertools
import re
import sys


def ints(s):
    return [int(t) for t in re.findall(r"\d+", s)]


def main():
    text = open(sys.argv[1]).read()
    m = re.search(r"Strassen's first factors \[([^\]]*)\] \((\d+) nodes\): b = \[([^\]]*)\] c = \[([^\]]*)\]", text)
    a, nodes, b, c = ints(m.group(1)), int(m.group(2)), ints(m.group(3)), ints(m.group(4))
    assert len(a) == len(b) == len(c) == 7
    assert all(v & ~0b11011 == 0 and v != 0 for v in a + b + c), "a factor outside the 2x2 block, or zero"
    bad = 0
    for xs in itertools.product((0, 1), repeat=4):
        for ys in itertools.product((0, 1), repeat=4):
            x = [[xs[0], xs[1]], [xs[2], xs[3]]]
            y = [[ys[0], ys[1]], [ys[2], ys[3]]]
            z = [[0, 0], [0, 0]]
            for t in range(7):
                fa = sum(x[i][j] for i in (0, 1) for j in (0, 1) if a[t] >> (3 * i + j) & 1) & 1
                fb = sum(y[j][k] for j in (0, 1) for k in (0, 1) if b[t] >> (3 * j + k) & 1) & 1
                for i in (0, 1):
                    for k in (0, 1):
                        if c[t] >> (3 * k + i) & 1:
                            z[i][k] ^= fa & fb
            want = [[sum(x[i][j] * y[j][k] for j in (0, 1)) & 1 for k in (0, 1)] for i in (0, 1)]
            bad += z != want
    print("scheme with 7 products for the first factors %s (%d nodes): %d of 256 pairs of matrices give a wrong product" % (a, nodes, bad))
    assert bad == 0

    def lin(v, name, swap=False):
        terms = []
        for p in (0, 1):
            for q in (0, 1):
                if v >> (3 * p + q) & 1:
                    terms.append("%s_{%d%d}" % (name, p, q))
        return " + ".join(terms)

    def outs(v):
        terms = []
        for k in (0, 1):
            for i in (0, 1):
                if v >> (3 * k + i) & 1:
                    terms.append("z_{%d%d}" % (i, k))
        return ", ".join(sorted(terms))

    for t in range(7):
        print("%d & %d & %d & %d & $(%s)(%s)$ & $%s$ \\\\" % (t + 1, a[t], b[t], c[t], lin(a[t], "x"), lin(b[t], "y"), outs(c[t])))
    # each z_ik as a sum of products
    for i in (0, 1):
        for k in (0, 1):
            ms = [t + 1 for t in range(7) if c[t] >> (3 * k + i) & 1]
            print("z_{%d%d} = %s" % (i, k, " + ".join("m_%d" % t for t in ms)))


if __name__ == "__main__":
    main()
