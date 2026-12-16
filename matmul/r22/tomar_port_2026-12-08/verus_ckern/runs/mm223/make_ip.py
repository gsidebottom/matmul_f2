#!/usr/bin/env python3
"""IP files for <2,2,3>, the product of a 2x2 and a 2x3 matrix, as a quotient of <3,3,3>.

E is the span of the five matrix units outside the upper left 2x2 block of the first factor: the 9-bit vectors
4, 32, 64, 128 and 256.  The quotient of <3,3,3> by E is <2,2,3>: its first factors are the 2x2 matrices, its
second factors the 2x3 matrices and its third factors the 3x2 matrices.

An IP file for R terms has the 15 nonzero 2x2 matrices as its labels, no rows, and the identity as its only
group element.  So every multiset of R labels is a solution, and the search lists every one.

usage: python3 make_ip.py DIR      writes DIR/r1.ip to DIR/r11.ip and DIR/order.txt
"""
import os
import sys

d = sys.argv[1]
labels = sorted((m & 3) | ((m >> 2) << 3) for m in range(1, 16))
for r in range(1, 12):
    with open(os.path.join(d, 'r%d.ip' % r), 'w') as f:
        f.write('R %d N %d\n' % (r, len(labels)))
        f.write(' '.join(str(v) for v in labels) + ' \n')
        f.write('G 1\n')
        f.write(' '.join(str(i) for i in range(len(labels))) + ' \n')
with open(os.path.join(d, 'order.txt'), 'w') as f:
    f.write(' '.join(str(i) for i in range(len(labels))) + '\n')
