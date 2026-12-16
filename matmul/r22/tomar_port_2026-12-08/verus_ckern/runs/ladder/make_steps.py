#!/usr/bin/env python3
"""The steps of a ladder on the small classes: cN raises class N by its IP, mN gives class N its bound by
monotonicity.  Decreasing dimension: the 21 classes of dimension 5, the 36 of dimension 4 and the classes of
dimension 4 that lie in one of them, the 9 small planes and the classes of dimension 3 that lie in a small class.
A monotone class whose larger class is one of the 21 large classes is left out.

usage: python3 make_steps.py CLASS_TABLE SMALL_IP_DIR MONO_WIT > steps_small.txt
"""
import glob
import os
import sys

table, ipdir, monof = sys.argv[1], sys.argv[2], sys.argv[3]
dim = {}
for line in open(table):
    if line.startswith('#'):
        continue
    a = line.split('\t')
    dim[int(a[0])] = int(a[1])
small = sorted(int(os.path.basename(d)[1:]) for d in glob.glob(os.path.join(ipdir, 'c*')))
mono = {}
for line in open(monof):
    a = line.split()
    mono[int(a[0])] = int(a[1])
steps = []
for d in (5, 4, 3):
    steps += ['c%d' % c for c in small if dim[c] == d]
    steps += ['m%d' % c for c in sorted(mono) if dim[c] == d and (mono[c] in small or mono[c] in mono)]
print(','.join(steps))
