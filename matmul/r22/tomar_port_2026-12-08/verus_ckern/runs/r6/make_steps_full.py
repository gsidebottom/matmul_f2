#!/usr/bin/env python3
"""The steps of the whole ladder of stage R6, in decreasing order of dimension: in each dimension the classes with an
IP (cN: the 66 small classes, the 21 large classes, and class 492 with the IP of the point), then the classes that
get their bound by monotonicity from a class of larger dimension (mN, mono.wit).  The rows of an IP for a class of
dimension d are spaces of larger dimension, so their classes come before it.

usage: python3 make_steps_full.py ROOT MONO_WIT > steps_full.txt
"""
import glob
import os
import sys

root, monof = sys.argv[1], sys.argv[2]
dim = {}
for line in open(os.path.join(root, 'classes', 'class_table.tsv')):
    if line.startswith('#') or not line.strip():
        continue
    a = line.split('\t')
    dim[int(a[0])] = int(a[1])
ips = []
for sub in ('inputs/small_classes/ip', 'inputs/e1g/ip/hcap/run'):
    ips += [int(os.path.basename(d)[1:]) for d in glob.glob(os.path.join(root, sub, 'c*'))]
ips.append(492)
assert len(ips) == len(set(ips)) == 88, len(ips)
mono = {}
for line in open(monof):
    a = line.split()
    mono[int(a[0])] = int(a[1])
for c, c2 in mono.items():
    assert dim[c2] > dim[c], (c, c2)
    assert c not in ips, c
steps = []
for d in sorted({dim[c] for c in ips} | {dim[c] for c in mono}, reverse=True):
    steps += ['c%d' % c for c in sorted(ips) if dim[c] == d]
    steps += ['m%d' % c for c in sorted(mono) if dim[c] == d]
print(','.join(steps))
