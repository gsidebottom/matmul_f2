#!/usr/bin/env python3
"""The table of the 496 classes of subspaces of the 3x3 matrices over F2, from Tomar's Lean files.

Wang sorted the subspaces of the first factors of <3,3,3> into 496 classes under the group G of the maps a -> P a Q
and a -> P a^T Q (arXiv:2603.07280).  Rudich and Rousseau's Lean table numbers the classes and gives a bound of each
(arXiv:2610.01639).  Tomar's Lean development (github.com/tejasvi/rank333-f2, arXiv:2610.11823) holds the table of
the search at rank 22 as one number, RT.K3eD_Cls.CL: 96 bits a class, [4] n, [5] lb, then n functionals of 9 bits
that span the annihilator of the representative K_c (K_c is their common kernel).  lb is his bound: RR's, or raised.

Reads, under LEAN_DIR (the folder lean/ of a clone of rank333-f2):
  RT/K3eD_Cls.lean    the class table CL
  HC/RRData.lean      RRB, RR's bound of each class
  HC/Asm.lean         RAISED_K3eD, his 111 raised classes
  ../data/classes/routes.tsv   the bound of each raised class (a check)
Writes OUT.tsv, one line a class: class, dimension, number of functionals, the table's bound, RR's bound, "raised"
or "rr", the functionals, and the numbers of nonzero elements of rank 1, 2 and 3.

A vector has 9 bits, bit 3 i + j for the entry (i, j) of the matrix.

usage: python3 -I decode_class_table.py LEAN_DIR OUT.tsv
"""
import re, sys
lean, out = sys.argv[1], sys.argv[2]
s = open(lean + "/RT/K3eD_Cls.lean").read()
CL = int(re.search(r"def CL : Nat := (0x[0-9a-f]+)", s).group(1), 16)
rr = open(lean + "/HC/RRData.lean").read()
RRB = [int(x) for x in re.search(r"def RRB : List Nat := \[([^\]]*)\]", rr, re.S).group(1).replace("\n", " ").split(",")]
asm = open(lean + "/HC/Asm.lean").read()
RAISED = [int(x) for x in re.search(r"def RAISED_K3eD : List Nat := \[([^\]]*)\]", asm, re.S).group(1).replace("\n", " ").split(",")]
assert len(RRB) == 496, len(RRB)
def rank3(x):
    bas = []
    for i in range(3):
        r = (x >> (3 * i)) & 7
        for b in bas:
            r = min(r, r ^ b)
        if r:
            bas.append(r)
    return len(bas)
rows = []
nraised = 0
for c in range(496):
    slot = (CL >> (96 * c)) & ((1 << 96) - 1)
    n = slot & 15
    lb = (slot >> 4) & 31
    fs = [(slot >> (9 + 9 * j)) & 511 for j in range(n)]
    # the kernel: vectors w < 512 with parity(w & f) = 0 for all f
    ker = [w for w in range(512) if all(bin(w & f).count("1") % 2 == 0 for f in fs)]
    dim = len(ker).bit_length() - 1
    assert len(ker) == 1 << dim
    ranks = [sum(1 for w in ker if w and rank3(w) == k) for k in (1, 2, 3)]
    raised = lb > RRB[c]
    nraised += raised
    rows.append((c, dim, n, lb, RRB[c], "raised" if raised else "rr", ",".join(map(str, fs)), ranks))
with open(out, "w") as f:
    f.write("# class\tdim\tn_functionals\tlb_table\tlb_RR\tsource\tfunctionals\tranks(1,2,3) of the nonzero elements\n")
    for r in rows:
        f.write("%d\t%d\t%d\t%d\t%d\t%s\t%s\t%s\n" % (r[0], r[1], r[2], r[3], r[4], r[5], r[6], "/".join(map(str, r[7]))))
print("classes", len(rows), "raised in the table", nraised, "RAISED_K3eD", len(RAISED), "same set", sorted(c for c in range(496) if rows[c][5] == "raised") == sorted(RAISED))
from collections import Counter
print("by dimension", sorted(Counter(r[1] for r in rows).items()))
for c in (0, 479, 492, 493, 494, 495):
    print(rows[c][:6], rows[c][7])
# the table's lb for the 111 against routes.tsv
rt = {}
for line in open(lean + "/../data/classes/routes.tsv"):
    if line.startswith("#"): continue
    a = line.rstrip("\n").split("\t")
    rt[int(a[0])] = int(a[1])
bad = [(c, rows[c][3], rt[c]) for c in rt if rows[c][3] != rt[c]]
print("routes.tsv classes", len(rt), "table lb differs from routes for", bad[:5], "count", len(bad))
