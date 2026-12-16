#!/usr/bin/env python3
"""The schemes with 11 terms for <2,2,3> of doc/verus_rank23.tex (Section 5.4): checks them and prints Table 13.

Input: doc/verus_rank23_scheme223.txt, the record of a run of ipenum (not verified) that lists every multiset of 11
nonzero 2x2 first factors and prints the schemes that its completion search finds ("SCHEME" lines; the record says
how the run was made).  <2,2,3> is the quotient of <3,3,3> by E, the span of the matrix units outside the upper left
2x2 block of X.

A factor is written as 9 characters: character 3r+s is entry (r, s) of a 3x3 matrix, that is bit 3r+s of its number.
So bit 3i+j of a is x_ij, bit 3j+k of b is y_jk, and bit 3k+i of c says that z_ik gets the product.

For each scheme the script checks, with no code of ipenum or of the verified crate:
1. modulo E: for every X with entries only in the 2x2 block and every 3x3 matrix Y (16 x 512 pairs), the 11 products
   give Z = XY;
2. as <2,2,3>: with the entries of b in the rows 0 and 1 of Y and those of c in the rows 0 and 1 of Z, every factor
   is still nonzero, and the scheme multiplies every 2x2 matrix by every 2x3 matrix (16 x 64 pairs).
Then it prints the rows of Table 13 for the first scheme of the record.

usage: python3 doc/verus_rank23_scheme223.py doc/verus_rank23_scheme223.txt
"""
import itertools
import sys


def num(s):
    return sum(1 << p for p, ch in enumerate(s) if ch == "1")


def bit(v, p):
    return (v >> p) & 1


def parity(v):
    return bin(v).count("1") & 1


def pairs(xbits, ybits):
    """Every X with entries in the bits xbits and every Y with entries in the bits ybits, as 9-bit numbers (bit 3i+j
    of X is x_ij, bit 3j+k of Y is y_jk), with Z = XY as the third factor's number (bit 3k+i of Z is z_ik)."""
    out = []
    for xs in itertools.product((0, 1), repeat=len(xbits)):
        X = sum(v << p for v, p in zip(xs, xbits))
        for ys in itertools.product((0, 1), repeat=len(ybits)):
            Y = sum(v << p for v, p in zip(ys, ybits))
            Z = 0
            for i in range(3):
                for k in range(3):
                    if sum(bit(X, 3 * i + j) & bit(Y, 3 * j + k) for j in range(3)) & 1:
                        Z |= 1 << (3 * k + i)
            out.append((X, Y, Z))
    return out


BLOCK = [0, 1, 3, 4]                                         # the bits of x_00, x_01, x_10, x_11
MOD_E = pairs(BLOCK, list(range(9)))                         # X in the 2x2 block, any 3x3 Y: 16 x 512 pairs
SMALL = pairs(BLOCK, [0, 1, 2, 3, 4, 5])                     # a 2x2 X and a 2x3 Y: 16 x 64 pairs


def gives(terms, prs):
    """The products m_t = a_t(X) b_t(Y) go to the entries of c_t; their sum must be Z = XY for every pair."""
    for X, Y, Z in prs:
        out = 0
        for a, b, c in terms:
            if parity(a & X) & parity(b & Y):
                out ^= c
        if out != Z:
            return False
    return True


def check(terms):
    if not gives(terms, MOD_E):
        return "wrong modulo E"
    # the scheme of <2,2,3>: b in the rows j < 2 of Y (bits 0 to 5), c in the rows i < 2 of Z (bits 3k + i, i < 2)
    bmask = sum(1 << (3 * j + k) for j in range(2) for k in range(3))
    cmask = sum(1 << (3 * k + i) for i in range(2) for k in range(3))
    amask = sum(1 << p for p in BLOCK)
    small = [(a & amask, b & bmask, c & cmask) for a, b, c in terms]
    if any(a == 0 or b == 0 or c == 0 for a, b, c in small):
        return "a zero factor in <2,2,3>"
    if not gives(small, SMALL):
        return "wrong as <2,2,3>"
    return "ok"


def sumtex(v, name, pos):
    """The entries of v as a sum, for the table: pos(r, q) is the bit of entry (r, q)."""
    ents = ["%s_{%d%d}" % (name, r, q) for r in range(2) for q in range(3) if pos(r, q) is not None and bit(v, pos(r, q))]
    return ents


def main():
    schemes = []
    for line in open(sys.argv[1]):
        if line.startswith("SCHEME"):
            terms = [tuple(num(f) for f in t.split(":")) for t in line.split(": ", 1)[1].split()]
            assert len(terms) == 11, line[:40]
            schemes.append(terms)
    results = [check(t) for t in schemes]
    good = results.count("ok")
    print("%d of %d schemes pass both checks (16 x 512 pairs modulo E, 16 x 64 pairs as <2,2,3>)" % (good, len(schemes)))
    for n, r in enumerate(results):
        if r != "ok":
            print("scheme %d: %s" % (n + 1, r))
    # Table 13: the first scheme
    print("rows of Table 13 (the first scheme):")
    for t, (a, b, c) in enumerate(schemes[0]):
        xa = sumtex(a, "x", lambda r, q: 3 * r + q if q < 2 else None)
        yb = sumtex(b, "y", lambda r, q: 3 * r + q)
        zc = ["z_{%d%d}" % (i, k) for i in range(2) for k in range(3) if bit(c, 3 * k + i)]
        fx = xa[0] if len(xa) == 1 else "(%s)" % " + ".join(xa)
        fy = yb[0] if len(yb) == 1 else "(%s)" % " + ".join(yb)
        sep = "" if len(xa) > 1 and len(yb) > 1 else "\\,"
        print("%d & %d & %d & %d & $%s%s%s$ & $%s$ \\\\" % (t + 1, a, b, c, fx, sep, fy, ", ".join(zc)))
    for i in range(2):
        for k in range(3):
            ms = [t + 1 for t, (a, b, c) in enumerate(schemes[0]) if bit(c, 3 * k + i)]
            print("z_{%d%d} = %s" % (i, k, " + ".join("m_{%d}" % m for m in ms)))
    sys.exit(0 if good == len(schemes) else 1)


if __name__ == "__main__":
    main()
