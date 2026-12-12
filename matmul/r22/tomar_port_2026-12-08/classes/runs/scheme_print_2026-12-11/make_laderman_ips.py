# make_laderman_ips.py [DIR]: writes the test instances of the scheme print of ipenum, in the format of ipenum.rs,
# made from Laderman's scheme.  Each IP lists first factors as labels, each with the cap of its multiplicity
# ("C 0 cap 1 label"), and no group.  When R is the sum of the caps, the IP has one solution: the first factors.
#
# Laderman's first factors reduced mod 2: the list LA of Tomar's lean/R22B/Corollaries.lean (rank333-f2,
# Apache 2.0), as 9-bit codes with bit 3i+j = entry (i,j).
#
#   lad_r23.ip            the 23 first factors, R 23: one solution, which must complete with E = {0} (--E 0).
#   lad_r22.ip            the same labels, R 22: the 23 sets that drop one term.  With E = {0} they must all be
#                         refuted, because the rank is 23.
#   lad_e1_r22.ip         the 22 first factors other than 1 (entry (0,0) alone), R 22: one solution, which must
#                         complete with E = <1>.
#   lad_e1_r22_cosets.ip  the same as cosets of <1>, as the IP of the point has them: the representative with
#                         entry (0,0) = 0, the cap its multiplicity (9 and 8 give 8 twice).  It must complete.
#   lad_e12_r21.ip        the 21 first factors other than 1 and 2 (entry (0,1) alone), R 21: one solution, which
#                         must complete with E = <1, 2>.
#   lad_e124_r20.ip       the 20 first factors other than 1, 2 and 4 (entry (0,2) alone), R 20: one solution, which
#                         must complete with E = <1, 2, 4>, the matrices whose rows 1 and 2 are zero.
import os
import sys

LA = [415, 9, 16, 25, 24, 1, 193, 65, 192, 247, 128, 388, 260, 4, 384, 52, 36, 48, 2, 32, 8, 64, 256]


def write_ip(path, r, labels):
    # labels: (vector, cap) pairs
    with open(path, 'w') as f:
        f.write('R %d N %d\n' % (r, len(labels)))
        f.write(' '.join(str(v) for v, _ in labels) + '\n')
        for i, (_, cap) in enumerate(labels):
            f.write('C 0 %d 1 %d\n' % (cap, i))
        f.write('G 0\n')


def span(basis):
    s = {0}
    for v in basis:
        s |= {x ^ v for x in s}
    return s


out = sys.argv[1] if len(sys.argv) > 1 else '.'
assert len(set(LA)) == 23
assert span([1, 2]) & set(LA) == {1, 2} and span([1, 2, 4]) & set(LA) == {1, 2, 4}
write_ip(os.path.join(out, 'lad_r23.ip'), 23, [(v, 1) for v in LA])
write_ip(os.path.join(out, 'lad_r22.ip'), 22, [(v, 1) for v in LA])
write_ip(os.path.join(out, 'lad_e1_r22.ip'), 22, [(v, 1) for v in LA if v != 1])
cos = {}
for v in LA:
    if v != 1:
        cos[v & ~1] = cos.get(v & ~1, 0) + 1
write_ip(os.path.join(out, 'lad_e1_r22_cosets.ip'), 22, sorted(cos.items()))
write_ip(os.path.join(out, 'lad_e12_r21.ip'), 21, [(v, 1) for v in LA if v not in (1, 2)])
write_ip(os.path.join(out, 'lad_e124_r20.ip'), 20, [(v, 1) for v in LA if v not in (1, 2, 4)])
print('cosets of <1>:', len(cos), 'labels, (representative, cap):', sorted(cos.items()))
