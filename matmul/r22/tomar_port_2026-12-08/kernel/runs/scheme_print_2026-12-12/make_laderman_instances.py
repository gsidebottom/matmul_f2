# make_laderman_instances.py DIR: writes instance files of ckern made from the first factors of Laderman's scheme
# reduced mod 2, the list LA of Tomar's lean/R22B/Corollaries.lean (rank333-f2, Apache 2.0).  One line an instance,
# the values comma-separated, as in the hard files of the route.  Entry (r, s) of a matrix is bit 3r+s of its code.
#   la_r23.txt          LA: 23 terms, the target <3,3,3> (satisfiable: Laderman's scheme)
#   la_drop22.txt       the 23 sets of 22 that leave one term of LA out (all unsatisfiable: rank 23)
#   la_e1_r22.txt       LA without the matrix 1 (entry (0,0) alone), for E = <1>
#   la_e1_r22_reps.txt  the same with each odd value v replaced by v + 1 (v xor 1), the other representative of its
#                       coset of <1>; four values then equal others of the line
#   la_e12_r21.txt      LA without the matrices 1 and 2, for E = <1, 2>
#   la_e124_r20.txt     LA without the matrices 1, 2 and 4, for E = <1, 2, 4>
import os
import sys

LA = [415, 9, 16, 25, 24, 1, 193, 65, 192, 247, 128, 388, 260, 4, 384, 52, 36, 48, 2, 32, 8, 64, 256]
d = sys.argv[1]


def write(name, rows):
    with open(os.path.join(d, name), 'w') as f:
        for r in rows:
            f.write(','.join(str(v) for v in r) + '\n')
    print(name, len(rows), 'lines of', sorted(set(len(r) for r in rows)), 'values')


write('la_r23.txt', [LA])
write('la_drop22.txt', [LA[:i] + LA[i + 1:] for i in range(23)])
e1 = [v for v in LA if v != 1]
write('la_e1_r22.txt', [e1])
reps = [v ^ 1 if v & 1 else v for v in e1]
write('la_e1_r22_reps.txt', [reps])
print('  values of la_e1_r22_reps.txt that equal another value:', sorted(v for v in set(reps) if reps.count(v) > 1))
write('la_e12_r21.txt', [[v for v in LA if v not in (1, 2)]])
write('la_e124_r20.txt', [[v for v in LA if v not in (1, 2, 4)]])
