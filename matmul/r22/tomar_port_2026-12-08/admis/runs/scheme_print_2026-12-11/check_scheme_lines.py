# check_scheme_lines.py FILE: reads the SCHEME lines that admis prints and checks each scheme from the text alone:
# a term is a:b:c, each factor 9 characters, character 3r+s = entry (r,s); the check is IsDecomp of Tomar's
# lean/RootSound/Tensor.lean: sum_s a_s(i,j) b_s(j',k) c_s(k',i') = [j = j' and k = k' and i = i'] over F2.
import sys
def entry(f, r, s):
    return int(f[3 * r + s])
n = ok = 0
for line in open(sys.argv[1]):
    if not line.startswith('SCHEME'):
        continue
    n += 1
    terms = [t.split(':') for t in line.split(': ', 1)[1].split()]
    good = all(len(t) == 3 and all(len(f) == 9 and set(f) <= {'0', '1'} for f in t) for t in terms)
    for i in range(3):
        for j in range(3):
            for j2 in range(3):
                for k in range(3):
                    for k2 in range(3):
                        for i2 in range(3):
                            s = 0
                            for a, b, c in terms:
                                s ^= entry(a, i, j) & entry(b, j2, k) & entry(c, k2, i2)
                            good = good and s == int(j == j2 and k == k2 and i == i2)
    ok += good
    codes = sorted(sum(int(a[p]) << p for p in range(9)) for a, b, c in terms)
    print('scheme', n, ':', len(terms), 'terms, IsDecomp from the text:', 'ok' if good else 'FAILED', '; first factors:', codes)
print('schemes', n, 'ok', ok)
