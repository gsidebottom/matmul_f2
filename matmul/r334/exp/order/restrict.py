# restrict.py IP SEED Z OUT: the IP with Z random labels forbidden (cap 0); prints the forbidden labels
import sys, random
ip, seed, z, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
T = open(ip).read().split('\n')
N = int(T[0].split()[3])
Z = sorted(random.Random(seed).sample(range(N), z))
g = next(i for i, l in enumerate(T) if l.startswith('G'))
T[g:g] = ['C 4 0 1 %d' % l for l in Z]
open(out, 'w').write('\n'.join(T))
print(' '.join(map(str, Z)))
