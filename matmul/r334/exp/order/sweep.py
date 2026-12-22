# sweep.py IP L NCAND SEED OUT: random basis orders for the IP (the labels sorted by their coordinates in a random basis
# of the quotient space), each run with the search (ENUM, default ../../lp/lineenum9vrf; the folder ord/ must exist);
# a line of OUT: seed, number | the basis | the caps of the subspaces of its first 3, 7, 15 and 31 labels and of the two
# other hyperplanes through the first 15 | nodes, leaves, LP calls, seconds
import sys, random, subprocess, os, re, time
ip, Lr, ncand, seed, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
T = open(ip).read().split('\n')
N = int(T[0].split()[3]); vecs = [int(x) for x in T[1].split()]
rows = {}
for ln in T[2:]:
    p = ln.split()
    if not p or p[0] != 'C': continue
    k, cap, n = int(p[1]), int(p[2]), int(p[3]); ls = [int(x) for x in p[4:4 + n]]
    if n > 1: rows[frozenset(ls)] = cap
bits = sorted({b for v in vecs for b in range(9) if (v >> b) & 1})
co = [sum(((v >> b) & 1) << i for i, b in enumerate(bits)) for v in vecs]
lab = {c: l for l, c in enumerate(co)}
def rank6(m):
    m = list(m); r = 0
    for c in range(6):
        p = next((i for i in range(r, len(m)) if (m[i] >> c) & 1), None)
        if p is None: continue
        m[r], m[p] = m[p], m[r]
        for i in range(len(m)):
            if i != r and (m[i] >> c) & 1: m[i] ^= m[r]
        r += 1
    return r
def order_of(M):
    key = lambda l: sum((bin(M[i] & co[l]).count('1') & 1) << i for i in range(6))
    return sorted(range(N), key=lambda l: (key(l), l))
def capset(labels): return rows.get(frozenset(labels), -1)
def feats(M, o):
    # caps of V2..V5 (prefixes), and of the two other hyperplanes through V4 and V3-extensions
    f = [capset(o[:n]) for n in (3, 7, 15, 31)]
    key = lambda l: sum((bin(M[i] & co[l]).count('1') & 1) << i for i in range(6))
    W1 = [l for l in range(N) if (key(l) >> 4) & 1 == 0]                      # ker M[4]
    W2 = [l for l in range(N) if ((key(l) >> 4) ^ (key(l) >> 5)) & 1 == 0]    # ker (M[4] + M[5])
    return f + [capset(W1), capset(W2)]
rng = random.Random(seed)
env = dict(os.environ, INHTAU='0.5', WARMX='1', WXI='1e-8', FREEX='1', SKIPX='2')
out = open(outp, 'a')
for c in range(ncand):
    while True:
        M = [rng.randrange(1, 64) for _ in range(6)]
        if rank6(M) == 6: break
    o = order_of(M)
    f = feats(M, o)
    of = 'ord/sw_%d_%d.txt' % (seed, c)
    open(of, 'w').write(' '.join(map(str, o)) + '\n')
    t = time.time()
    r = subprocess.run([os.environ.get('ENUM', '../../lp/lineenum9vrf'), ip, '--order', of, '--lp', '1', str(Lr - 1), '--sepmode', '1', '--inherit', '1', '--lpadd', '10', '--sibk', '4',
                        '--threads', '2', '--seed', '1', '--frontier', '3', '--out', '/dev/null'], env=env, capture_output=True, text=True, timeout=600)
    txt = r.stdout + r.stderr
    m = re.search(r'depth hist: ([0-9 ]+)', txt); nodes = sum(int(x) for x in m.group(1).split()) if m else -1
    lv = re.search(r'DONE frontier run leaves (\d+)', txt); leaves = int(lv.group(1)) if lv else -1
    lp = re.search(r'warm LPs (\d+)', txt); lps = int(lp.group(1)) if lp else -1
    out.write('%d %d | M %s | caps %s | nodes %d leaves %d lps %d secs %.1f\n' % (seed, c, ' '.join(map(str, M)), ' '.join(map(str, f)), nodes, leaves, lps, time.time() - t)); out.flush()
