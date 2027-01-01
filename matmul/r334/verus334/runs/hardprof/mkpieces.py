# mkpieces.py OPEN_LEAVES OUT SEED NLEAVES PERLEAF LO HI [DEPTH]: pieces for prof.rs from the records of exp/oneleaf
# (open_leaves/leaf<k>.log of the raise of class 619, read only).  Takes NLEAVES decided leaves at random and from each
# up to PERLEAF recorded subtrees at DEPTH (default 1) with LO..HI nodes, drawn with weight = nodes (so the sample is
# one of nodes, not of subtrees, within that size range).  Also prints how the recorded nodes split by size.
import sys, os, re, random
O, out, seed, nl, per, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7])
depth = int(sys.argv[8]) if len(sys.argv) > 8 else 1
rnd = random.Random(seed)
leaves = []
for f in sorted(os.listdir(O)):
    m = re.match(r'leaf(\d+)\.log$', f)
    if not m: continue
    k = int(m.group(1)); o = f"{O}/leaf{k}.out"
    if not os.path.exists(o) or not open(o).readline().startswith('UNSAT'): continue
    leaves.append(k)
rnd.shuffle(leaves)
lines = []; tot_in = 0; tot_all = 0; used = 0
for k in leaves:
    if used >= nl: break
    hdr = None; cand = []
    for l in open(f"{O}/leaf{k}.log"):
        if l.startswith('# leaf '):
            hdr = l.split()[2:]; hdr = hdr[:hdr.index('pairsym')]
        elif l.startswith('D '):
            w = l.split(); d = int(w[1]); n = int(w[-1])
            if d != depth: continue
            tot_all += n
            if lo <= n <= hi: cand.append((w[2:2 + 3 * d], n)); tot_in += n
    if hdr is None or not cand: continue
    used += 1
    pick = set()
    for _ in range(per):
        r = rnd.random() * sum(n for i, (_, n) in enumerate(cand) if i not in pick)
        for i, (p, n) in enumerate(cand):
            if i in pick: continue
            r -= n
            if r <= 0: pick.add(i); break
    for i in sorted(pick):
        p, n = cand[i]
        lines.append(f"leaf{k} | {' '.join(hdr)} | {' '.join(p)} | {n}")
open(out, 'w').write('\n'.join(lines) + '\n')
print(f"{len(lines)} pieces from {used} leaves, {sum(int(l.split('|')[-1]) for l in lines):.3e} nodes; in the leaves read, depth-{depth} subtrees in {lo:.0e}..{hi:.0e} hold {tot_in:.3e} of {tot_all:.3e} recorded nodes at that depth")
