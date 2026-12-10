#!/usr/bin/env python3
"""Split sets of 22 matrices by condition (d) of Tomar's Definition 6.1:
does some line of the orbit of L_0 (441 lines) hold two or more elements of the set?

usage: split_by_linecap.py LINES441 SETS OUT_PREFIX [MAX_PER_FILE] [SEED]
writes OUT_PREFIX.ok.txt (no such line) and OUT_PREFIX.viol.txt (at least one)
"""
import random
import sys


def rank3(a):
    rows = [(a >> (3 * i)) & 7 for i in range(3)]
    r = 0
    for bit in (4, 2, 1):
        piv = None
        for i in range(r, 3):
            if rows[i] & bit:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(3):
            if i != r and rows[i] & bit:
                rows[i] ^= rows[r]
        r += 1
    return r


def main():
    lines_file, sets_file, prefix = sys.argv[1], sys.argv[2], sys.argv[3]
    cap = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    lines = []
    for ln in open(lines_file):
        v = [int(x) for x in ln.split()]
        if len(v) == 5 and v[0] == 2:
            lines.append(frozenset(v[2:]))
    assert len(lines) == 441, len(lines)
    by_elem = {}
    for i, l in enumerate(lines):
        for x in l:
            by_elem.setdefault(x, []).append(i)
    rk = [0] + [rank3(a) for a in range(1, 512)]
    ok, viol = [], []
    types_ok, types_viol, nviol_hist = {}, {}, {}
    for ln in open(sets_file):
        f = [int(x) for x in ln.split()]
        if len(f) != 22:
            continue
        cnt = {}
        for x in f:
            for i in by_elem.get(x, ()):
                cnt[i] = cnt.get(i, 0) + 1
        nv = sum(1 for c in cnt.values() if c >= 2)
        n1 = sum(1 for x in f if rk[x] == 1)
        n2 = sum(1 for x in f if rk[x] == 2)
        t = (n1, n2, 22 - n1 - n2)
        if nv == 0:
            ok.append(ln)
            types_ok[t] = types_ok.get(t, 0) + 1
        else:
            viol.append(ln)
            types_viol[t] = types_viol.get(t, 0) + 1
            nviol_hist[nv] = nviol_hist.get(nv, 0) + 1
    print(f"sets {len(ok) + len(viol)}: {len(ok)} respect the line cap, {len(viol)} break it "
          f"({100.0 * len(viol) / max(1, len(ok) + len(viol)):.1f}%)")
    print("lines broken per breaking set:", dict(sorted(nviol_hist.items())))
    print("types (rank one, two, three) of the sets that respect it:", dict(sorted(types_ok.items())))
    print("types of the sets that break it:", dict(sorted(types_viol.items())))
    rng = random.Random(seed)
    for name, lst in (("ok", ok), ("viol", viol)):
        if len(lst) > cap:
            lst = rng.sample(lst, cap)
        with open(f"{prefix}.{name}.txt", "w") as fo:
            fo.writelines(lst)
        print(f"wrote {len(lst)} sets to {prefix}.{name}.txt")


main()
