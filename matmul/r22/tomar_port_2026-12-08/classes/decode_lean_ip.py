#!/usr/bin/env python3
"""decode_lean_ip.py: the coset IPs of Tomar's raised classes, read from the Lean constants of his repository
rank333-f2 and written in the text format that ipenum reads (his `ipns`).

His text instances exist only for the 21 large classes (rank333-f2-kernel, inputs/e1g/ip_classes.tar.zst).  The
other 66 enumerated classes exist as Lean constants:

  e-classes (57: 36 of dimension 4, 21 of dimension 5)
    lean/E1/IP_e<c>.lean    R, N, VT (label vectors), UB (label bounds), GP (the group), Em (the points of E)
    lean/RT/Tab_e<c>.lean   the row table: one 128-bit entry per subspace U with E < U < A
    slot_e<c>.bin           (data archive) per entry: label mask, reversed mask, capacity; checked here bit for bit
                            against the row table, as his Lean file E1/SL_e<c>.lean does
  h-classes (30: the 21 large classes and 9 small planes)
    lean/HCap/IP_h<c>.lean  R, N, VT, UB, Em
    h<c>_g_sl.bin           (data archive) the rows of the IP as slots
    h<c>_g_gp.bin           (data archive) the group, padded with the identity

The data archive is rank333-f2-v1.0-data-lean.tar.zst of Zenodo record 23236154; --data names a directory that
holds its `data/lean/<md5>/<file>` members.  Every file read from it is checked against data/lean/INDEX.tsv of the
git clone (sha256).

Formats (lean/E1/Check.lean, lean/RT/Defs.lean, lean/RT/Load.lean of rank333-f2):
  VT     9 bits a label: the representative of the coset, labels in his order o_tighta
  UB     128 bits a label: how often the label can occur
  GP     896 bits a group element, 7 bits a label: the image of the label
  entry  [4] d, nine 9-bit vectors (d of a basis of U, then 9 - d of a basis of the annihilator of U), [5] cap
  slot   264 bits, 33 bytes little-endian: [127] label mask, [127] the mask reversed (label l at bit 126 - l),
         [5] cap.  The bits of the labels N..126 are set in every mask.

Output for class c, in OUT/c<c>/: ipns, eb (the basis of E and R), o_tighta (the identity: the Lean labels are
already in his order).  The labels of the output are the Lean labels.

usage: decode_lean_ip.py --clone ~/projects/rank333-f2 --data DIR --out OUT [--no-slots] e303 h422 ...
       decode_lean_ip.py ... --compare TEXTDIR h460 ...   also compare with his text instance TEXTDIR/c<c>/
       (run it as python3 -I: it reads downloaded files)
"""
import hashlib
import os
import re
import sys

M127 = (1 << 127) - 1
M128 = (1 << 128) - 1


def die(msg):
    sys.exit("decode_lean_ip: " + msg)


def consts(txt):
    """the `def X : Nat := <literal>` constants of a Lean file"""
    out = {}
    for m in re.finditer(r"^def (\w+) : Nat := (0x[0-9a-fA-F]+|\d+)\s*$", txt, re.M):
        out[m.group(1)] = int(m.group(2), 16) if m.group(2).startswith("0x") else int(m.group(2))
    return out


def par(x):
    return bin(x).count("1") & 1


def span(vs):
    s = {0}
    for v in vs:
        s |= {x ^ v for x in s}
    return s


def rank(vs):
    piv = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h not in piv:
                piv[h] = v
                break
            v ^= piv[h]
    return len(piv)


class Index:
    """data/lean/INDEX.tsv of the clone: path -> (bytes, sha256)"""

    def __init__(self, clone):
        self.d = {}
        with open(os.path.join(clone, "data/lean/INDEX.tsv")) as f:
            next(f)
            for line in f:
                p, n, h = line.rstrip("\n").split("\t")
                self.d[p] = (int(n), h)

    def read(self, data, path):
        if path not in self.d:
            die(f"{path} is not in INDEX.tsv")
        b = open(os.path.join(data, path), "rb").read()
        n, h = self.d[path]
        if len(b) != n or hashlib.sha256(b).hexdigest() != h:
            die(f"{path}: size or sha256 differs from INDEX.tsv")
        return b


def slots_of(b):
    """the 264-bit entries of a slot file"""
    if len(b) % 33:
        die("a slot file whose size is not a multiple of 33 bytes")
    return [int.from_bytes(b[i:i + 33], "little") for i in range(0, len(b), 33)]


def common(K, txt, what):
    R, N = K["R"], K["N"]
    if not (0 < N <= 127):
        die(f"{what}: N = {N}")
    vt = [(K["VT"] >> (9 * l)) & 511 for l in range(N)]
    if K["VT"] >> (9 * N):
        die(f"{what}: VT has fields past N")
    ub = [(K["UB"] >> (128 * l)) & M128 for l in range(N)]
    if K["UB"] >> (128 * N):
        die(f"{what}: UB has fields past N")
    if [(K["UBR"] >> (128 * (126 - l))) & M128 for l in range(N)] != ub:
        die(f"{what}: UBR is not UB reversed")
    m = re.search(r"E = \[([0-9, ]+)\]", txt)
    if not m:
        die(f"{what}: no basis of E in the header")
    eb = [int(x) for x in m.group(1).split(",")]
    E = span(eb)
    if len(E) != 1 << len(eb):
        die(f"{what}: the basis of E is dependent")
    if {v for v in range(512) if (K["Em"] >> v) & 1} != E or K["Em"] >> 512:
        die(f"{what}: Em is not the point mask of the span of the header's basis")
    # DOM: the nonzero functionals that vanish on E, as a 512-bit mask
    perp = {w for w in range(1, 512) if all(not par(w & e) for e in eb)}
    if {v for v in range(512) if (K["DOM"] >> v) & 1} != perp:
        die(f"{what}: DOM is not the set of nonzero functionals that vanish on E")
    # the labels are the nonzero cosets of E, each once
    if N != (1 << (9 - len(eb))) - 1:
        die(f"{what}: N = {N} is not the number of nonzero cosets of E")
    cos = {}
    for l, v in enumerate(vt):
        key = min(v ^ e for e in E)
        if key == 0 or key in cos:
            die(f"{what}: label {l} is in E or repeats a coset")
        cos[key] = l
    # LB / LBR: bit plane i holds the labels whose vector has bit i
    for i in range(9):
        p = (K["LB"] >> (128 * i)) & M128
        q = (K["LBR"] >> (128 * i)) & M128
        if p != sum(1 << l for l in range(N) if (vt[l] >> i) & 1):
            die(f"{what}: LB plane {i} differs from VT")
        if q != sum(1 << (126 - l) for l in range(N) if (vt[l] >> i) & 1):
            die(f"{what}: LBR plane {i} differs from VT")
    return dict(R=R, N=N, vt=vt, ub=ub, eb=eb, E=E, coset=cos)


def lpar(planes, x):
    acc = 0
    for i in range(9):
        if (x >> i) & 1:
            acc ^= (planes >> (128 * i)) & M127
    return acc


def load_e(c, clone, data, idx, use_slots):
    what = f"e{c}"
    txt = open(os.path.join(clone, f"lean/E1/IP_e{c}.lean")).read()
    K = consts(txt)
    I = common(K, txt, what)
    N, vt = I["N"], I["vt"]
    # the group: 16 fields of 896 bits
    if K["GP"] >> (896 * 16):
        die(f"{what}: GP has more than 16 elements")
    I["perms"] = [[(K["GP"] >> (896 * g + 7 * l)) & 127 for l in range(N)] for g in range(16)]
    for g in range(16):
        if ((K["GP"] >> (896 * g)) & ((1 << 896) - 1)) >> (7 * N):
            die(f"{what}: GP element {g} has fields past N")
    # the row table
    ttxt = open(os.path.join(clone, f"lean/RT/Tab_e{c}.lean")).read()
    T = consts(ttxt)
    if T["R"] != I["R"]:
        die(f"{what}: the row table is for R = {T['R']}")
    nrows = T["N"]
    nch = (nrows + 255) // 256
    rows = []
    entries = []
    for i in range(nrows):
        e = (T[f"C{i // 256}"] >> (128 * (i % 256))) & M128
        entries.append(e)
        d = e % 16
        v = [(e >> (4 + 9 * j)) & 511 for j in range(9)]
        cap = (e >> 85) % 32
        U = span(v[:d])
        if len(U) != 1 << d:
            die(f"{what}: entry {i}: dependent basis")
        if U != {x for x in range(512) if all(not par(x & w) for w in v[d:])}:
            die(f"{what}: entry {i}: the span is not the common kernel of the dual vectors")
        if not I["E"] <= U:
            die(f"{what}: entry {i}: U does not contain E")
        labs = [l for l in range(N) if vt[l] in U]
        if len(labs) != (1 << (d - len(I["eb"]))) - 1:
            die(f"{what}: entry {i}: wrong number of labels")
        rows.append((d, cap, labs))
    for k in range(nch, 1 << 12):
        if f"C{k}" in T:
            die(f"{what}: the row table has chunks past its length")
    I["rows"] = rows
    # every subspace U with E < U < A must have its entry, once
    seen = {frozenset(r[2]) for r in rows}
    if len(seen) != len(rows):
        die(f"{what}: a subspace has two entries")
    I["slot_check"] = "not read"
    if use_slots:
        m = re.search(r'#rttablew E1\.SL_e%s "(data/lean/[0-9a-f]+/slot_e%s\.bin)" (\d+) 264' % (c, c),
                      open(os.path.join(clone, f"lean/E1/SL_e{c}.lean")).read())
        if not m:
            die(f"{what}: no slot table in SL_e{c}.lean")
        sl = slots_of(idx.read(data, m.group(1)))
        if len(sl) < nrows:
            die(f"{what}: the slot table is shorter than the row table")
        for i, e in enumerate(entries):
            d = e % 16
            ma, mr = M127, M127
            for j in range(9 - d):
                w = (e >> (4 + 9 * (d + j))) & 511
                ma &= M127 ^ lpar(K["LB"], w)
                mr &= M127 ^ lpar(K["LBR"], w)
            want = ma | (mr << 127) | (((e >> 85) % 32) << 254)
            if sl[i] != want:
                die(f"{what}: slot {i} differs from the row table entry")
            # and the mask is the row decoded above, with the bits of the labels N..126 set
            if ma != sum(1 << l for l in rows[i][2]) | (M127 >> N << N):
                die(f"{what}: slot {i}: the mask is not the row's label set")
        if any(sl[nrows:]):
            die(f"{what}: nonzero slots past the row table")
        I["slot_check"] = f"{nrows} slots equal the row table, {len(sl) - nrows} zero slots after them"
    return I


def load_h(c, clone, data, idx):
    what = f"h{c}"
    txt = open(os.path.join(clone, f"lean/HCap/IP_h{c}.lean")).read()
    K = consts(txt)
    I = common(K, txt, what)
    N, vt, dimE = I["N"], I["vt"], len(I["eb"])
    m = re.search(r'#rttablew E1G\.GP_h%s "(data/lean/[0-9a-f]+/h%s_g_gp\.bin)" (\d+) 896' % (c, c), txt)
    if not m:
        die(f"{what}: no group table in IP_h{c}.lean")
    gb = idx.read(data, m.group(1))
    if len(gb) % 112:
        die(f"{what}: a group file whose size is not a multiple of 112 bytes")
    perms = []
    for i in range(0, len(gb), 112):
        g = int.from_bytes(gb[i:i + 112], "little")
        if g >> (7 * N):
            die(f"{what}: a group element with fields past N")
        perms.append([(g >> (7 * l)) & 127 for l in range(N)])
    I["perms"] = perms
    m = re.search(r'#rttablew E1G\.SL_h%s "(data/lean/[0-9a-f]+/h%s_g_sl\.bin)" (\d+) 264' % (c, c),
                  open(os.path.join(clone, f"lean/HCap/SL_h{c}.lean")).read())
    if not m:
        die(f"{what}: no slot table in SL_h{c}.lean")
    sl = slots_of(idx.read(data, m.group(1)))
    n = len(sl)
    while n and sl[n - 1] == 0:
        n -= 1
    if any(s == 0 for s in sl[:n]):
        die(f"{what}: a zero slot inside the table")
    rows = []
    for i in range(n):
        s = sl[i]
        ma, mr, cap = s & M127, (s >> 127) & M127, (s >> 254) & 31
        if s >> 259:
            die(f"{what}: slot {i} has bits past the capacity")
        if ma >> N != M127 >> N:
            die(f"{what}: slot {i}: the bits of the labels N..126 are not all set")
        labs = [l for l in range(N) if (ma >> l) & 1]
        if mr != sum(1 << (126 - l) for l in range(127) if (ma >> l) & 1):
            die(f"{what}: slot {i}: the second mask is not the first reversed")
        k = (len(labs) + 1).bit_length() - 1
        if len(labs) + 1 != 1 << k or k == 0:
            die(f"{what}: slot {i}: {len(labs)} labels is not a subspace")
        # the labels with zero are a subspace of A/E
        U = span([vt[l] for l in labs] + I["eb"])
        if len(U) != 1 << (k + dimE) or [l for l in range(N) if vt[l] in U] != labs:
            die(f"{what}: slot {i}: the labels are not the cosets of a subspace")
        rows.append((dimE + k, cap, labs))
    I["rows"] = rows
    I["slot_check"] = f"{n} slots, {len(sl) - n} zero slots after them"
    return I


def self_checks(I, what):
    """the label bounds and the family of rows are invariant under every listed permutation; the list is a group"""
    N, perms, ub = I["N"], I["perms"], I["ub"]
    uniq = sorted({tuple(p) for p in perms})
    ident = tuple(range(N))
    if ident not in uniq:
        die(f"{what}: the identity is not in the group table")
    S = set(uniq)
    for p in uniq:
        if sorted(p) != list(range(N)):
            die(f"{what}: a group element is not a permutation of the labels")
    for p in uniq:
        for q in uniq:
            if tuple(p[q[l]] for l in range(N)) not in S:
                die(f"{what}: the group table is not closed under composition")
    fam = {}
    for d, cap, labs in I["rows"]:
        key = frozenset(labs)
        fam[key] = min(cap, fam.get(key, 99))
    for p in uniq:
        if any(ub[l] != ub[p[l]] for l in range(N)):
            die(f"{what}: a group element moves a label bound")
        for key, cap in fam.items():
            if fam.get(frozenset(p[l] for l in key)) != cap:
                die(f"{what}: the family of rows is not invariant under the group")
    I["group_order"] = len(uniq)
    I["uniq_perms"] = uniq
    I["fam"] = fam
    # UB is the capacity of the label's one-label row; a larger row can bound the label below it
    lower = 0
    for l in range(N):
        if fam.get(frozenset([l])) != ub[l]:
            die(f"{what}: UB of label {l} is not the capacity of its one-label row")
        lower += min(cap for key, cap in fam.items() if l in key) < ub[l]
    I["ub_lower"] = lower


def write(I, out, c):
    d = os.path.join(out, f"c{c}")
    os.makedirs(d, exist_ok=True)
    N = I["N"]
    with open(os.path.join(d, "ipns"), "w") as f:
        f.write(f"R {I['R']} N {N}\n")
        f.write(" ".join(map(str, I["vt"])) + " \n")
        for dim, cap, labs in I["rows"]:
            f.write(f"C {dim} {cap} {len(labs)} " + " ".join(map(str, labs)) + "\n")
        f.write(f"G {len(I['uniq_perms'])}\n")
        for p in I["uniq_perms"]:
            f.write(" ".join(map(str, p)) + " \n")
    with open(os.path.join(d, "eb"), "w") as f:
        f.write(",".join(map(str, I["eb"])) + f" {I['R']}\n")
    with open(os.path.join(d, "o_tighta"), "w") as f:
        f.write(" ".join(map(str, range(N))) + "\n")


def compare(I, tdir, c):
    """his text instance: the same labels, label bounds, rows and group, through his order o_tighta"""
    what = f"h{c}"
    d = os.path.join(tdir, f"c{c}")
    lines = open(os.path.join(d, "ipns")).read().split("\n")
    head = lines[0].split()
    order = [int(x) for x in open(os.path.join(d, "o_tighta")).read().split()]
    eb = open(os.path.join(d, "eb")).read().split()
    N = I["N"]
    if head != ["R", str(I["R"]), "N", str(N)]:
        return f"{what}: header {head}"
    if [int(x) for x in eb[0].split(",")] != I["eb"] or int(eb[1]) != I["R"]:
        return f"{what}: eb differs"
    tv = [int(x) for x in lines[1].split()]
    if sorted(order) != list(range(N)):
        return f"{what}: o_tighta is not a permutation"
    if [tv[order[j]] for j in range(N)] != I["vt"]:
        return f"{what}: label vectors differ"
    trows, tub, perms = {}, {}, set()
    i = 2
    nC = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("C "):
            v = [int(x) for x in ln[2:].split()]
            nC += 1
            key = frozenset(v[3:])
            if len(key) != v[2]:
                return f"{what}: a text row with a wrong count"
            if key in trows and trows[key] != (v[0], v[1]):
                return f"{what}: a text row twice with different values"
            trows[key] = (v[0], v[1])
        elif ln.startswith("G "):
            ng = int(ln[2:])
            for k in range(ng):
                perms.add(tuple(int(x) for x in lines[i + 1 + k].split()))
            i += ng
        elif ln.strip():
            return f"{what}: unknown text line"
        i += 1
    # the decoded rows, in his labels
    mine = {}
    for dim, cap, labs in I["rows"]:
        key = frozenset(order[l] for l in labs)
        if key in mine and mine[key] != (dim, cap):
            return f"{what}: a decoded row twice with different values"
        mine[key] = (dim, cap)
    if mine != trows:
        return f"{what}: rows differ ({len(mine)} decoded, {len(trows)} in the text)"
    if len(I["rows"]) != nC:
        return f"{what}: {len(I['rows'])} slots, {nC} text rows"
    for l in range(N):
        one = trows.get(frozenset([order[l]]))
        if one is None or one[1] != I["ub"][l]:
            return f"{what}: the bound of label {l} differs from the text's one-label row"
    inv = [0] * N
    for j in range(N):
        inv[order[j]] = j
    mp = {tuple(order[p[inv[t]]] for t in range(N)) for p in I["uniq_perms"]}
    tp = perms | {tuple(range(N))}
    if mp != tp:
        return f"{what}: groups differ ({len(mp)} decoded, {len(tp)} in the text)"
    return None


def main():
    a = sys.argv[1:]
    opt = {"--clone": os.path.expanduser("~/projects/rank333-f2"), "--data": None, "--out": None, "--compare": None}
    use_slots = True
    names = []
    i = 0
    while i < len(a):
        if a[i] in opt:
            opt[a[i]] = a[i + 1]
            i += 2
        elif a[i] == "--no-slots":
            use_slots = False
            i += 1
        else:
            names.append(a[i])
            i += 1
    clone = opt["--clone"]
    idx = Index(clone)
    bad = 0
    for nm in names:
        kind, c = nm[0], nm[1:]
        if kind == "e":
            I = load_e(c, clone, opt["--data"], idx, use_slots and opt["--data"] is not None)
        elif kind == "h":
            I = load_h(c, clone, opt["--data"], idx)
        else:
            die(f"unknown class name {nm}")
        self_checks(I, nm)
        msg = ""
        if opt["--compare"]:
            r = compare(I, opt["--compare"], c)
            msg = " | text instance: " + ("EQUAL" if r is None else "DIFFERS: " + r)
            bad += r is not None
        if opt["--out"]:
            write(I, opt["--out"], c)
        hist = {}
        for l in range(I["N"]):
            hist[I["ub"][l]] = hist.get(I["ub"][l], 0) + 1
        print(f"{nm}: dim E {len(I['eb'])} R {I['R']} N {I['N']} rows {len(I['rows'])} group {I['group_order']} "
              f"label bounds {dict(sorted(hist.items()))} ({I['ub_lower']} labels bounded lower by a larger row) | slots: {I['slot_check']}{msg}")
    if bad:
        sys.exit(1)


main()
