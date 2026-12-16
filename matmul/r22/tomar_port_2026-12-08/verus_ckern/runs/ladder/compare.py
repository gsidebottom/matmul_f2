# Compare the lines of the ladder's record with the earlier record of the entry point on the same classes.
# usage: python3 cmp_ladder.py LADDER_LOG ENTRY_LOG
import re, sys
old = {}
for l in open(sys.argv[2]):
    m = re.match(r'[eh](\d+): .*\| nodes leaves check (\d+) (\d+) ([0-9a-f]+) \| refuted sat over kernel-nodes (\d+) (\d+) (\d+) (\d+) \|', l)
    if m:
        old[int(m.group(1))] = (int(m.group(2)), int(m.group(3)), m.group(4), int(m.group(5)), int(m.group(8)), int(m.group(6)), int(m.group(7)))
new = {}; mono = 0; by2 = []; dims = {}; mdims = {}
tot = [0, 0, 0]
for l in open(sys.argv[1]):
    m = re.match(r'class (\d+) \(dimension (\d+)\): R (\d+), (\d+) rows: RAISED: bound (\d+) \(RR (\d+), table (\d+)\); search nodes (\d+) leaves (\d+) check value ([0-9a-f]+), (\d+) refuted, (\d+) kernel nodes', l)
    if m:
        c, d, r, b, rr, tb = (int(m.group(i)) for i in (1, 2, 3, 5, 6, 7))
        new[c] = (int(m.group(8)), int(m.group(9)), m.group(10), int(m.group(11)), int(m.group(12)))
        assert b == r + 1 == tb and rr < tb, l
        if tb - rr != 1: by2.append((c, rr, tb))
        dims[d] = dims.get(d, 0) + 1
        for i, g in enumerate((8, 9, 12)): tot[i] += int(m.group(g))
        continue
    m = re.match(r'class (\d+) \(dimension (\d+)\): BOUND BY MONOTONICITY from class (\d+) \(dimension (\d+)\): bound (\d+) \(RR (\d+), table (\d+)\)', l)
    if m:
        mono += 1
        assert int(m.group(5)) == int(m.group(7)) > int(m.group(6)) and int(m.group(4)) > int(m.group(2)), l
        mdims[int(m.group(2))] = mdims.get(int(m.group(2)), 0) + 1
        if int(m.group(7)) - int(m.group(6)) != 1: by2.append((int(m.group(1)), int(m.group(6)), int(m.group(7))))
print('raised by their IPs:', len(new), 'by dimension', sorted(dims.items()), '; by monotonicity:', mono, 'by dimension', sorted(mdims.items()))
print('raised by more than 1 over the bound of RR (class, RR, table):', by2)
missing = [c for c in new if c not in old]
diff = [c for c in new if c in old and old[c][:5] != new[c]]
print('classes compared with the earlier record:', len(new) - len(missing), '; not in it:', missing, '; different:', diff)
print('totals of the ladder: search nodes', tot[0], 'leaves', tot[1], 'kernel nodes', tot[2])
print('earlier record of these classes: search nodes', sum(old[c][0] for c in new), 'leaves', sum(old[c][1] for c in new), 'kernel nodes', sum(old[c][4] for c in new), '; leaves with a scheme', sum(old[c][5] for c in new), '; leaves over the first node limit', sum(old[c][6] for c in new))
