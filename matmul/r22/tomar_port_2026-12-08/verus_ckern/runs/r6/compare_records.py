# The counts of the long run of stage R6 (run_1218_205354.out) against the earlier records:
# - each raise of the ladder against runs/speed/ipenum_queue_step3.txt (the 66 small classes, class 460 and the point,
#   with the code of step 3: the nodes too) or runs/ipenum_entry/theorem_large.log (the large classes, 2026-12-15);
# - each box against runs/main/summary.txt (stage R5);
# - the time of the eight classes whose long jobs ran unsplit, against the runs through the entry point
#   (runs/ipenum_entry/theorem_small_point.log of 2026-12-14 and theorem_large.log of 2026-12-15).
# Usage: python3 runs/r6/compare_records.py [VERUS_CKERN_DIR]
import os, re, sys
V = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
out = open(V + '/runs/r6/run_1218_205354.out').read().splitlines()
CNT = r'nodes (\d+) leaves (\d+) check value ([0-9a-f]{16}); (\d+) refuted, (\d+) SATISFIABLE, (\d+) over the node limit; (\d+) kernel nodes; jobs (\d+) \(([0-9.]+) s, ([0-9.]+) s in all\)'
def cnt(line):
    m = re.search(CNT, line)
    if not m:
        return None
    g = m.groups()
    return dict(nodes=int(g[0]), leaves=int(g[1]), check=g[2], refuted=int(g[3]), sat=int(g[4]), over=int(g[5]), kn=int(g[6]), jobs=int(g[7]), t=float(g[8]), tall=float(g[9]))
rec = {}
large = {}
for line in open(V + '/runs/speed/ipenum_queue_step3.txt'):
    m = re.match(r'^([ehc]\d+|point): .*\| nodes leaves check (\d+) (\d+) ([0-9a-f]{16}) \| refuted sat over kernel-nodes (\d+) (\d+) (\d+) (\d+)', line)
    if m:
        name = m.group(1); cls = 492 if name == 'point' else int(name[1:])
        assert cls not in rec
        rec[cls] = dict(src='step3', nodes=int(m.group(2)), leaves=int(m.group(3)), check=m.group(4), refuted=int(m.group(5)), sat=int(m.group(6)), over=int(m.group(7)), kn=int(m.group(8)))
for line in open(V + '/runs/ipenum_entry/theorem_large.log'):
    m = re.match(r'^c(\d+): .*\| leaves refuted sat over kernel-nodes (\d+) (\d+) (\d+) (\d+) (\d+) \|.*\| nodes check (\d+) ([0-9a-f]{16}).*real ([0-9.]+) s', line)
    if m:
        cls = int(m.group(1))
        large[cls] = dict(src='large', leaves=int(m.group(2)), refuted=int(m.group(3)), sat=int(m.group(4)), over=int(m.group(5)), kn=int(m.group(6)), nodes=int(m.group(7)), check=m.group(8), real=float(m.group(9)))
small14 = {}
for line in open(V + '/runs/ipenum_entry/theorem_small_point.log'):
    m = re.match(r'^e(\d+): .*real ([0-9.]+) s', line)
    if m:
        small14[int(m.group(1))] = float(m.group(2))
for cls, r in large.items():
    if cls in rec:
        both = [k for k in ['leaves', 'check', 'refuted', 'sat', 'over', 'kn'] if rec[cls][k] != r[k]]
        print('c%d is in both records: %s' % (cls, 'equal counts' if not both else 'DIFFERENT ' + str(both)))
    else:
        rec[cls] = r
print('records: %d IPs (%d of step 3, %d large)' % (len(rec), sum(1 for r in rec.values() if r['src'] == 'step3'), sum(1 for r in rec.values() if r['src'] == 'large')))
raised = mono = bad = 0; seen = set(); ladder_leaves = 0
for line in out:
    m = re.match(r'^step (\d+) ([cm])(\d+): ', line)
    if not m:
        continue
    if m.group(2) == 'm':
        assert 'BOUND BY MONOTONICITY' in line, line[:120]; mono += 1; continue
    cls = int(m.group(3)); c = cnt(line)
    assert 'RAISED' in line and c, line[:160]
    raised += 1; seen.add(cls); ladder_leaves += c['leaves']
    r = rec.get(cls)
    if r is None:
        print('NO RECORD c%d' % cls); bad += 1; continue
    keys = ['leaves', 'check', 'refuted', 'sat', 'over', 'kn'] + (['nodes'] if r['src'] == 'step3' else [])
    diff = [k for k in keys if r[k] != c[k]]
    if diff:
        bad += 1; print('DIFFERENT c%d %s: %s' % (cls, r['src'], ', '.join('%s %s vs %s' % (k, c[k], r[k]) for k in diff)))
print('ladder: %d raised, %d by monotonicity, %d differ from the records; leaves %d' % (raised, mono, bad, ladder_leaves))
print('records not in the ladder: %s' % sorted(set(rec) - seen))
slow = [303, 321, 455, 465, 472, 485, 487, 490]
print('the eight classes whose long jobs ran unsplit:')
tot6 = tot15 = 0
for line in out:
    m = re.match(r'^step \d+ c(\d+): ', line)
    if m and int(m.group(1)) in slow:
        cls = int(m.group(1)); c = cnt(line); r15 = large.get(cls, {}).get('real', small14.get(cls))
        tot6 += c['t']
        if r15 is not None:
            tot15 += r15
        print('  c%d: %.1f s in the long run, %.1f s through the entry point (%s): %.1f s more' % (cls, c['t'], r15, '2026-12-15' if cls in large else '2026-12-14', c['t'] - r15))
print('the eight classes: %.1f s in the long run, %.1f s through the entry point: %.1f s (%.2f hours) more' % (tot6, tot15, tot6 - tot15, (tot6 - tot15) / 3600))
# boxes
r5 = {}
for line in open(V + '/runs/main/summary.txt'):
    f = [x.strip() for x in line.split('|')]
    if len(f) == 11 and re.match(r'^\d+,\d+,\d+$', f[0]):
        r5[f[0]] = dict(jobs=int(f[2]), nodes=int(f[3]), leaves=int(f[4]), check=f[5], refuted=int(f[6]), sat=int(f[7]), over=int(f[8]), kn=int(f[9]), result=f[10])
nb = bb = 0; box_leaves = 0; first = last = None
for line in out:
    m = re.match(r'^box (\d+) \((\d+), (\d+), (\d+)\): (PROVED|NOT proved)', line)
    if not m:
        continue
    t = '%s,%s,%s' % m.group(2, 3, 4); c = cnt(line); nb += 1; box_leaves += c['leaves']
    if first is None: first = c['tall'] - c['t']
    last = c['tall']
    r = r5.get(t)
    diff = [k for k in ['leaves', 'check', 'refuted', 'sat', 'over', 'kn'] if r is None or r[k] != c[k]]
    if m.group(5) != 'PROVED' or diff:
        bb += 1; print('BOX %s: %s %s' % (t, m.group(5), diff))
print('boxes: %d, %d differ from stage R5 or not proved; leaves %d; from %.0f s to %.0f s in the call (%.2f h)' % (nb, bb, box_leaves, first, last, (last - first) / 3600))
