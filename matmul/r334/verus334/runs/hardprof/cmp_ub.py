# compare the class sets of the soundness runs: every run of a class must give the same classes, and the known one
import re, sys, glob, os
os.chdir(sys.argv[1])
res = {}
for f in sorted(glob.glob('res_*.txt')):
    m = re.match(r'res_(\d+)_(old|new|s_old|s_new|s_root|root|nosym)()\.txt', f)
    if not m: continue
    t = open(f).read()
    l = t.splitlines()[0] if t.strip() else ''
    mm = re.search(r'classes (\d+) \[([0-9a-f ]*)\]', l)
    rule = re.search(r'rule nodes (\d+)', l)
    nodes = re.search(r'nodes (\d+)', l)
    st = l.split()[0] if l else 'NONE'
    res[(int(m.group(1)), m.group(2) + (m.group(3) or ''))] = (st, set(mm.group(2).split()) if mm else None, int(rule.group(1)) if rule else -1,
        'FOUND' in l, int(nodes.group(1)) if nodes else -1, re.search(r'completions (\d+)', l).group(1) if 'completions' in l else '?')
bad = 0
for c in sorted({k[0] for k in res}):
    runs = {k[1]: v for k, v in res.items() if k[0] == c}
    sets = {k: v[1] for k, v in runs.items() if v[0] == 'SAT'}
    ref = sets.get('old')
    agree = ref is not None and all(s == ref for s in sets.values()) and all(v[0] == 'SAT' and v[3] for v in runs.values())
    if not agree: bad += 1
    print(f"class {c}: {'agree' if agree else 'DIFFER'}; " + "; ".join(f"{k} {v[0]} nodes {v[4]} rule {v[2]} comp {v[5]} classes {len(v[1]) if v[1] is not None else '-'} known {'yes' if v[3] else 'no'}" for k, v in sorted(runs.items())))
print('classes that differ or are not done:', bad)
