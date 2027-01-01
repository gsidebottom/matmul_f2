# cmp_leaves.py DIR... : compare the variants of run_leaves.sh (or run_ubs.sh) leaf by leaf.  For every leaf, the
# variants that ended (not ABORT) must agree on SAT or UNSAT, and on a SAT leaf they must give the same set of classes
# of completions.  A known class (--ubs) that a search that ended did not find (MISSING) counts as a difference; a
# search over its time limit (ABORT) claims nothing, so its missing known class is only counted and printed.  A result
# file without a TOTAL line is a run that did not end: it is reported and not compared (with QUIET=1 its missing
# leaves would read as UNSAT).  Prints per variant the totals, and per directory the leaves where they differ.
import re, sys, glob, os, collections
VAR = ['old', 'new', 'root', 's_old', 's_new', 's_root', 'nosym']
import os as _os
PRE = _os.environ.get('PRE', 'res')
pat = re.compile(r'^(SAT|UNSAT|ABORT|HYPER) (\S+) \| r (\d+) \| nodes (\d+) ([0-9.]+)s \| rule nodes (\d+) listed (\d+) c-drops (\d+)'
                 r'(?: \| NOT VERIFIED)? \| completions (\d+) classes (\d+) \[([0-9a-f ]*)\]')
allbad = 0
for d in sys.argv[1:]:
    res = {}
    for v in VAR:
        f = os.path.join(d, f'{PRE}_{v}.txt')
        if not os.path.exists(f): continue
        m = {}; total = False; miss_abort = 0
        for l in open(f):
            if l.startswith('TOTAL'): total = True
            if 'NOT VERIFIED' in l: print(f'{d} {v}: NOT VERIFIED: {l[:120]}'); allbad += 1
            if 'MISSING' in l:
                if l.startswith('ABORT'): miss_abort += 1
                else: print(f'{d} {v}: KNOWN CLASS MISSING: {l[:120]}'); allbad += 1
            g = pat.match(l)
            if g: m[g.group(2)] = (g.group(1), int(g.group(4)), float(g.group(5)), int(g.group(6)), int(g.group(9)), frozenset(g.group(11).split()))
        if not total: print(f'{d} {v}: RUN NOT ENDED (no TOTAL line): not compared'); continue
        if miss_abort: print(f'{d} {v}: {miss_abort} leaves over the time limit before the known class was found (ABORT, no claim)')
        res[v] = m
    if 'old' not in res: print(d, 'no old run'); continue
    names = list(res['old'])
    if _os.environ.get('QUIET') == '1':
        # --quiet runs list only the leaves that are not UNSAT: a leaf that a run does not list is UNSAT there
        names = sorted({n for m in res.values() for n in m})
        for v, m in res.items():
            for n in names:
                if n not in m: m[n] = ('UNSAT', 0, 0.0, 0, 0, frozenset())
    print(f'== {d}: {len(names)} leaves')
    for v, m in res.items():
        st = collections.Counter(x[0] for x in m.values())
        print(f'  {v:7s} leaves {len(m):6d} SAT {st["SAT"]:5d} UNSAT {st["UNSAT"]:6d} ABORT {st["ABORT"]:4d} HYPER {st["HYPER"]:3d} '
              f'nodes {sum(x[1] for x in m.values()):12d} secs {sum(x[2] for x in m.values()):9.1f} '
              f'rule-leaves {sum(1 for x in m.values() if x[3] > 0):5d} completions {sum(x[4] for x in m.values()):9d}')
    bad = 0; fired_sat = collections.Counter(); cmpd = collections.Counter()
    for n in names:
        ended = {v: m[n] for v, m in res.items() if n in m and m[n][0] in ('SAT', 'UNSAT', 'HYPER')}
        if len({x[0] for x in ended.values()}) > 1 or len({x[5] for x in ended.values() if x[0] == 'SAT'}) > 1:
            bad += 1
            if bad <= 10: print('  DIFFER', n, '; '.join(f'{v} {x[0]} classes {len(x[5])} nodes {x[1]}' for v, x in ended.items()))
        for v, x in ended.items():
            if x[3] > 0 and x[0] == 'SAT': fired_sat[v] += 1
            if x[0] == 'SAT' and 'old' in ended and v != 'old': cmpd[v] += 1
    print(f'  leaves that differ: {bad}; SAT leaves where the rule fired: {dict(fired_sat)}; SAT leaves compared with old: {dict(cmpd)}')
    allbad += bad
print('ALL DIRS: leaves that differ or are not verified:', allbad)
