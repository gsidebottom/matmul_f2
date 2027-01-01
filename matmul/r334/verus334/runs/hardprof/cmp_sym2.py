# cmp_sym2.py [DIR] : compare the reruns of 2027-01-01 with ./symtest2 (the binary of the recorded symtest.rs and
# ccore_sym.rs) against the first runs of 2026-12-28 with ./symtest (a binary built 12 minutes before the recorded
# source).  DIR is the folder of RESULTS.md (default: the folder of this script).
#   (1) the 42 pieces, rule off and on: pieces2_<m>.txt against pieces_<m>.txt; per piece the verdict, the node
#       count and the three counters of the rule, and the same on the TOTAL line;
#   (2) the first gate on the known completions, variants old and new: ub_sym2/res_<class>_<variant>.txt against
#       ub/res_<class>_<variant>.txt; the verdict, the node count, the counters, the number of completions, the
#       list of classes and whether the known class was found.  Class 20 is not in the rerun.
# Times are not compared.  Prints each difference and the totals; exit code 1 if a line differs or is missing.
import re, sys, os, glob, collections
os.chdir(sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__)))
bad = 0
PP = re.compile(r'^(SAT|UNSAT|ABORT|HYPER) (\S+) \| depth (\d+) recorded (\d+) \| nodes (\d+) [0-9.]+s \| rule nodes (\d+) listed (\d+) c-drops (\d+)')
PT = re.compile(r'^TOTAL jobs (\d+) sat (\d+) aborted (\d+) problems (\d+) nodes (\d+) .*\| rule nodes (\d+) listed (\d+) c-drops (\d+)')
def pieces(f):
    rows = collections.Counter(); tot = None
    for l in open(f):
        g = PP.match(l)
        if g: rows[g.groups()] += 1
        g = PT.match(l)
        if g: tot = g.groups()
    return rows, tot
for m in ('off', 'on'):
    a, b = f'pieces_{m}.txt', f'pieces2_{m}.txt'
    if not (os.path.exists(a) and os.path.exists(b)): print(f'pieces {m}: MISSING FILE'); bad += 1; continue
    ra, ta = pieces(a); rb, tb = pieces(b)
    if tb is None: print(f'pieces {m}: the rerun has no TOTAL line'); bad += 1
    d = (ra - rb) + (rb - ra)
    for k in sorted(d): print(f'pieces {m}: DIFFER {" ".join(k)} (first run {ra[k]}, rerun {rb[k]})'); bad += 1
    if ta != tb: print(f'pieces {m}: TOTAL DIFFERS: first run {ta}, rerun {tb}'); bad += 1
    print(f'pieces {m}: {sum(rb.values())} pieces in the rerun, {sum(ra.values())} in the first run; '
          f'nodes {tb[4] if tb else "?"} against {ta[4] if ta else "?"}; rule nodes {tb[5] if tb else "?"} against {ta[5] if ta else "?"}')
PU = re.compile(r'^(SAT|UNSAT|ABORT|HYPER) (\S+) \| r (\d+) \| nodes (\d+) [0-9.]+s \| rule nodes (\d+) listed (\d+) c-drops (\d+)'
                r'( \| NOT VERIFIED)? \| completions (\d+) classes (\d+) \[([0-9a-f ]*)\] \| known class (\w+) (\w+)')
def ub(f):
    if not os.path.exists(f): return None
    for l in open(f):
        g = PU.match(l)
        if g: x = list(g.groups()); x[1] = os.path.basename(x[1]); return tuple(x)
    return ()
classes = [l.strip() for l in open('ub/classes.txt') if l.strip() and l.strip() != '20']
n = 0
for c in classes:
    for m in ('old', 'new'):
        ra, rb = ub(f'ub/res_{c}_{m}.txt'), ub(f'ub_sym2/res_{c}_{m}.txt')
        if ra is None or rb is None: print(f'class {c} {m}: MISSING FILE (first run {ra is not None}, rerun {rb is not None})'); bad += 1; continue
        if not ra or not rb: print(f'class {c} {m}: NO RESULT LINE (first run {bool(ra)}, rerun {bool(rb)})'); bad += 1; continue
        n += 1
        if ra != rb:
            bad += 1
            print(f'class {c} {m}: DIFFER: first run {ra[0]} nodes {ra[3]} rule {ra[4]} completions {ra[8]} classes {ra[9]} known {ra[12]}; '
                  f'rerun {rb[0]} nodes {rb[3]} rule {rb[4]} completions {rb[8]} classes {rb[9]} known {rb[12]}'
                  + ('; the lists of classes differ' if ra[10] != rb[10] else ''))
print(f'first gate: {n} result lines compared ({len(classes)} classes, variants old and new)')
print('lines that differ or are missing:', bad)
sys.exit(1 if bad else 0)
