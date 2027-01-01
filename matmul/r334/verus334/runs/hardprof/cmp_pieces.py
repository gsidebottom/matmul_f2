import re, sys
def rd(f):
    d = {}
    for l in open(f):
        m = re.match(r'job (\d+) (\S+): nodes (\d+) ([\d.]+)s found (\w+) rule nodes (\d+)', l)
        if m: d[int(m.group(1))] = (m.group(2), int(m.group(3)), float(m.group(4)), m.group(5), int(m.group(6)))
    return d
a = rd(sys.argv[1]); b = rd(sys.argv[2])
tn = [0, 0]; ts = [0, 0]; seta = [0, 0, 0, 0]
for k in sorted(b):
    na, nb = a[k][1], b[k][1]
    tn[0] += na; tn[1] += nb; ts[0] += a[k][2]; ts[1] += b[k][2]
    s = 0 if k < 30 else 2
    seta[s] += na; seta[s + 1] += nb
    print(f"{k:2d} {a[k][0]:8s} off {na:10d} {a[k][2]:7.2f}s  on {nb:10d} {b[k][2]:7.2f}s  nodes {nb/na:.3f} time {b[k][2]/max(a[k][2],1e-9):.3f} found {b[k][3]} rule {b[k][4]}")
print(f"{len(b)} pieces: nodes {tn[1]}/{tn[0]} = {tn[1]/tn[0]:.3f}; thread-seconds {ts[1]:.1f}/{ts[0]:.1f} = {ts[1]/ts[0]:.3f}")
if seta[0]: print(f"pieces_a (jobs 0-29): nodes {seta[1]}/{seta[0]} = {seta[1]/seta[0]:.3f}")
if seta[2]: print(f"pieces_b (jobs 30-41): nodes {seta[3]}/{seta[2]} = {seta[3]/seta[2]:.3f}")
