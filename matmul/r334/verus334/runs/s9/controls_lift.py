#!/usr/bin/env python3
"""runs/s9/controls_lift.py [WORKDIR]: negative controls of stage S9a, the verified lift test (src/lift.rs).

Each control plants one fault in a scratch copy of one snapshot of the crate: an exact piece of text, found once,
is replaced.  Verus must then run to its end and report an error of verification.  A control that Verus accepts,
or whose text does not compile, is a failure.  Output: controls_lift.txt beside this script, one line a control.
NT threads (default 3)."""
import os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
CR = os.path.abspath(os.path.join(HERE, '..', '..'))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
NT = os.environ.get('NT', '3')
OUT = os.path.join(HERE, 'controls_lift.txt')

CONTROLS = [
    ('a certificate without the check that the rows of W with the bits of x sum to 0', 'lift.rs',
     '        if comb12(&w, x) != 0 {\n            return false;\n        }\n',
     ''),
    ('a certificate checked against all terms but the last', 'lift.rs',
     '        let mut t: usize = 0;\n        while t < r\n            invariant\n                t <= r,\n                r <= b.len(),\n                r <= c.len(),\n                forall|t2: int| 0 <= t2 < r ==> #[trigger] b[t2] < 4096 && c[t2] < 4096,\n                forall|t2: int| 0 <= t2 < t ==> !dotn(comb(w@, #[trigger] b[t2], 12), c[t2], 12),',
     '        let mut t: usize = 0;\n        while t + 1 < r\n            invariant\n                t <= r,\n                r <= b.len(),\n                r <= c.len(),\n                forall|t2: int| 0 <= t2 < r ==> #[trigger] b[t2] < 4096 && c[t2] < 4096,\n                forall|t2: int| 0 <= t2 < t ==> !dotn(comb(w@, #[trigger] b[t2], 12), c[t2], 12),'),
    ('a certificate without the check <W, M_0> = 1', 'lift.rs',
     '        if !ip12(&w, &m0) {\n            return false;\n        }\n',
     ''),
    ('the last x (4095) left without a certificate', 'lift.rs',
     '    let mut x: u16 = 1;\n    while x < 4096\n',
     '    let mut x: u16 = 1;\n    while x < 4095\n'),
    ('M_0 without the terms', 'lift.rs',
     '        let on = (a[t] >> (p as u16)) & 1u16 == 1u16;',
     '        let on = false;'),
    ('M_0 at a bit next to the bit of v', 'lift.rs',
     '    assert(bit(v, p as int));\n    // M_0',
     '    let p = if p < 8 { p + 1 } else { p };\n    assert(bit(v, p as int));\n    // M_0'),
    ('the target rows not checked to be of 12 bits', 'lift.rs',
     '        if ts[i] >= 4096 {\n            return false;\n        }\n',
     ''),
    ('M_0 without its last row of the target', 'lift.rs',
     '    let mut yy: usize = 0;\n    while yy < 12\n',
     '    let mut yy: usize = 0;\n    while yy < 11\n'),
    ('a certificate that need not vanish on x (the statement)', 'lift.rs',
     '    &&& comb(w, x, 12) == 0u16\n',
     ''),
]

def build(d, log):
    with open(log, 'w') as f:
        subprocess.run(['sh', 'build.sh'], cwd=d, stdout=f, stderr=subprocess.STDOUT, env=dict(os.environ, NT=NT))
    for ln in open(log, errors='replace'):
        if 'verification results' in ln:
            return ln.strip()
    return ''


def main():
    os.makedirs(W, exist_ok=True)
    base = os.path.join(W, 'base')
    shutil.rmtree(base, ignore_errors=True)
    os.makedirs(base)
    # one snapshot of the crate for all controls, so that work on the crate during the run does not change them
    shutil.copytree(os.path.join(CR, 'src'), os.path.join(base, 'src'))
    shutil.copy(os.path.join(CR, 'build.sh'), base)
    out = open(OUT, 'w')

    def say(s):
        out.write(s + '\n')
        out.flush()
        print(s, flush=True)

    r0 = build(base, os.path.join(W, 'base.out'))
    say('negative controls of stage S9a (the verified lift test), %s; the crate without a fault: %s' % (time.strftime('%F %T'), r0))
    if ' 0 errors' not in r0:
        say('FAIL the crate itself does not verify')
        return 1
    bad = 0
    for name, fn, old, new in CONTROLS:
        c = os.path.join(W, 'c')
        shutil.rmtree(c, ignore_errors=True)
        os.makedirs(c)
        shutil.copytree(os.path.join(base, 'src'), os.path.join(c, 'src'))
        shutil.copy(os.path.join(base, 'build.sh'), c)
        p = os.path.join(c, 'src', fn)
        s = open(p).read()
        if s.count(old) != 1:
            say('FAIL %s: the text to replace is there %d times (%s)' % (name, s.count(old), fn))
            bad += 1
            continue
        open(p, 'w').write(s.replace(old, new))
        r = build(c, os.path.join(W, 'c.out'))
        if not r:
            say('FAIL %s: Verus gave no result line (the planted text does not compile?)' % name)
            bad += 1
        elif ' 0 errors' in r:
            say('FAIL %s: Verus did not reject it (%s)' % (name, r))
            bad += 1
        else:
            say('ok   %s: rejected (%s)' % (name, r))
    say('%d controls, %d rejected, %d FAILED' % (len(CONTROLS), len(CONTROLS) - bad, bad))
    return 1 if bad else 0


sys.exit(main())
