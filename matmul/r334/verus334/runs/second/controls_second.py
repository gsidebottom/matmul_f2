#!/usr/bin/env python3
"""runs/second/controls_second.py [WORKDIR]: negative controls of the second pass over the hard leaves
(src/ip_par.rs, run_pass and run_threads; 2026-12-27).

Each control plants one fault in a scratch copy of one snapshot of the crate: an exact piece of text, found once,
is replaced.  Verus must then run to its end and report an error of verification.  A control that Verus accepts,
or whose text does not compile, is a failure.  Output: controls_second.txt beside this script, one line a control.
NT threads (default 3)."""
import os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
CR = os.path.abspath(os.path.join(HERE, '..', '..'))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
NT = os.environ.get('NT', '3')
OUT = os.path.join(HERE, 'controls_second.txt')

CONTROLS = [
    ('a pass that ends with jobs left taken as done', 'ip_par.rs',
     '    let ok = cur.len() == 0;\n',
     '    let ok = true;\n'),
    ('a round that failed taken as done', 'ip_par.rs',
     '        if !ok {\n            return PassOut { ok: false, hard, hkind, orcs: back, round, st, nspill };\n        }\n',
     ''),
    ('the hard leaves of a round dropped', 'ip_par.rs',
     '        hard.append(&mut nhv);\n',
     ''),
    ('the jobs given back in a round dropped', 'ip_par.rs',
     '        cur = nxt;\n',
     '        cur = Vec::new();\n'),
    ('the first pass taken as done when it failed', 'ip_par.rs',
     '    if !ok1 {\n        return (false, out);\n    }\n',
     ''),
    ('a hard leaf of the first pass dropped before the second pass', 'ip_par.rs',
     '    let mut hard = hard1;\n    let mut orcs = orcs1;\n',
     '    let mut hard = hard1;\n    hard.pop();\n    let mut orcs = orcs1;\n'),
    ('the second pass taken as done when it failed', 'ip_par.rs',
     '        if !ok2 {\n            return (false, out);\n        }\n',
     ''),
    ('the leaves that the second pass left dropped', 'ip_par.rs',
     '        hard = hard2;\n',
     '        hard = Vec::new();\n'),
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
    say('negative controls of the second pass over the hard leaves, %s; the crate without a fault: %s' % (time.strftime('%F %T'), r0))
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
