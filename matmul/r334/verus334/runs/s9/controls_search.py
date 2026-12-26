#!/usr/bin/env python3
"""runs/s9/controls_search.py [WORKDIR]: negative controls of stage S9b, the completion search in lift mode (src/ksearch.rs,
src/kroot.rs, src/kgauge.rs, src/ksym.rs).

Each control plants one fault in a scratch copy of one snapshot of the crate: an exact piece of text, found once,
is replaced.  Verus must then run to its end and report an error of verification.  A control that Verus accepts,
or whose text does not compile, is a failure.  Output: controls_lift.txt beside this script, one line a control.
NT threads (default 3)."""
import os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
CR = os.path.abspath(os.path.join(HERE, '..', '..'))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
NT = os.environ.get('NT', '3')
OUT = os.path.join(HERE, 'controls_search.txt')

CONTROLS = [
    ('every completion taken as passed, the lift test ignored', 'ksearch.rs',
     '                let nolift = check_no_lift(&self.lift.full, self.lift.v, &self.lift.reps, &self.bsel, &self.csel, self.r);\n                if nolift {',
     '                let nolift = check_no_lift(&self.lift.full, self.lift.v, &self.lift.reps, &self.bsel, &self.csel, self.r);\n                if nolift || self.lift_n > 1000000 {'),
    ('the lift test on the quotient first factors instead of their representatives', 'ksearch.rs',
     'check_no_lift(&self.lift.full, self.lift.v, &self.lift.reps, &self.bsel, &self.csel, self.r)',
     'check_no_lift(&self.lift.full, self.lift.v, &self.a, &self.bsel, &self.csel, self.r)'),
    ('the lift test by another vector', 'ksearch.rs',
     'check_no_lift(&self.lift.full, self.lift.v, &self.lift.reps, &self.bsel, &self.csel, self.r)',
     'check_no_lift(&self.lift.full, self.lift.v ^ 1u16, &self.lift.reps, &self.bsel, &self.csel, self.r)'),
    ('the lift mode with the rule for equal first factors', 'ksearch.rs',
     '        if self.lift.on && (self.opt.gauge || inst.len() > 31 || self.lift.full.len() != 108) {',
     '        if self.lift.on && (inst.len() > 31 || self.lift.full.len() != 108) {'),
    ('the lift mode with 32 terms', 'ksearch.rs',
     '        if self.lift.on && (self.opt.gauge || inst.len() > 31 || self.lift.full.len() != 108) {',
     '        if self.lift.on && (self.opt.gauge || inst.len() > 32 || self.lift.full.len() != 108) {'),
    ('the claim of a leaf in lift mode as no completion at all', 'ksearch.rs',
     '            v == 0 && old(self).lift.on ==> !has_lift_completion(',
     '            v == 0 && old(self).lift.on ==> !has_completion(old(self).tb.ts@, inst@) && !has_lift_completion('),
    ('the symmetry tables not asked to keep the full target', 'kroot.rs',
     ' && (self.lift.on ==> sy.inv_for(self.lift.full@))',
     ''),
    ('the check that the tables keep the full target left out', 'ksym.rs',
     '        if !inv_check(full, &sy.gb[g], &sy.gc[g], Ghost(full@)) {\n            return false;\n        }\n',
     ''),
    ('what the search looks for without the small lift', 'kgauge.rs',
     '            &&& small_lift(self.lift.full@, self.lift.v, self.lift.reps@, b2, c2, self.r as int)\n',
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
    say('negative controls of stage S9b (the completion search in lift mode), %s; the crate without a fault: %s' % (time.strftime('%F %T'), r0))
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
