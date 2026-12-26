#!/usr/bin/env python3
"""runs/s9/controls_last.py [WORKDIR]: negative controls of stage S9d, the finer last step and the one call
(src/last.rs, src/main_theorem.rs).

Each control plants one fault in a scratch copy of one snapshot of the crate: an exact piece of text, found once,
is replaced.  Verus must then run to its end and report an error of verification.  A control that Verus accepts,
or whose text does not compile, is a failure.  Output: controls_last.txt beside this script, one line a control.
NT threads (default 3)."""
import os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
CR = os.path.abspath(os.path.join(HERE, '..', '..'))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
NT = os.environ.get('NT', '3')
OUT = os.path.join(HERE, 'controls_last.txt')

CONTROLS = [
    ('the finer last step without the fact no_lift', 'last.rs',
     '        lb_ok(ts, seq![v3], 26),\n        no_lift(ts, v3, 26),\n        0 <= r <= 27,',
     '        lb_ok(ts, seq![v3], 26),\n        0 <= r <= 27,'),
    ('the finer last step with the bound 25 of v3', 'last.rs',
     '        lb_ok(ts, seq![v3], 26),\n        no_lift(ts, v3, 26),\n        0 <= r <= 27,',
     '        lb_ok(ts, seq![v3], 25),\n        no_lift(ts, v3, 26),\n        0 <= r <= 27,'),
    ('the ladder step without the check of the fact no_lift', 'last.rs',
     ' || self.lb[c3] < 26 || self.nl[c3] != 26 {',
     ' || self.lb[c3] < 26 {'),
    ('the ladder step with a fact no_lift of 25 terms', 'last.rs',
     ' || self.lb[c3] < 26 || self.nl[c3] != 26 {',
     ' || self.lb[c3] < 26 || self.nl[c3] != 25 {'),
    ('the ladder step with the bound 25 of the class of v3', 'last.rs',
     ' || self.lb[c3] < 26 || self.nl[c3] != 26 {',
     ' || self.lb[c3] < 25 || self.nl[c3] != 26 {'),
    ('the ladder step with the bound 26 of the class of v2', 'last.rs',
     '        if self.reps[c2].len() != 1 || self.reps[c3].len() != 1 || self.lb[c2] < 27 || self.lb[c3] < 26 || self.nl[c3] != 26 {',
     '        if self.reps[c2].len() != 1 || self.reps[c3].len() != 1 || self.lb[c2] < 26 || self.lb[c3] < 26 || self.nl[c3] != 26 {'),
    ('the term of v dropped without the premise that it is the only one', 'last.rs',
     '        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < 512,\n        forall|t: int| 0 <= t < r && t != t1 ==> #[trigger] a[t] != v,\n',
     '        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < 512,\n'),
    ('the entries without term t one off', 'last.rs',
     "    Seq::new((r - 1) as nat, |j: int| if j < t { s[j] } else { s[j + 1] })",
     "    Seq::new((r - 1) as nat, |j: int| if j <= t { s[j] } else { s[j + 1] })"),
    ('a sum without its term t taken as the sum of the other terms', 'last.rs',
     '        tsum(f, 0, r) == tsum(|j: int| f(if j < t { j } else { j + 1 }), 0, r - 1) ^ f(t),',
     '        tsum(f, 0, r) == tsum(|j: int| f(if j < t { j } else { j + 1 }), 0, r - 1),'),
    ('the one call takes the finer last step as passed', 'main_theorem.rs',
     '                let ok = ld.last_step_fine(syms, &kind, &wa, &wb, c2, c3);',
     '                let ok = ld.last_step_fine(syms, &kind, &wa, &wb, c2, c3) || c3 == 708;'),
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
    say('negative controls of stage S9d (the finer last step and the one call), %s; the crate without a fault: %s' % (time.strftime('%F %T'), r0))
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
