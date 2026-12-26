#!/usr/bin/env python3
"""runs/s9/controls_raise.py [WORKDIR]: negative controls of stage S9c, the raise of a point in lift mode
(src/raise_lift.rs, src/lift.rs, src/kleaf.rs, src/ip_par.rs, src/ip_entry.rs, src/ladder.rs).

Each control plants one fault in a scratch copy of one snapshot of the crate: an exact piece of text, found once,
is replaced.  Verus must then run to its end and report an error of verification.  A control that Verus accepts,
or whose text does not compile, is a failure.  Output: controls_raise.txt beside this script, one line a control.
NT threads (default 3)."""
import os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
CR = os.path.abspath(os.path.join(HERE, '..', '..'))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
NT = os.environ.get('NT', '3')
OUT = os.path.join(HERE, 'controls_raise.txt')

CONTROLS = [
    ('the group check in lift mode without P(v) = v', 'raise_lift.rs',
     '        if qval_exec(prow, 9, v) != v {\n            return false;\n        }\n',
     ''),
    ('the group check in lift mode without the cosets of the images', 'raise_lift.rs',
     '            if q != w && q != (w ^ v) {',
     '            if q != w && q != (w ^ v) && x > nx {'),
    ('the group check in lift mode without the symmetry of the full target', 'raise_lift.rs',
     '        if !check_sym(full, 9, prow, bs, cs, sw) {\n            return false;\n        }\n',
     ''),
    ('the group check in lift mode with a symmetry of the quotient by eight functionals', 'raise_lift.rs',
     '        if !check_sym(full, 9, prow, bs, cs, sw) {',
     '        if !check_sym(full, 8, prow, bs, cs, sw) {'),
    ('the representatives one bit off', 'raise_lift.rs',
     '        rvec.push(vecs[l] as u16);',
     '        rvec.push((vecs[l] as u16) ^ 1u16);'),
    ('the statement without first factors outside the point', 'raise_lift.rs',
     '        avoid(seq![v], a, l) && nz_pairs(b, c, l) ==> !#[trigger] small_lift(ts, v, a, b, c, l)',
     '        nz_pairs(b, c, l) ==> !#[trigger] small_lift(ts, v, a, b, c, l)'),
    ('the witness of a group element in lift mode without P(v) = v', 'raise_lift.rs',
     '    &&& sym_wit(full, 9, prow, bs, cs, sw)\n    &&& qval(prow, 9, v) == v\n',
     '    &&& sym_wit(full, 9, prow, bs, cs, sw)\n'),
    ('the transport of a small lift by a symmetry that need not fix v', 'lift.rs',
     '        sym_wit(ts, 9, prow, bs, cs, sw),\n        qval(prow, 9, v) == v,\n',
     '        sym_wit(ts, 9, prow, bs, cs, sw),\n'),
    ('the lift mode of ip_prove for a zero vector', 'ip_entry.rs',
     '        if e.len() != 1 || e[0] == 0 || opt.gauge || b.md.r > 31 {',
     '        if e.len() != 1 || opt.gauge || b.md.r > 31 {'),
    ('the representatives of a leaf taken from the values', 'kleaf.rs',
     '                reps.push(self.rvec[x]);',
     '                reps.push(self.ival[x]);'),
    ('the claim in lift mode with the values as representatives', 'kleaf.rs',
     '        !has_lift_completion(tq, inst_of(ival, f), full, v, inst_of(rvec, f))',
     '        !has_lift_completion(tq, inst_of(ival, f), full, v, inst_of(ival, f))'),
    ('the key of the threads without the representatives', 'ip_par.rs',
     '        c: sh.lift.full@,\n        d: sh.lift.rvec@,',
     '        c: sh.lift.full@,\n        d: Seq::empty(),'),
    ('a hard leaf in lift mode searched in the normal mode', 'ip_par.rs',
     '        if sh_a.lift.on {\n            // lift mode: the leaf on this thread alone',
     '        if false {\n            // lift mode: the leaf on this thread alone'),
    ('the ladder records a lift fact for a class that is not a point', 'ladder.rs',
     '        if c >= self.reps.len() || ip.r == 0 || ip.r > 31 || self.reps[c].len() != 1 {',
     '        if c >= self.reps.len() || ip.r == 0 || ip.r > 31 {'),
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
    say('negative controls of stage S9c (the raise of a point in lift mode), %s; the crate without a fault: %s' % (time.strftime('%F %T'), r0))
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
