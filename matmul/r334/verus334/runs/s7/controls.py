#!/usr/bin/env python3
"""runs/s7/controls.py [WORKDIR]: negative controls of stage S7, the speedups of ../ccore.rs commit 30d90e0 in the
verified completion search: the contradiction among the tight equations (src/kcontra.rs, src/kcount.rs, part d), the
information derived from the parent's (src/kvirt.rs, src/kinf.rs, src/ksearch.rs, part c), the rank-one rule
(src/rank1.rs, src/kvirt.rs, src/kinf.rs, part b) and the checked solutions of the counts (src/kcand.rs).

Each control plants one fault in a scratch copy of one snapshot of the crate: an exact piece of text, found once,
is replaced.  Verus must then run to its end and report an error of verification.  A control that Verus accepts,
or whose text does not compile, is a failure.  Output: controls.txt beside this script, one line a control.
NT threads (default 3)."""
import os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
CR = os.path.abspath(os.path.join(HERE, '..', '..'))
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
NT = os.environ.get('NT', '3')
OUT = os.path.join(HERE, 'controls.txt')

CONTROLS = [
    ('the count ends with 0 when one b is left', 'kcount.rs',
     '        // no b at all: 0 before anything else is built (ccore of 2026-12-24)\n        if nf == 0 {',
     '        // no b at all: 0 before anything else is built (ccore of 2026-12-24)\n        if nf <= 1 {'),
    ('a contradiction of the unproved search taken without its check', 'kcount.rs',
     '            if sm != 0 && check_contra(&xb, &tok, nt, nf, &cbas, nc, sm) {',
     '            if sm != 0 {'),
    ('a contradiction checked against no basis of the c', 'kcount.rs',
     '            if sm != 0 && check_contra(&xb, &tok, nt, nf, &cbas, nc, sm) {',
     '            if sm != 0 && check_contra(&xb, &tok, nt, nf, &cbas, 0, sm) {'),
    ('a contradiction with a place that is not tight', 'kcontra.rs',
     '        if (s >> (q as u64)) & 1u64 == 1u64 && !tok[q] {\n            return false;\n        }',
     '        if (s >> (q as u64)) & 1u64 == 1u64 && !tok[q] {\n        }'),
    ('a contradiction of an even number of equations', 'kcontra.rs',
     '    if !spar_exec(s, nt) {\n        return false;\n    }',
     ''),
    ('a solution of the tight system taken without its check', 'kcand.rs',
     '                if xv >= 4096 || comb12(&colv, xv) != bj {',
     '                if xv >= 4096 {'),
    ('a vector of a derived kernel kept without its check', 'kvirt.rs',
     '    if n < 12 && y < 4096 && comb12(mat, y) == 0 {',
     '    if n < 12 && y < 4096 {'),
    ('a functional with slack 1 left to wait', 'ksearch.rs',
     '            let wait = mode == 1 && sel_x && ux >= rkx + 4;',
     '            let wait = mode == 1 && sel_x && ux >= rkx + 1;'),
    ("a functional with stored slack 3 left to wait (ccore's threshold)", 'ksearch.rs',
     '            let wait = mode == 1 && sel_x && ux >= rkx + 4;',
     '            let wait = mode == 1 && sel_x && ux >= rkx + 3;'),
    ('the information required only at slack 0', 'kstate.rs',
     '        self.u[x] >= 1 && (self.u[x] as int <= self.inf[x].rk + 1 ||',
     '        self.u[x] >= 1 && (self.u[x] as int <= self.inf[x].rk ||'),
    ('an update of the rank alone, marked as a full information', 'kinf.rs',
     '            if (ux as i32) <= (rk as i32) + 1 || full {\n                let col = self.rest[x];\n                let i = info_compute(&row, &col);\n                proof {\n                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, rk as nat);\n                    let (cbas, cgk, cgr) = choose|cbas: Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>| #[trigger]\n                        rank_witness(col@, cbas, cgk, cgr, i.rk as nat);\n                    lemma_rank_theorem(row@, col@, bas, gk, gr, rk as nat, cbas, cgk, cgr, i.rk as nat);\n                    assert(rank_witness(row@, bas, gk, gr, i.rk as nat));\n                }\n                self.inf.set(x, i);\n                proof {\n                    assert(self.inf[x as int] == i);\n                    assert(self.res[x as int]@ == row@);\n                    assert(self.rest[x as int]@ == col@);\n                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, i.rk as nat);\n                    assert(rank_witness(self.res[x as int]@, bas, gk, gr, self.inf[x as int].rk as nat));\n                    assert(self.inf_ok(x as int));\n                }\n            } else {\n                let mut i = old_i;\n                i.rk = rk;\n                i.vcase = 0;\n                i.kf = 0;',
     '            if (ux as i32) <= (rk as i32) + 1 || full {\n                let col = self.rest[x];\n                let i = info_compute(&row, &col);\n                proof {\n                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, rk as nat);\n                    let (cbas, cgk, cgr) = choose|cbas: Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>| #[trigger]\n                        rank_witness(col@, cbas, cgk, cgr, i.rk as nat);\n                    lemma_rank_theorem(row@, col@, bas, gk, gr, rk as nat, cbas, cgk, cgr, i.rk as nat);\n                    assert(rank_witness(row@, bas, gk, gr, i.rk as nat));\n                }\n                self.inf.set(x, i);\n                proof {\n                    assert(self.inf[x as int] == i);\n                    assert(self.res[x as int]@ == row@);\n                    assert(self.rest[x as int]@ == col@);\n                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, i.rk as nat);\n                    assert(rank_witness(self.res[x as int]@, bas, gk, gr, self.inf[x as int].rk as nat));\n                    assert(self.inf_ok(x as int));\n                }\n            } else {\n                let mut i = old_i;\n                i.rk = rk;\n                i.vcase = 0;\n                i.kf = 1;'),
    ("the full information of a node's term marked without its elimination", 'ksearch.rs',
     '                self.update_info(x, true);\n',
     '                let mut i0 = self.inf[x];\n                i0.kf = 1;\n                self.inf.set(x, i0);\n'),
    ('case 1 without the check of y0 in the left kernel', 'kvirt.rs',
     '    if has_y0 && comb_m(res, b, c, y0) != 0 {\n        return (0, 0, 0, 0, 0);\n    }',
     ''),
    ('case 2 without the check of M v = b', 'kvirt.rs',
     '        if comb_m(rest, c, b, v) != b {\n            return (0, 0, 0, 0, 0);\n        }\n        return (2, 0, k0, v, 0);',
     '        return (2, 0, k0, v, 0);'),
    ('case 3 without the check of w^T M = c', 'kvirt.rs',
     '        if comb_m(res, b, c, w) != c {\n            return (0, 0, 0, 0, 0);\n        }\n        return (3, y0, 0, 0, w);',
     '        return (3, y0, 0, 0, w);'),
    ('case 4 also when c . v = 1', 'kvirt.rs',
     '    if !cv {\n        return (4, 0, 0, v, 0);\n    }',
     '    if !cv || true {\n        return (4, 0, 0, v, 0);\n    }'),
    ("the rank of case 1 taken as the parent's", 'kinf.rs',
     '                if cs.0 == 1 {\n                    r0 + 1',
     '                if cs.0 == 1 {\n                    r0'),
    ("the rank of case 5 taken as the parent's", 'kinf.rs',
     '                } else if cs.0 == 5 {\n                    r0 - 1',
     '                } else if cs.0 == 5 {\n                    r0'),
    ("the rule without the parent's rank", 'kinf.rs',
     '            let ruled = pv && cs.0 != 0',
     '            let ruled = cs.0 != 0'),
    ('the rule from a full information that left slack 4 at the parent', 'kinf.rs',
     '(old_i.kf != 0 && (ux as i32) <= (r0 as i32) + 2))',
     '(old_i.kf != 0 && (ux as i32) <= (r0 as i32) + 3))'),
    ('the rule with the pair of the child turned around', 'ksearch.rs',
     '                    self.update_virtual(x, bb, cc, pv);',
     '                    self.update_virtual(x, cc, bb, pv);'),
    ("the rule at the end of a path of a piece, where no parent's rank is known", 'kpiece.rs',
     '                self.dfs(sy, rt, changed, depth, false);',
     '                self.dfs(sy, rt, changed, depth, true);'),
    ('case 3 counted as rank + 1', 'rank1.rs',
     '    if case == 1 {\n        r + 1\n    } else if case == 5 {',
     '    if case == 1 || case == 3 {\n        r + 1\n    } else if case == 5 {'),
    ('case 4 without c . v = 0', 'rank1.rs',
     '        comb(mt, v, 12) == b && !dotn(c, v, 12)\n',
     '        comb(mt, v, 12) == b\n'),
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
    say('negative controls of stage S7 (the speedups of commit 30d90e0), %s; the crate without a fault: %s' % (time.strftime('%F %T'), r0))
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
