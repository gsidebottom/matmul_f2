#!/usr/bin/env python3
"""runs/s6/controls.py [WORKDIR]: negative controls of the pieces of a hard leaf (src/kpiece.rs: the search of a
path and the expansion of a node; src/ip_hard.rs: the pieces on threads; src/ip_par.rs: the hard leaves of a raise).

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
    # --- the search of a piece (kpiece.rs)
    ("a step of the path taken on a term that is assigned already", "kpiece.rs",
     "        if l < self.r && (self.assigned >> (l as u32)) & 1u32 != 1u32 && 1 <= b && b < 4096 && 1 <= c && c < 4096 {",
     "        if l < self.r && 1 <= b && b < 4096 && 1 <= c && c < 4096 {"),
    ("the search at the end of the path left out", "kpiece.rs",
     "            if !expand {\n                self.dfs(sy, rt, changed, depth);",
     "            if !expand {"),
    ("an expansion that lists one child less", "kpiece.rs",
     "                while i < cand.len()\n                    invariant\n                        i <= cand.len(),\n                        n0 == k0.len(),",
     "                while i + 1 < cand.len()\n                    invariant\n                        i <= cand.len(),\n                        n0 == k0.len(),"),
    ("an expansion that lists the children of another term", "kpiece.rs",
     "                    kids.push((l as u16, bb, cc));",
     "                    kids.push(((l as u16) ^ 1, bb, cc));"),
    ("a step whose pair is not the pair of the path", "kpiece.rs",
     "            ok = self.branch_path(sy, rt, l, b, c, depth, path, pi + 1, expand, kids);",
     "            ok = self.branch_path(sy, rt, l, c, b, depth, path, pi + 1, expand, kids);"),
    ("a step that skips the step after it", "kpiece.rs",
     "            ok = self.branch_path(sy, rt, l, b, c, depth, path, pi + 1, expand, kids);",
     "            ok = self.branch_path(sy, rt, l, b, c, depth, path, if pi + 2 <= path.len() { pi + 2 } else { pi + 1 }, expand, kids);"),
    ("a piece over the node limit, answered as refuted", "kpiece.rs",
     "        if self.found {\n            1\n        } else if self.aborted {\n            2\n        } else {",
     "        if self.found {\n            1\n        } else {"),
    ("a path that cannot be taken, answered as refuted", "kpiece.rs",
     "        if !pok {\n            return 3;\n        }",
     "        if !pok {\n            return 0;\n        }"),
    # --- the pieces on threads (ip_hard.rs)
    # (Not a fault: a piece over the limit that is not expanded goes to the failure branch, and the thread claims
    # nothing; Verus accepted that change on 2026-12-25.)
    ("a piece over the limit, counted as refuted", "ip_hard.rs",
     "        if v == 0 {\n            proof {\n                assert(!piece_has(ts, xl, gauge, inst, ps.pieces[j as int]@));",
     "        if v == 0 || v == 2 {\n            proof {\n                assert(!piece_has(ts, xl, gauge, inst, ps.pieces[j as int]@));"),
    ("the children of a piece, given back without the path of the piece", "ip_hard.rs",
     "                let mut q = copy_path(&ps.pieces[j]);\n                q.push(kids[i]);\n                out.push(q);",
     "                let mut q: Vec<Step> = Vec::new();\n                q.push(kids[i]);\n                out.push(q);"),
    ("the pieces given back by a thread, not taken into the next round", "ip_hard.rs",
     "                        nxt.append(&mut ov);\n",
     ""),
    ("a round without the check that every piece ran", "ip_hard.rs",
     "            if !done[j] {\n                return (false, st);\n            }",
     "            if !done[j] {\n            }"),
    ("the rounds ended by their limit with pieces left", "ip_hard.rs",
     "    if cur.len() > 0 {\n        return (false, st);\n    }\n    proof {\n        assert(!some_has(ts, gx, gauge, gi, cur@));",
     "    proof {"),
    ("the root expanded, and a child left out", "ip_hard.rs",
     "            while k < kids.len()\n                invariant\n                    k <= kids.len(),\n                    n0 == nx0.len(),",
     "            while k + 1 < kids.len()\n                invariant\n                    k <= kids.len(),\n                    n0 == nx0.len(),"),
    # --- the hard leaves of a raise (ip_par.rs)
    ("a hard leaf that is not searched", "ip_par.rs",
     "        let (ok, pst) = refute_leaf_par(&sh_a.trows, sh_a.xl, sh_a.opt, hardmax, &inst, sy.clone(), nt, u64::MAX);",
     "        let (ok, pst) = (true, PieceStats { rounds: 0, nsearch: 0, nexpand: 0, nodes: 0, sat: false });"),
    ("a hard leaf whose instance has one value wrong", "ip_par.rs",
     "            inst.push(sh_a.ival[x]);",
     "            inst.push(sh_a.ival[x] ^ 1);"),
    ("the hard leaves searched without the first", "ip_par.rs",
     "    let mut k: usize = 0;\n    while k < hard.len()",
     "    let mut k: usize = if hard.len() > 0 { 1 } else { 0 };\n    while k < hard.len()"),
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
    say('negative controls of the pieces of a hard leaf (S6), %s; the crate without a fault: %s' % (time.strftime('%F %T'), r0))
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
