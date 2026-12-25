#!/usr/bin/env python3
"""runs/s4/controls.py [WORKDIR]: negative controls of the stages S4 and S5 (jobs, threads, the leaf of a raise,
the map modulo E, the entry point, the raise, the ladder, the last step, the one call).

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
    # --- the completion search under its premise (ksearch.rs, kgauge.rs)
    ("the verdict of the completion search without the premise of the rule for equal first factors", "ksearch.rs",
     "                if self.prem() {\n                    self.lemma_root_nc(inst@);\n                }\n",
     "                self.lemma_root_nc(inst@);\n"),
    ("what the search looks for, without the premise", "kgauge.rs",
     "        &&& (self.opt.gauge ==> normal_all(self.a@, b2, self.r as int))\n        &&& self.prem()\n",
     "        &&& (self.opt.gauge ==> normal_all(self.a@, b2, self.r as int))\n"),
    # --- the search with a stop depth and the jobs (ip_dfs.rs, ip_run.rs)
    ("a node of the stop depth that is not given to the sink", "ip_dfs.rs",
     "            self.nleaves = self.nleaves.wrapping_add(1);\n            lf.leaf(md, &self.set);\n",
     "            self.nleaves = self.nleaves.wrapping_add(1);\n"),
    ("a job whose prefix is not tested for canonicity", "ip_run.rs",
     "            let okc = cn.canon_child(md, &self.set, d, u);\n            if !okc {",
     "            let okc = cn.canon_child(md, &self.set, d, u);\n            if false {"),
    ("a job whose prefix need not increase", "ip_run.rs",
     "            let above_last = d == 0 || (job[d - 1] as usize) < u;",
     "            let above_last = true;"),
    ("a job that is not searched", "ip_run.rs",
     "            orc.start(&self.set, &pool);\n            self.dfs(md, &mut cn, orc, lf, &pool);\n",
     "            orc.start(&self.set, &pool);\n"),
    ("a split that loses a job", "ip_run.rs",
     "        let c = copy_set(set);\n        self.jobs.push(c);\n        proof {\n            let n = j0.len() as int;",
     "        let c = copy_set(set);\n        proof {\n            let n = j0.len() as int;"),
    ("jobs cut again, with a job left out", "ip_run.rs",
     "        } else {\n            js.add(md, job);\n        }",
     "        } else {\n        }"),
    # --- the threads (ip_par.rs)
    ("a thread that lists a job it did not run", "ip_par.rs",
     "        s.run_job(md, &mut orc, &mut ks, &jobs[j]);\n        ran.push(j);",
     "        ran.push(j);"),
    # (the last round of the hard leaves is now the pieces of each hard leaf: runs/s6/controls.py has their controls)
    ("the hard leaves of a thread, not kept", "ip_par.rs",
     "                    nhard.append(&mut hdv);\n",
     ""),
    ("the hard leaves of a round, not kept for the last round", "ip_par.rs",
     "        hard.append(&mut nhv);\n",
     ""),
    ("the joins without the check that every job ran", "ip_par.rs",
     "        if !done[j] {\n            return (false, nxt, nhard, nkind, back, st);\n        }\n",
     ""),
    ("the jobs of a thread that failed, counted as done", "ip_par.rs",
     "                if ok {\n                    let ghost n0 = nxt@;",
     "                if true {\n                    let ghost n0 = nxt@;"),
    # (Not a fault, so not a control: a thread whose join fails.  Without `all_ok = false` there the run is still
    # refused, because the jobs of that thread are in no list and the check that every job ran catches it.  Verus
    # accepted the change on 2026-12-25.)
    # --- the leaf of a raise (kleaf.rs)
    ("a leaf over the node limit, counted as refuted", "kleaf.rs",
     "        let v = self.check(set);\n        if v != 0 {",
     "        let v = self.check(set);\n        if v == 1 {"),
    ("the second search of the hard leaves, with a leaf over the limit dropped", "kleaf.rs",
     "        if v != 0 {\n            left.push(copy_set(h));",
     "        if v == 1 {\n            left.push(copy_set(h));"),
    ("the instance of a leaf with the value of another element", "kleaf.rs",
     "            self.inst.push(self.ival[x]);",
     "            self.inst.push(self.ival[0]);"),
    ("the claim of a leaf for a shorter sequence", "kleaf.rs",
     "            v == 0 && set.len() == old(self).r ==> final(self).claim(as_ints(set@)),",
     "            v == 0 ==> final(self).claim(as_ints(set@)),"),
    # --- the map modulo E (qmap.rs)
    ("the map modulo E without the check of the functionals that kill E", "qmap.rs",
     "                if !found {\n                    return None;\n                }\n",
     ""),
    ("a preimage of a value that is not checked", "qmap.rs",
     "            if qval_exec(&fx, k, w) as usize != q2 {\n                return None;\n            }\n",
     ""),
    ("E not sent to zero by the map", "qmap.rs",
     "            if !kills_exec(&fx, k, elist[j]) {\n                return None;\n            }\n",
     ""),
    ("the way back from the quotient without the span of the functionals", "qmap.rs",
     "        is_decomp32(tq, qseq(fx, k, a), b, c, r),\n        spans_ann(s, fx, k),\n    ensures\n        decomp_mod(ts, s, a, b, c, r),",
     "        is_decomp32(tq, qseq(fx, k, a), b, c, r),\n    ensures\n        decomp_mod(ts, s, a, b, c, r),"),
    ("the premise of the rule from a bound one lower", "qmap.rs",
     "        lb_ok(ts, s, l),\n    ensures\n        short_free(tq, lift.len() as int, l),",
     "        lb_ok(ts, s, l - 1),\n    ensures\n        short_free(tq, lift.len() as int, l),"),
    # --- the entry point (ip_entry.rs)
    ("a group element that failed its check", "ip_entry.rs",
     "    if !gc.all() {\n        return (false, rep);\n    }\n",
     ""),
    ("an element with the value zero", "ip_entry.rs",
     "        if v == 0 {\n            return None;\n        }\n",
     ""),
    ("solutions of more than 32 elements", "ip_entry.rs",
     "    if orcs.len() == 0 || b.md.r > 32 {",
     "    if orcs.len() == 0 {"),
    ("the result of the threads not read", "ip_entry.rs",
     "    (ok, rep)\n}\n\n} // verus!",
     "    (true, rep)\n}\n\n} // verus!"),
    # --- the raise (raise.rs)
    ("the raise without the bound R of E", "raise.rs",
     "        labels_cover(e, elist, vecs, ip.nl as int),\n        lb_ok(ts, elist, ip.r as int),\n        forall|i: int|",
     "        labels_cover(e, elist, vecs, ip.nl as int),\n        forall|i: int|"),
    ("the raise without the cover of the cosets by the labels", "raise.rs",
     "        span_list(e, elist),\n        labels_cover(e, elist, vecs, ip.nl as int),\n        lb_ok(ts, elist, ip.r as int),",
     "        span_list(e, elist),\n        lb_ok(ts, elist, ip.r as int),"),
    ("the rows of a raise from bounds one lower", "raise.rs",
     "ip.r as int - ip.caps[i] as int),\n    ensures\n        sem_ok(ip, b, tq, ival, Seq::<usize>::empty()),",
     "ip.r as int - ip.caps[i] as int - 1),\n    ensures\n        sem_ok(ip, b, tq, ival, Seq::<usize>::empty()),"),
    ("the raise to R + 2", "raise.rs",
     "    ensures\n        lb_ok(ts, elist, ip.r as int + 1),\n{\n    let n = e.len() as int;\n    let nl = ip.nl as int;\n    let rr = ip.r as int;\n    let (b, qm, tq, ival)",
     "    ensures\n        lb_ok(ts, elist, ip.r as int + 2),\n{\n    let n = e.len() as int;\n    let nl = ip.nl as int;\n    let rr = ip.r as int;\n    let (b, qm, tq, ival)"),
    # --- the ladder (ladder.rs)
    ("a raise of a class whose bound is below R", "ladder.rs",
     "        if (self.lb[c] as usize) < ip.r {\n            return (false, empty_report());\n        }\n",
     ""),
    ("a raise for another class than that of E", "ladder.rs",
     "            if me[v] != self.rmask[c][v] {\n                return (false, empty_report());\n            }\n",
     ""),
    ("a row with a bound above that of its class", "ladder.rs",
     "        if l > self.lb[c] as i64 {\n            return false;\n        }\n",
     ""),
    ("a row space that the symmetry does not map onto the representative", "ladder.rs",
     "        if !maps_onto(mu, &self.rmask[c], pt, pinv) {\n            return false;\n        }\n",
     ""),
    ("a raise when the search of the IP failed", "ladder.rs",
     "        if !ok {\n            return (false, rep);\n        }\n        let nb = (ip.r + 1) as u8;",
     "        let nb = (ip.r + 1) as u8;"),
    # --- the spill and the rounds (ip_dfs.rs, ip_par.rs)
    ("a spilled child that is not kept as a job", "ip_dfs.rs",
     "                c.push(u as u16);\n                self.spilled.push(c);",
     "                c.push(u as u16);"),
    ("a spilled child kept without its own element", "ip_dfs.rs",
     "                let mut c = copy_set(&self.set);\n                c.push(u as u16);",
     "                let mut c = copy_set(&self.set);"),
    ("the jobs given back by a thread, not taken into the next round", "ip_par.rs",
     "                    nxt.append(&mut spv);\n",
     ""),
    ("the rounds ended by their limit with jobs left", "ip_par.rs",
     "    if cur.len() > 0 {\n        return (false, out);\n    }\n    // the hard leaves",
     "    // the hard leaves"),
    # (Not a fault either: a round that is ok when a thread failed.  The jobs of that thread are in no list, so the
    # check that every job ran refuses the round; Verus accepted the change on 2026-12-25.)
    # --- the case of rank one, the last step, the one call (flat.rs, last.rs, main_theorem.rs)
    ("the identity of size n from n - 1 matrices of rank one", "flat.rs",
     "    ensures\n        r >= n,\n    decreases n,",
     "    ensures\n        r >= n + 1,\n    decreases n,"),
    ("37 terms for first factors of rank one", "flat.rs",
     "    ensures\n        r >= 36,\n{",
     "    ensures\n        r >= 37,\n{"),
    ("the case of rank one without rank one", "flat.rs",
     "        0 <= r,\n        forall|t: int| 0 <= t < r ==> rank_one(#[trigger] a[t]),\n    ensures\n        r >= 36,",
     "        0 <= r,\n    ensures\n        r >= 36,"),
    ("the last step with the bound 26 of a point", "last.rs",
     "self.lb[c2] < 27 || self.lb[c3] < 27",
     "self.lb[c2] < 26 || self.lb[c3] < 27"),
    ("a matrix whose image is not one of the two points", "last.rs",
     "            if img != v2 && img != v3 {\n                return false;\n            }\n",
     ""),
    ("a product of a column and a row that is not compared with the matrix", "last.rs",
     "            if o as usize != a {\n                return false;\n            }\n",
     ""),
    ("the last step for 28 terms", "last.rs",
     "        0 <= r <= 27,\n    ensures\n        !rank_le(ts, r),",
     "        0 <= r <= 28,\n    ensures\n        !rank_le(ts, r),"),
    ("the ladder of the one call with bounds above the table", "main_theorem.rs",
     "        tab.push(bounds[c]);",
     "        tab.push(if bounds[c] < 255 { bounds[c] + 1 } else { 255 });"),
    ("the one call true after a last step that failed", "main_theorem.rs",
     "                script.done(step, 2, c2, ok, 0, &rep);\n                if ok {",
     "                script.done(step, 2, c2, ok, 0, &rep);\n                if true {"),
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
    say('negative controls of the stages S4 and S5, %s; the crate without a fault: %s' % (time.strftime('%F %T'), r0))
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
