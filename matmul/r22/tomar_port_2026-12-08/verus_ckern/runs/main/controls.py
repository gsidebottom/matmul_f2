#!/usr/bin/env python3
"""Negative controls of stage R5 (src/ip_sem.rs, src/main_search.rs, src/box_run.rs): each planted change must
make Verus report errors.
usage: python3 controls.py CRATE_DIR WORK_DIR      (CRATE_DIR holds src/ and build.sh; the log goes to WORK_DIR)"""
import os
import shutil
import subprocess
import sys

src, out = sys.argv[1], sys.argv[2]
S = "src/ip_sem.rs"
M = "src/main_search.rs"
B = "src/box_run.rs"
controls = [
    ("N1 theorem_ip_sel without the semantic premise", S,
     "        sem_ok(ip, b, ts, ival, sel),\n        ip.lfeasible(c),\n    ensures\n        !has_completion(ts, inst_of(ival, eseq(&b.md, &b.lay, c))),\n    decreases",
     "        ip.lfeasible(c),\n    ensures\n        !has_completion(ts, inst_of(ival, eseq(&b.md, &b.lay, c))),\n    decreases"),
    ("N2 GroupCheckSel::check without the check of the selected rows", S,
     "        if !check_rows_sel(ip, &ip.perms[p], pinv, sel, wit) {\n            return false;\n        }\n",
     ""),
    ("N3 GroupCheckSel::check without the check of the symmetry of the target", S,
     "        if !check_sym(trows, k, prow, bs, cs, sw) {\n            return false;\n        }\n        let img = image_of(b, g);\n        if !check_values(ival, &img, k, prow) {\n            return false;\n        }\n        proof {\n            assert forall|x: int| 0 <= x < b.md.nx implies #[trigger] qval(prow@, k as int, ival@[x]) == ival@[b.md.gimg(g as int, x)] by {\n                assert(img[x] as int == b.md.gimg(g as int, x));\n                assert(qval(prow@, k as int, ival[x]) == ival[img[x] as int]);\n            }\n            assert(g_good_sel_with(",
     "        let img = image_of(b, g);\n        if !check_values(ival, &img, k, prow) {\n            return false;\n        }\n        proof {\n            assert forall|x: int| 0 <= x < b.md.nx implies #[trigger] qval(prow@, k as int, ival@[x]) == ival@[b.md.gimg(g as int, x)] by {\n                assert(img[x] as int == b.md.gimg(g as int, x));\n                assert(qval(prow@, k as int, ival[x]) == ival[img[x] as int]);\n            }\n            assert(g_good_sel_with("),
    ("N4 check_rows_sel without the comparison of the capacities", S,
     "        if ip.caps[i] > ip.caps[j] {\n            return false;\n        }\n        proof {\n            assert(row_from(ip, perm@, pinv@, j as int, i as int));",
     "        proof {\n            assert(row_from(ip, perm@, pinv@, j as int, i as int));"),
    ("N5 lemma_sem0 without the capacities of the kept table", M,
     "        ival0(b, ival),\n        kept_ok(ts, rows, caps),\n    ensures\n        sem_ok(",
     "        ival0(b, ival),\n    ensures\n        sem_ok("),
    ("N6 box_ok without the capacities of the kept table as its premise", M,
     "    kept_ok(ts, rows, caps) ==> forall|a: Seq<u16>, bb: Seq<u16>, cc: Seq<u16>|",
     "    forall|a: Seq<u16>, bb: Seq<u16>, cc: Seq<u16>|"),
    ("N7 lpre without the selected rows", S,
     "    &&& lsum(c, upto(ip.nl as int)) == ip.r\n    &&& forall|t: int| 0 <= t < sel.len() ==> lsum(c, ip.rlab(#[trigger] sel[t] as int)) <= ip.caps[sel[t] as int]\n}",
     "    &&& lsum(c, upto(ip.nl as int)) == ip.r\n}"),
    ("N8 box_setup without the test that the value of an element is the matrix of its label", M,
     "        if lf.ival[x] as usize != b.lay.elab[x] as usize + 1 {\n            return (None, rep);\n        }\n",
     ""),
    ("N9 box_setup without the comparison of the target with trows", M,
     "        if lf.trows[i] != trows[i] {\n            return (None, rep);\n        }\n",
     ""),
    ("N10 box_setup without the test that every group element passed", M,
     "    rep.n_ok = n_ok;\n    if !gc.all() {\n        return (None, rep);\n    }\n",
     "    rep.n_ok = n_ok;\n"),
    ("N11 ip0_make with the row of rank two in the place of rank one", M,
     "    iprows.push(q1);\n    iprows.push(q2);\n    iprows.push(q3);\n",
     "    iprows.push(q2);\n    iprows.push(q1);\n    iprows.push(q3);\n"),
    ("N12 ip0_make with the capacity 2 for the row of a label", M,
     "        iprows.push(r);\n        ipcaps.push(1);\n",
     "        iprows.push(r);\n        ipcaps.push(2);\n"),
    ("N13 ip0_make with the label v in place of v - 1 in a row of the kept table", M,
     "            r.push(v - 1);\n        }\n        iprows.push(r);\n        ipcaps.push(caps[i] as i64);",
     "            r.push(v);\n        }\n        iprows.push(r);\n        ipcaps.push(caps[i] as i64);"),
    ("N14 cover_check that goes on when a type is in no box", M,
     "                if !found {\n                    return false;\n                }\n",
     ""),
    ("N15 theorem_main without the cover of the boxes", M,
     "        tc ==> types_ok(ts0),\n        boxes_cover(boxes, tc),\n",
     "        tc ==> types_ok(ts0),\n"),
    ("N16 theorem_main without the premise on the types", M,
     "        kept_ok(ts0, rows, caps),\n        tc ==> types_ok(ts0),\n        boxes_cover(boxes, tc),\n",
     "        kept_ok(ts0, rows, caps),\n        boxes_cover(boxes, tc),\n"),
    ("N17 theorem_main without the bound of the points", M,
     "        is_mm3(ts0),\n        points_ok(ts0),\n        kept_ok(ts0, rows, caps),\n        tc ==> types_ok(ts0),",
     "        is_mm3(ts0),\n        kept_ok(ts0, rows, caps),\n        tc ==> types_ok(ts0),"),
    ("N18 rank3_exec that calls a matrix of rank two a matrix of rank one", M,
     "    } else if (r0 == 0 || r1 == 0 || r0 == r1) && (r0 == 0 || r2 == 0 || r0 == r2) && (r1 == 0 || r2 == 0 || r1 == r2) {\n        1\n    } else {\n        2\n    }\n}\n\n/// The labels of the matrices of rank k",
     "    } else {\n        1\n    }\n}\n\n/// The labels of the matrices of rank k"),
    # the box job by job (src/box_run.rs) and the setup that it shares with box_prove
    ("N19 FlagPred without a meaning: a flag that is set says nothing", B,
     "    open spec fn atomic_inv(k: bool, v: bool, g: ()) -> bool {\n        v ==> k\n    }",
     "    open spec fn atomic_inv(k: bool, v: bool, g: ()) -> bool {\n        true\n    }"),
    ("N20 lemma_no_hard without the premise that the hard list is empty", B,
     "        leaves_done(leaves, lf),\n        lf.hard@.len() == 0,\n    ensures",
     "        leaves_done(leaves, lf),\n    ensures"),
    ("N21 BoxWorker::run that goes on when the hard leaves are not refuted", B,
     "            self.dead = true;\n            if !ok {\n                return (false, st);\n            }\n",
     "            self.dead = true;\n"),
    ("N22 BoxWorker::run without the lemma for a job with no hard leaf", B,
     "            proof {\n                lemma_no_hard(md, self.s.leaves@, &self.lf);\n            }\n",
     ""),
    ("N23 BoxWorker::run on a dead worker", B,
     "        if self.dead || j >= self.sh.jobs.len() {\n            return (false, zero);\n        }",
     "        if j >= self.sh.jobs.len() {\n            return (false, zero);\n        }"),
    ("N24 BoxShared::finish that goes on when a job has no flag", B,
     "                if !v {\n                    return (false, nck);\n                }\n",
     ""),
    ("N25 BoxShared::finish that gives the box without the premise on the marked jobs", B,
     "            res.0 ==> (self.claim() ==> self.statement()),\n            res.0 && res.1 == 0 ==> self.statement(),",
     "            res.0 ==> self.statement(),"),
    ("N26 BoxShared::finish that does not count the marked jobs", B,
     "            if self.ck[j] {\n                nck = nck + 1;\n            } else {",
     "            if self.ck[j] {\n            } else {"),
    ("N27 BoxShared::inv without the cover by the jobs", B,
     "        &&& covered_by(self.md, self.jobs@)\n",
     ""),
    ("N28 BoxShared::new with the statement of job 0 behind every flag", B,
     "            let ghost k = job_refuted(mdg, tsv, iv, as_ints(jobs@[j as int]@));",
     "            let ghost k = job_refuted(mdg, tsv, iv, as_ints(jobs@[0]@));"),
    ("N29 BoxShared::new that marks every job", B,
     "            ck.push(false);\n",
     "            ck.push(true);\n"),
    ("N30 box_setup that gives the box without the search", M,
     "            &&& all_refuted(x.1.md, trows@, x.2.ival@) ==> box_ok(\n",
     "            &&& box_ok(\n"),
    ("N31 box_prove that returns true when the search on threads failed", M,
     "        proof {\n            if ok {\n                assert(all_refuted(bg.md, ts, ival));\n            }\n        }\n        (ok, rep)",
     "        (true, rep)"),
    ("N32 BoxWorker::run that sets the flag of job 0 for every job", B,
     "        let fl = &sh.flags[j];\n        atomic_with_ghost!(fl => store(true); ghost g => {",
     "        let fl = &sh.flags[0];\n        atomic_with_ghost!(fl => store(true); ghost g => {"),
]
os.makedirs(out, exist_ok=True)
log = open(os.path.join(out, "controls.log"), "w")
only = sys.argv[3].split(",") if len(sys.argv) > 3 else None
for name, f, old, new in controls:
    if only and name.split()[0] not in only:
        continue
    work = os.path.join(out, "work")
    if os.path.exists(work):
        shutil.rmtree(work)
    os.makedirs(work)
    shutil.copytree(os.path.join(src, "src"), os.path.join(work, "src"))
    shutil.copy(os.path.join(src, "build.sh"), work)
    p = os.path.join(work, f)
    s = open(p).read()
    assert s.count(old) == 1, (name, s.count(old))
    open(p, "w").write(s.replace(old, new))
    r = subprocess.run(["sh", "build.sh"], cwd=work, capture_output=True, text=True)
    res = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith("verification results") or l.startswith("error: aborting")]
    verdict = "REJECTED" if r.returncode != 0 else "ACCEPTED (a control failed)"
    line = "%s: %s; %s" % (name, verdict, "; ".join(res))
    print(line, flush=True)
    log.write(line + "\n")
    log.flush()
log.close()
