#!/usr/bin/env python3
"""Negative controls of stage R4: each planted change must make Verus report errors.
usage: python3 controls.py CRATE_DIR WORK_DIR      (CRATE_DIR holds src/ and build.sh; the log goes to WORK_DIR)"""
import os
import shutil
import subprocess
import sys

src, out = sys.argv[1], sys.argv[2]
P, Q = "src/reduce.rs", "src/reduce_run.rs"
controls = [
    ("M1 theorem_reduction without the bound of the points", P,
     "        points_ok(ts0),\n        kept_ok(ts0, rows, caps),",
     "        kept_ok(ts0, rows, caps),"),
    ("M2 theorem_closure without distinct entries of the list", P,
     "        distinct(s, s.len() as int),\n        marks_ok(s, subs, sm),",
     "        marks_ok(s, subs, sm),"),
    ("M3 lemma_cap_transport without a one-to-one P", P,
     "        injective9(prow),\n        cap_ok(ts, k, r, n),",
     "        cap_ok(ts, k, r, n),"),
    ("M4 lemma_inj_count without a one-to-one map", P,
     "        forall|t1: int, t2: int| 0 <= t1 < r && 0 <= t2 < r && #[trigger] p(t1) && #[trigger] p(t2) && f(t1) == f(t2) ==> t1 == t2,\n    ensures\n        ccount(p, r) <= ccount(q, n),",
     "    ensures\n        ccount(p, r) <= ccount(q, n),"),
    ("M5 theorem_reduction without the premise that no listed sequence has a completion", P,
     "        admis_complete(rows, caps, tc, gtab, listed),\n        listed_refuted(ts0, listed),\n    ensures\n        rank_ge_23(),",
     "        admis_complete(rows, caps, tc, gtab, listed),\n    ensures\n        rank_ge_23(),"),
    ("M12 theorem_reduction without the premise on the types", P,
     "        tc ==> types_ok(ts0),\n        admis_complete(rows, caps, tc, gtab, listed),",
     "        admis_complete(rows, caps, tc, gtab, listed),"),
    ("M6 closure_class that passes every closure test", Q,
     "            if !found {\n                return false;\n            }\n",
     ""),
    ("M7 closure_class with a capacity of a sub-list that is one too small", Q,
     "        kk.push(22 - l);",
     "        kk.push(21 - l);"),
    ("M8 list_cap that accepts a row with neither reason", Q,
     "    } else {\n        false\n    }\n}\n\n/// **Every point has the bound 21**",
     "    } else {\n        true\n    }\n}\n\n/// **Every point has the bound 21**"),
    ("M9 points_check with the bound 20", Q,
     "            &st.pinvs[g],\n            21,\n        ) {",
     "            &st.pinvs[g],\n            20,\n        ) {"),
    ("M10 kept_check that skips the rows", Q,
     "        if !list_cap(ld, st, cc, &rows[i], rc[i] as usize, rg[i] as usize, caps[i]) {\n            return false;\n        }\n",
     ""),
    ("M11 reduction_check without the points", Q,
     "    if !points_check(ld, st, pc, pg) {\n        return false;\n    }\n",
     ""),
]
os.makedirs(out, exist_ok=True)
log = open(os.path.join(out, "controls.log"), "w")
for name, f, old, new in controls:
    work = os.path.join(out, "work")
    if os.path.exists(work):
        shutil.rmtree(work)
    os.makedirs(work)
    shutil.copytree(os.path.join(src, "src"), os.path.join(work, "src"))
    shutil.copy(os.path.join(src, "build.sh"), work)
    p = os.path.join(work, f)
    s = open(p).read()
    assert s.count(old) == 1, name
    open(p, "w").write(s.replace(old, new))
    r = subprocess.run(["sh", "build.sh"], cwd=work, capture_output=True, text=True)
    res = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith("verification results") or l.startswith("error: aborting")]
    verdict = "REJECTED" if r.returncode != 0 else "ACCEPTED (a control failed)"
    line = "%s: %s; %s" % (name, verdict, "; ".join(res))
    print(line)
    log.write(line + "\n")
    log.flush()
log.close()
