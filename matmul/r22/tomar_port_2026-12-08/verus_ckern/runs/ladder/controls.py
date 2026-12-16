#!/usr/bin/env python3
"""Negative controls of stage R3: each planted change must make Verus report errors.
usage: python3 controls.py CRATE_DIR WORK_DIR      (CRATE_DIR holds src/ and build.sh; the log goes to WORK_DIR)"""
import os
import shutil
import subprocess
import sys

src, out = sys.argv[1], sys.argv[2]
F = "src/ladder.rs"
controls = [
    ("L1 bound_tabs without the test of the bound against the class's bound", F,
     "        if l > self.lb[c] as i64 {\n            return false;\n        }\n        if !maps_onto(mu, &self.rmask[c], pt, pinv) {",
     "        if !maps_onto(mu, &self.rmask[c], pt, pinv) {"),
    ("L2 sym_tables without the test that P is one to one", F,
     "        if pinv[pt[v3] as usize] != v3 as u16 {\n            return None;\n        }\n",
     ""),
    ("L3 sym_tables without the check of the symmetry", F,
     "    if !check_sym(trows, 9, &w.prow, &w.bs, &w.cs, w.sw) {\n        return None;\n    }\n",
     "    if w.prow.len() != 9 {\n        return None;\n    }\n"),
    ("L4 maps_onto that tests the images only", F,
     "        if mk[v] {\n            let y = pinv[v];\n            if y >= 512 || !mu[y as usize] || pt[y as usize] != v as u16 {\n                return false;\n            }\n        }\n",
     ""),
    ("L5 raise without the theorem of the IP", F,
     "        if !ok {\n            return (false, rep);\n        }\n        let nb = (ip.r + 1) as u8;",
     "        let nb = (ip.r + 1) as u8;"),
    ("L6 raise without the comparison of E with the representative", F,
     "            if me[v] != self.rmask[c][v] {\n                return (false, empty_report());\n            }\n",
     ""),
    ("L7 rows_bounded that skips the rows with a capacity below R", F,
     "            if cap < r {\n                let m = match row_mask(ip, i, vecs, e, &elist) {",
     "            if cap < 0 {\n                let m = match row_mask(ip, i, vecs, e, &elist) {"),
    ("L8 mono with the two classes exchanged in the test", F,
     "        if !maps_into(&self.rmask[c], &self.rmask[c2], &pt) {",
     "        if !maps_into(&self.rmask[c2], &self.rmask[c], &pt) {"),
    ("L9 row_mask without the cosets of the labels", F,
     "            m.set(y as usize, true);\n            proof {\n                assert forall|v: int| 0 <= v < 512 implies #[trigger] m@[v] == (in_row(",
     "            proof {\n                assert forall|v: int| 0 <= v < 512 implies #[trigger] m@[v] == (in_row("),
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
