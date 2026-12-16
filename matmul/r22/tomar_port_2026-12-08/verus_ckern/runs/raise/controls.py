#!/usr/bin/env python3
"""Negative controls of stage R2: each planted change must make Verus report errors.  usage: controls.py SRC_DIR OUT_DIR"""
import os, shutil, subprocess, sys
src, out = sys.argv[1], sys.argv[2]
controls = [
 ("C1 theorem_raise without the nonzero slice", "src/raise.rs",
  "        slice_nonzero(ts, elist),\n        forall|i: int|\n            0 <= i < ip.rows.len() ==> lb_ok(ts, #[trigger] row_space",
  "        forall|i: int|\n            0 <= i < ip.rows.len() ==> lb_ok(ts, #[trigger] row_space"),
 ("C2 row_space without the elements of E", "src/raise.rs",
  "    elist + Seq::new((512 * ip.rows[i].len()) as nat,",
  "    Seq::new((512 * ip.rows[i].len()) as nat,"),
 ("C3 labels_cover without the coset equation", "src/raise.rs",
  "        v < 512 && v != 0 && !elist.contains(v) ==> exists|l: int, m: u16| 0 <= l < nl && v == #[trigger] cosv(e, vecs, l, m)",
  "        v < 512 && v != 0 && !elist.contains(v) ==> exists|l: int, m: u16| 0 <= l < nl && 0 <= #[trigger] cosv(e, vecs, l, m)"),
 ("C5 span_exec keeps the zero combination", "src/raise.rs",
  "        if v != 0 && !has_elem(&elist, v) {",
  "        if !has_elem(&elist, v) {"),
 ("C6 nonzero_exec accepts a zero slice", "src/raise.rs",
  "                if tx_exec(&ts, xx, y) != 0 {",
  "                if tx_exec(&ts, xx, y) == 0 || true {"),
 ("C8 raise_prove without the theorem of the IP", "src/raise.rs",
  "    if !ok {\n        return (None, rep);\n    }\n    match check_raise(vecs, e, ip.nl) {",
  "    match check_raise(vecs, e, ip.nl) {"),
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
    verdict = "REJECTED" if (r.returncode != 0) else "ACCEPTED (a control failed)"
    line = "%s: %s; %s" % (name, verdict, "; ".join(res))
    print(line); log.write(line + "\n"); log.flush()
log.close()
