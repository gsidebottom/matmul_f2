#!/usr/bin/env python3
"""Negative controls of the check of a found scheme (src/scheme.rs): each planted change must make Verus report
errors.  The changes are all in src/scheme.rs, and no other module uses it, so Verus checks only that module
(--verify-module scheme; Verus does not allow --no-cheating with it).  The unchanged crate is checked in full by
build.sh, with --no-cheating.
usage: python3 controls.py CRATE_DIR WORK_DIR      (CRATE_DIR holds src/; the log goes to WORK_DIR/controls.log)"""
import os
import shutil
import subprocess
import sys

src, out = sys.argv[1], sys.argv[2]
verus = os.environ.get("VERUS", os.path.expanduser("~/tools/verus/verus-arm64-macos/verus"))
F = "src/scheme.rs"
controls = [
    ("S1 check_scheme that tries only the functionals below 256", F,
     "    while xx < 512\n",
     "    while xx < 256\n"),
    ("S2 check_scheme without the test that a first factor is outside E", F,
     "        if a[t] == 0 || a[t] >= 512 || has_elem(&elist, a[t]) || b[t] == 0",
     "        if a[t] == 0 || a[t] >= 512 || b[t] == 0"),
    ("S3 check_scheme without the test that a second factor is nonzero", F,
     "|| has_elem(&elist, a[t]) || b[t] == 0 || b[t] >= 512 ||",
     "|| has_elem(&elist, a[t]) || b[t] >= 512 ||"),
    ("S4 check_scheme that compares only the rows y < 8", F,
     "            for y in 0..9usize\n",
     "            for y in 0..8usize\n"),
    ("S5 fsum_exec that leaves out the test of the second factor", F,
     "        if dot_exec(a[t], xx) && (b[t] >> (y as u16)) & 1 == 1 {\n",
     "        if dot_exec(a[t], xx) {\n"),
    ("S6 kills_exec that skips the first vector of the list", F,
     "    for j in 0..s.len()\n",
     "    for j in 1..s.len()\n"),
    ("S7 check_scheme that claims R(E) <= r - 1 (no bound r) in place of no bound r + 1", F,
     "            &&& forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> !lb_ok(ts, elist@, a.len() + 1)\n",
     "            &&& forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> !lb_ok(ts, elist@, a.len() as int)\n"),
]
os.makedirs(out, exist_ok=True)
log = open(os.path.join(out, "controls.log"), "w")
for name, f, old, new in controls:
    work = os.path.join(out, "work")
    if os.path.exists(work):
        shutil.rmtree(work)
    os.makedirs(work)
    shutil.copytree(os.path.join(src, "src"), os.path.join(work, "src"))
    p = os.path.join(work, f)
    s = open(p).read()
    assert s.count(old) == 1, (name, s.count(old))
    open(p, "w").write(s.replace(old, new))
    r = subprocess.run([verus, "src/lib.rs", "--crate-type=lib", "--crate-name", "ckern_verified", "--triggers-mode",
                        "silent", "--verify-module", "scheme"], cwd=work, capture_output=True, text=True)
    res = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith("verification results") or l.startswith("error: aborting")]
    verdict = "REJECTED" if r.returncode != 0 else "ACCEPTED (a control failed)"
    line = "%s: %s; %s" % (name, verdict, "; ".join(res))
    print(line, flush=True)
    log.write(line + "\n")
    log.flush()
log.close()
