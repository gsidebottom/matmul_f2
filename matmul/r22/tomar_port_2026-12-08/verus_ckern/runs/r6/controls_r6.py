#!/usr/bin/env python3
"""Negative controls of stage R6 (src/main_theorem.rs, rank_prove): each planted change must make Verus report
errors in the build with sets of 512 elements.
usage: python3 controls_r6.py CRATE_DIR WORK_DIR [N...]   (CRATE_DIR holds src/ and build.sh; the log goes to WORK_DIR)"""
import os
import shutil
import subprocess
import sys

src, out = sys.argv[1], sys.argv[2]
only = set(sys.argv[3:])
M = "src/main_theorem.rs"
controls = [
    ("R1 the result of the cover check is not used", M,
     "    if !ok_cover {\n        return (false, false);\n    }\n", ""),
    ("R2 the first box is not run, and it is not claimed", M,
     "        if b.claimed {\n            no_claim = false;",
     "        if b.claimed || j == 0 {\n            no_claim = false;"),
    ("R3 the result of the check of the kept table is not used", M,
     "    if !ok_kept {\n        return (false, false);\n    }\n", ""),
    ("R4 the result of the check of the points is not used", M,
     "    if !ok_points {\n        return (false, false);\n    }\n", ""),
    ("R5 the boxes on the capacities of the closure classes, not on those of the kept table that kept_check checked", M,
     "                &rows,\n                &caps,\n                b.r1,",
     "                &rows,\n                &cc,\n                b.r1,"),
    ("R6 the contract without the claim on the bounds of the start", M,
     "res.0 ==> (rr_premise(reps@, rr@) && (rr_premise(reps@, rr@) ==> rr_premise(reps@, start@)) && claims_hold(",
     "res.0 ==> (rr_premise(reps@, rr@) && claims_hold("),
    ("R7 the contract without the claims of the boxes", M,
     "        res.0 ==> (rr_premise(reps@, rr@) && (rr_premise(reps@, rr@) ==> rr_premise(reps@, start@)) && claims_hold(\n            boxes@,\n            rows_view(rows@),\n            caps_view(caps@),\n        ) && (tc ==> types_hold()) ==> rank_ge_23()),",
     "        res.0 ==> (rr_premise(reps@, rr@) && (rr_premise(reps@, rr@) ==> rr_premise(reps@, start@)) && (tc ==> types_hold()) ==> rank_ge_23()),"),
    ("R8 the contract without the premise on the types", M,
     "        ) && (tc ==> types_hold()) ==> rank_ge_23()),",
     "        ) ==> rank_ge_23()),"),
    ("R9 no claim reported without the comparison of the start with RR's bounds", M,
     "    (true, from_rr && no_claim)", "    (true, no_claim)"),
    ("R10 a claimed box does not count as a claim", M,
     "        if b.claimed {\n            no_claim = false;\n        } else {",
     "        if b.claimed {\n        } else {"),
    ("R11 the cover check of other boxes (r1 and r2 swapped)", M,
     "        tri.push((boxes[j3].r1, boxes[j3].r2, boxes[j3].r3));",
     "        tri.push((boxes[j3].r2, boxes[j3].r1, boxes[j3].r3));"),
    ("R12 the main theorem without the type condition of the cover", M,
     "            theorem_main(ts0, rowsv, capsv, bxs, tc);",
     "            theorem_main(ts0, rowsv, capsv, bxs, false);"),
]
os.makedirs(out, exist_ok=True)
log = open(os.path.join(out, "controls_r6.log"), "w")
n_rej = 0
n_run = 0
for name, f, old, new in controls:
    key = name.split()[0]
    if only and key not in only:
        continue
    d = os.path.join(out, "crate_" + key)
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    shutil.copytree(os.path.join(src, "src"), os.path.join(d, "src"))
    shutil.copy(os.path.join(src, "build.sh"), d)
    p = os.path.join(d, f)
    t = open(p).read()
    if t.count(old) != 1:
        print(f"{name}: the old text occurs {t.count(old)} times", file=log, flush=True)
        print(f"{name}: SETUP FAILED")
        continue
    open(p, "w").write(t.replace(old, new))
    r = subprocess.run(["sh", "build.sh", "--cfg", 'feature="wide"'], cwd=d, capture_output=True, text=True)
    res = [l for l in (r.stdout + r.stderr).splitlines() if "verification results" in l]
    errs = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith("error")]
    rejected = r.returncode != 0
    n_run += 1
    n_rej += rejected
    line = f"{name}: {'REJECTED' if rejected else 'ACCEPTED (the control failed)'}; {res[-1].strip() if res else 'no result line'}; first error: {errs[0] if errs else '-'}"
    print(line, file=log, flush=True)
    print(line)
    shutil.rmtree(d, ignore_errors=True)
print(f"{n_rej} of {n_run} planted changes rejected", file=log, flush=True)
print(f"{n_rej} of {n_run} planted changes rejected")
