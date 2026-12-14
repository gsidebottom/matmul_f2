"""Negative controls of the entry point (ip_entry.rs): each plants one bug in a copy of the crate; Verus must reject
every one, except the control marked EXPECT_ACCEPT:
- the entry point does not test that every group element passed its check: the theorem functions test it
  themselves, so the run then fails rather than claims more.

usage: python3 controls.py CRATE_DIR WORK_DIR   (CRATE_DIR = verus_ckern; the copies go to WORK_DIR/ctle)
output: controls.log in this folder came from this script on the final code."""
import os, shutil, subprocess, sys
V, S = sys.argv[1], sys.argv[2]
E = "ip_entry.rs"
QUEUE = "            ip_theorem_queue(ip, b, &lf, &gc, &elab, vecs, split, heavy, split2, nt, hardmax)\n"
# (name, file, old, new, occurrences of old)
controls = [
    # the leaf is set up for other labels than those of the elements: every element gets the vector of label 0
    ("leaf_on_other_labels", E, "    let mut lf = match IpLeaf::new(&b.md, &b.lay.elab, vecs, e, maxnodes) {",
     "    let mut el0: Vec<u16> = Vec::new();\n    let mut q: usize = 0;\n    while q < b.md.nx\n        invariant\n            el0.len() == q,\n            q <= b.md.nx,\n        decreases b.md.nx - q,\n    {\n        el0.push(0);\n        q = q + 1;\n    }\n    let mut lf = match IpLeaf::new(&b.md, &el0, vecs, e, maxnodes) {", 1),
    # the leaf is set up for E = {0} instead of the E of the caller
    ("leaf_for_another_e", E, "    let mut lf = match IpLeaf::new(&b.md, &b.lay.elab, vecs, e, maxnodes) {",
     "    let e0: Vec<u16> = Vec::new();\n    let mut lf = match IpLeaf::new(&b.md, &b.lay.elab, vecs, &e0, maxnodes) {", 1),
    # every group element is marked as checked without a check
    ("group_marked_good_without_check", E, "    let mut gc = GroupCheck::new(b.md.ng);\n",
     "    let mut okv: Vec<bool> = Vec::new();\n    let mut q: usize = 0;\n    while q < b.md.ng\n        invariant\n            okv.len() == q,\n            q <= b.md.ng,\n        decreases b.md.ng - q,\n    {\n        okv.push(true);\n        q = q + 1;\n    }\n    let mut gc = GroupCheck { ok: okv };\n", 1),
    # the group is checked on one leaf and the theorem runs on another (what the driver could do before)
    ("theorem_on_another_leaf", E, QUEUE,
     "            let lf2 = match IpLeaf::new(&b.md, &elab, vecs, e, maxnodes) {\n                Some(x) => x,\n                None => {\n                    return (false, rep);\n                },\n            };\n            ip_theorem_queue(ip, b, &lf2, &gc, &elab, vecs, split, heavy, split2, nt, hardmax)\n", 1),
    # the group is checked on one model and the theorem runs on another
    ("theorem_on_another_model", E, QUEUE,
     "            let b2 = match build(ip, order) {\n                Some(x) => x,\n                None => {\n                    return (false, rep);\n                },\n            };\n            ip_theorem_queue(ip, b2, &lf, &gc, &elab, vecs, split, heavy, split2, nt, hardmax)\n", 1),
    # the entry point returns true whatever the theorem returned
    ("returns_true_without_the_theorem", E, "        (ok, rep)\n", "        (true, rep)\n", 2),
    # the entry point does not test that every group element passed
    ("EXPECT_ACCEPT_entry_skips_the_all_test", E, "    if !gc.all() {\n        return (false, rep);\n    }\n", "", 1),
]
only = sys.argv[3:] if len(sys.argv) > 3 else None
for name, f, old, new, cnt in controls:
    if only and name not in only:
        continue
    d = os.path.join(S, "ctle", name)
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    shutil.copytree(os.path.join(V, "src"), os.path.join(d, "src"))
    shutil.copy(os.path.join(V, "build.sh"), d)
    p = os.path.join(d, "src", f)
    t = open(p).read()
    n = t.count(old)
    if n != cnt:
        print(name, "PATTERN COUNT", n, flush=True)
        continue
    open(p, "w").write(t.replace(old, new))
    r = subprocess.run(["timeout", "900", "sh", "build.sh"], cwd=d, capture_output=True, text=True)
    out = r.stdout + r.stderr
    lines = out.split("\n")
    res = [l for l in lines if "verification results" in l]
    errs = sum(1 for l in lines if l.startswith("error"))
    first = ""
    for i, l in enumerate(lines):
        if l.startswith("error") and "aborting" not in l:
            loc = next((m.strip()[4:] for m in lines[i + 1:i + 3] if m.strip().startswith("-->")), "")
            first = " | first: " + l[len("error: "):] + (" at " + loc if loc else "")
            break
    print(name, "exit", r.returncode, res[0].strip() if res else "(no results line)", "error lines", errs, first, flush=True)
print("DONE", flush=True)
