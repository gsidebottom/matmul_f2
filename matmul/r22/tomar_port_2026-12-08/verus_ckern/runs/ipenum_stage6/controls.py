"""Negative controls of stage 6 (ip_job.rs, the split in ip_search.rs and ip_leaf.rs): each plants one bug in a copy
of the crate; Verus must reject every one, except the control marked EXPECT_ACCEPT (the replay from the root, which
keeps no depth of the previous job: keeping them is only faster).

usage: python3 controls.py CRATE_DIR WORK_DIR   (CRATE_DIR = verus_ckern; the copies go to WORK_DIR/ctl6)
output: controls.log in this folder came from this script on the final code."""
import os, shutil, subprocess, sys
V, S = sys.argv[1], sys.argv[2]
J, L, Q = "ip_job.rs", "ip_leaf.rs", "ip_search.rs"
# (name, file, old, new, occurrences of old)
controls = [
    # the split in dfs
    ("split_job_not_listed", Q, "            lf.job(md, &self.set);\n", "", 1),
    ("split_leaves_not_added", Q, "                self.leaves = Ghost(l0.union(ext(p)));\n", "", 1),
    ("split_adds_sequences_of_no_job", Q, "                self.leaves = Ghost(l0.union(ext(p)));",
     "                self.leaves = Ghost(l0.union(ext(p)).union(ext(Seq::<int>::empty())));", 1),
    ("split_one_depth_late", Q, "        if lf.split > 0 && d == lf.split {", "        if lf.split > 0 && d == lf.split + 1 {", 1),
    # the jobs in the leaf
    ("job_not_in_jset", L, "            self.jset = Ghost(jset0.insert(s));\n", "", 1),
    ("job_prefix_one_short", L, "        for t in 0..n\n            invariant\n                n == set.len(),\n                h@ == set@.subrange(0, t as int),",
     "        for t in 0..(n - 1)\n            invariant\n                n == set.len(),\n                h@ == set@.subrange(0, t as int),", 1),
    ("inv_allows_split_with_complete", L, "        &&& self.split > 0 ==> !self.complete\n", "", 1),
    ("same_without_split", L, "        &&& self.split == o.split\n", "", 1),
    ("done_insert_without_job", L, "        lf.split > 0 ==> lf.in_job(p),\n", "", 1),
    # the replay
    ("replay_no_legality_test", J, "        if !legal {", "        if false && !legal {", 1),
    ("replay_no_canonicity_test", J, "        if !okc {", "        if false && !okc {", 1),
    ("replay_pool_of_root", J, "            cu = i_and_andn(&pool, &md.above[ux], &fu);", "            cu = i_and_andn(&md.pool0, &md.above[ux], &fu);", 1),
    ("replay_rows_not_rebuilt", J, "            let dead = self.child_rows(md, d, ux, &cu, cnt, false);", "            let dead = false;", 1),
    ("lcp_without_compare", J, "        while lcp < plen && lcp < self.set.len() && self.set[lcp] == prefix[lcp]",
     "        while lcp < plen && lcp < self.set.len()", 1),
    ("keep_one_depth_too_many", J, "        while self.set.len() > lcp\n", "        while self.set.len() > lcp + 1\n", 1),
    ("fm_not_rebuilt", J, "        cn.fm = fm;\n", "", 1),
    ("whole_search_without_jobs", J, "    let s = run_jobs(md, lf, &top.jobs);", "    let s = run_jobs(md, lf, &Vec::new());", 1),
    ("EXPECT_ACCEPT_replay_from_root", J, "        while lcp < plen && lcp < self.set.len() && self.set[lcp] == prefix[lcp]",
     "        while false && lcp < plen && lcp < self.set.len() && self.set[lcp] == prefix[lcp]", 1),
]
for name, f, old, new, cnt in controls:
    d = os.path.join(S, "ctl6", name)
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
    # the first error and its place
    first = ""
    for i, l in enumerate(lines):
        if l.startswith("error") and "aborting" not in l:
            loc = next((m.strip()[4:] for m in lines[i + 1:i + 3] if m.strip().startswith("-->")), "")
            first = " | first: " + l[len("error: "):] + (" at " + loc if loc else "")
            break
    print(name, "exit", r.returncode, res[0].strip() if res else "(no results line)", "error lines", errs, first, flush=True)
print("DONE", flush=True)
