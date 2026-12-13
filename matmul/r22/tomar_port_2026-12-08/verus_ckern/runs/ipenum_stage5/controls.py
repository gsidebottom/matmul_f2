"""Negative controls of stage 5 (ip_leaf.rs, the leaf in ip_search.rs, Kern::solve_noroot in kload.rs): each plants
one bug in a copy of the crate; Verus must reject every one, except the control marked EXPECT_ACCEPT (the kernel with
the root test first: the root test only refutes more instances at the root).

usage: python3 controls.py CRATE_DIR WORK_DIR   (CRATE_DIR = verus_ckern; the copies go to WORK_DIR/ctl5)
output: controls.log in this folder came from this script on the final code."""
import os, shutil, subprocess, sys
V, S = sys.argv[1], sys.argv[2]
L, Q, K = "ip_leaf.rs", "ip_search.rs", "kload.rs"
# (name, file, old, new, occurrences of old, which occurrence to replace (0 = all))
controls = [
    ("qval_wrong_bit", L, "            q = q ^ (1u16 << (i as u16));", "            q = q ^ (1u16 << ((i + 1) as u16));", 1, 0),
    ("kills_skips_first_functional", L, "        if dot_exec(e, fx[i]) {\n            assert(dot(e, fx@[i as int]));",
     "        if i > 0 && dot_exec(e, fx[i]) {\n            assert(dot(e, fx@[i as int]));", 1, 0),
    ("kills_check_dropped", L, "            if !kills_exec(&fx, k, e[j]) {", "            if false && !kills_exec(&fx, k, e[j]) {", 1, 0),
    ("target_transposed", L, "                        row = row ^ mm3_row_exec(x, y);", "                        row = row ^ mm3_row_exec(y, x);", 1, 0),
    ("target_slice_k_kept", L, "            let mut row: u16 = 0;\n            if i < k {", "            let mut row: u16 = 0;\n            if i <= k {", 1, 0),
    ("value_zero_accepted", L, "            if q == 0 || q as usize >= xl {", "            if q as usize >= xl {", 1, 0),
    ("value_of_label_number", L, "            let q = qval_exec(&fx, k, v as u16);", "            let q = qval_exec(&fx, k, l as u16);", 1, 0),
    ("maxnodes_without_cache_lemma", L, "            k0.lemma_cache_same(&kern);\n", "", 1, 0),
    ("leaf_value_shifted", L, "            let v = self.ival[set[t] as usize];", "            let v = self.ival[set[(t + 1) % r] as usize];", 1, 0),
    ("leaf_abort_counted_refuted", L, "        if v <= 2 {\n            self.n_unsat", "        if v <= 2 || v == 4 {\n            self.n_unsat", 1, 0),
    ("leaf_hard_not_pushed", L, "            self.hard.push(h);\n", "", 1, 0),
    ("leaf_hset_not_updated", L, "                self.hset = Ghost(hset0.insert(s));\n", "", 1, 0),
    ("quotient_without_contraction", L, "            lemma_contract32(ts, a, b, c, r, fx[i], y);\n", "", 1, 0),
    ("coset_without_span_lemma", L, "            lemma_dot_span(e, m, n, fx[i]);\n", "", 1, 0),
    ("dfs_leaf_not_called", Q, "            lf.leaf(md, &self.set);\n", "", 1, 0),
    ("noroot_abort_as_refuted", K, "        } else if self.aborted {\n            4\n        } else {",
     "        } else if self.aborted {\n            2\n        } else {", 2, 2),
    ("EXPECT_ACCEPT_root_test_first", L, "        let v = self.kern.solve_noroot(&inst);", "        let v = self.kern.solve(&inst);", 1, 0),
]
for name, f, old, new, cnt, nth in controls:
    d = os.path.join(S, "ctl5", name)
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
    if nth == 0:
        t = t.replace(old, new)
    else:
        i = -1
        for _ in range(nth):
            i = t.index(old, i + 1)
        t = t[:i] + new + t[i + len(old):]
    open(p, "w").write(t)
    r = subprocess.run(["timeout", "600", "sh", "build.sh"], cwd=d, capture_output=True, text=True)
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
