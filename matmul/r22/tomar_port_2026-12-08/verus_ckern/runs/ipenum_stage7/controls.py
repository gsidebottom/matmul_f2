"""Negative controls of stage 7 (ip_sym.rs, ip_orbit.rs): each plants one bug in a copy of the crate; Verus must reject
every one, except the control marked EXPECT_ACCEPT (the theorem run without the split: the split only changes the
order of the search).

usage: python3 controls.py CRATE_DIR WORK_DIR   (CRATE_DIR = verus_ckern; the copies go to WORK_DIR/ctl7)
output: controls.log in this folder came from this script on the final code."""
import os, shutil, subprocess, sys
V, S = sys.argv[1], sys.argv[2]
Y, O = "ip_sym.rs", "ip_orbit.rs"
# (name, file, old, new, occurrences of old)
controls = [
    # the check of the symmetry
    ("sym_without_nonzero_check", Y, "    if !nz_exec(bs) || !nz_exec(cs) {", "    if false && (!nz_exec(bs) || !nz_exec(cs)) {", 1),
    ("sym_compares_wrong_row", Y, "            if v != trows[9 * x + y2] {", "            if v != trows[9 * y2 + x] {", 1),
    ("sym_never_swaps", Y, "        let v = if sw {", "        let v = if false {", 1),
    ("values_not_compared", Y, "        if q != vals[g] {", "        if false && q != vals[g] {", 1),
    ("swap_keeps_the_order", Y, "        lemma_sym_transform2(tswap(t1), ts, qa, c, b, r, bs, cs);\n        lemma_act_range(bs, c);\n        lemma_act_range(cs, b);\n        assert(completion_of(ts, qa, act(bs, c), act(cs, b)));",
     "        lemma_sym_transform2(tswap(t1), ts, qa, c, b, r, bs, cs);\n        lemma_act_range(bs, c);\n        lemma_act_range(cs, b);\n        assert(completion_of(ts, qa, act(bs, b), act(cs, c)));", 1),
    ("perm_inverse_not_updated", Y, "        let si2 = |u: int| if si(u) == n - 1 { j } else { si(u) };", "        let si2 = |u: int| si(u);", 1),
    # the checks of the group
    ("rows_capacity_not_compared", O, "        if ip.caps[i] > ip.caps[j] {", "        if false && ip.caps[i] > ip.caps[j] {", 1),
    ("rows_one_direction_only", O, "        for t in 0..ri.len()\n            invariant", "        for t in 0..0usize\n            invariant", 1),
    ("pinv_second_loop_skipped", O, "        if l >= nl || perm[l] as usize != m {", "        if l >= nl {", 1),
    ("lift_to_own_label", O, "        let want = lay.fst[m] + (e - lay.fst[l]);", "        let want = lay.fst[l] + (e - lay.fst[l]);", 1),
    ("row_kept_one_direction", O, "    &&& forall|t: int| 0 <= t < ip.rlab(i).len() ==> lin(ip.rlab(j), perm[#[trigger] ip.rlab(i)[t]] as int)\n", "", 1),
    ("g_good_without_values", O, "    &&& forall|x: int| 0 <= x < b.md.nx ==> #[trigger] qval(prow, k, ival[x]) == ival[b.md.gimg(g, x)]\n", "", 1),
    # the descent and the run
    ("descent_on_the_same_solution", O, "        theorem_ip(ip, b, ts, ival, c2);", "        theorem_ip(ip, b, ts, ival, c);", 1),
    ("run_without_group_check", O, "    if !gc.all() {", "    if false && !gc.all() {", 1),
    ("run_without_hard_refutation", O, "    let ok = refute_all(&mut lf.kern, &insts);", "    let ok = true;", 1),
    ("EXPECT_ACCEPT_run_without_split", O, "    if split > 0 && split < md.r {", "    if false && split > 0 && split < md.r {", 1),
]
for name, f, old, new, cnt in controls:
    d = os.path.join(S, "ctl7", name)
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
