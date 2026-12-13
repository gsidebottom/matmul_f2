"""Negative controls of stage 4 (ip_build.rs): each plants one bug in a copy of the crate; Verus must reject every
one, except the control marked EXPECT_ACCEPT (the dedup of the group is not part of the proof).

usage: python3 controls.py CRATE_DIR WORK_DIR   (CRATE_DIR = verus_ckern; the copies go to WORK_DIR/ctl4b)
output: controls.log in this folder came from this script on the final code."""
import os, shutil, subprocess, sys
V, S = sys.argv[1], sys.argv[2]
F = "ip_build.rs"
controls = [
    ("rows_first_copy_only", "                i_set(&mut m, f + k);\n", "                if k == 0 {\n                    i_set(&mut m, f + k);\n                }\n", 1),
    ("next_always_next", "            next.push(\n                if k + 1 < u {\n                    (e + 1) as u16\n                } else {\n                    NONE\n                },\n            );", "            next.push((e + 1) as u16);", 1),
    ("lift_ignores_copy_number", "            let img = lay.fst[p[l] as usize] + (e - lay.fst[l]);", "            let img = lay.fst[p[l] as usize];", 1),
    ("kept_cap_plus_one", "        cap.push(c as u8);", "        cap.push((c + 1) as u8);", 1),
    ("gsuf_none", "            gsuf.set(base + e, best);", "            gsuf.set(base + e, NONE);", 1),
    ("ub_one_less", "            if cm < ub[l] {\n                ub.set(l, cm);\n            }", "            if cm < ub[l] && cm > 0 {\n                ub.set(l, cm - 1);\n            }", 1),
    ("order_not_all_seen", "        if !seen[l] {\n            return None;\n        }", "        if false {\n            return None;\n        }", 1),
    ("perm_not_one_to_one", "            if mark[pl] == stamp {\n                return None;\n            }", "            if false {\n                return None;\n            }", 1),
    ("perm_bounds_unchecked", "            if lay.ub[pl] != lay.ub[l] {\n                return None;\n            }", "", 1),
    ("label_twice_in_row", "            if mark[l as usize] == stamp {\n                return false;\n            }", "            if false {\n                return false;\n            }", 1),
    ("kept_at_equality", "        if (tot as i64) <= c || c >= r as i64 {", "        if (tot as i64) < c || c >= r as i64 {", 1),
    ("negative_cap_accepted", "        if ip.caps[i] < 0 {\n            return false;\n        }", "", 1),
    ("one_label_negative_cap_clamped", "        if ip.caps[i] < 0 {\n            return false;\n        }", "        if len != 1 && ip.caps[i] < 0 {\n            return false;\n        }", 1),
    ("binding_row_dropped", "        if (tot as i64) <= c || c >= r as i64 {", "        if (tot as i64) <= c + 1 || c >= r as i64 {", 1),
    ("converse_without_down_step", "                    lemma_down(ip, b, s, y, e);\n", "", 1),
    ("theorem_without_index_step", "            lemma_selq_index(q, nx, x - 1);\n", "", 1),
    ("EXPECT_ACCEPT_repeats_kept", "        if !ident && !repeat(&gperm, ng, nx, &q) {", "        if !ident {", 1),
]
for name, old, new, cnt in controls:
    d = os.path.join(S, "ctl4b", name)
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    shutil.copytree(os.path.join(V, "src"), os.path.join(d, "src"))
    shutil.copy(os.path.join(V, "build.sh"), d)
    p = os.path.join(d, "src", F)
    t = open(p).read()
    n = t.count(old)
    if n != cnt:
        print(name, "PATTERN COUNT", n, flush=True)
        continue
    open(p, "w").write(t.replace(old, new))
    r = subprocess.run(["timeout", "600", "sh", "build.sh"], cwd=d, capture_output=True, text=True)
    out = r.stdout + r.stderr
    res = [l for l in out.split("\n") if "verification results" in l]
    errs = sum(1 for l in out.split("\n") if l.startswith("error"))
    print(name, "exit", r.returncode, res[0].strip() if res else "(no results line)", "error lines", errs, flush=True)
print("DONE", flush=True)
