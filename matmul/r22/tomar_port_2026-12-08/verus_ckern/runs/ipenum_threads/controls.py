"""Negative controls of the threaded theorem run (ip_threads.rs, IpLeaf::from_parts in ip_leaf.rs): each plants one bug
in a copy of the crate; Verus must reject every one, except the two controls marked EXPECT_ACCEPT:
- the threads refute their hard lists with the node limit of the search instead of hardmax: a smaller limit can only
  refute less, and the run then fails rather than claims more;
- with the shared counter, the main thread ignores a thread that panicked: the jobs of that thread are then in no
  list, and the check that every job is in a list makes the run fail.  (With fixed shares the same change is
  rejected: there the proof needs every thread.)

usage: python3 controls.py CRATE_DIR WORK_DIR   (CRATE_DIR = verus_ckern; the copies go to WORK_DIR/ctlt)
output: controls.log in this folder came from this script on the final code."""
import os, shutil, subprocess, sys
V, S = sys.argv[1], sys.argv[2]
T, L = "ip_threads.rs", "ip_leaf.rs"
# (name, file, old, new, occurrences of old)
controls = [
    # the threads with fixed shares of the jobs (thread t of nt takes the jobs t, t + nt, ...)
    ("thread_skips_hard_refutation", T, "    let ok = refute_all(&mut lf.kern, &insts);\n    if !ok {\n        return none;\n    }",
     "    let ok = true;\n    if !ok {\n        return none;\n    }", 1),
    ("thread_takes_every_job", T, "        j = j + nt;", "        j = j + 1;", 1),
    ("thread_runs_the_next_thread_jobs", T, "                    thread_work(mr, jr, pr, t, nt)", "                    thread_work(mr, jr, pr, (t + 1) % nt, nt)", 1),
    ("join_ignores_a_failed_thread", T, "                if !r.ok {\n                    return (false, zero, njobs);\n                }", "", 1),
    ("join_ignores_a_panic", T, "                sum.hash = sum.hash.wrapping_add(r.hash);\n            },\n            Result::Err(_) => {\n                return (false, zero, njobs);\n            },",
     "                sum.hash = sum.hash.wrapping_add(r.hash);\n            },\n            Result::Err(_) => {},", 1),
    ("parts_rows_not_checked", L, "            if trows[i] >= 512 {", "            if false && trows[i] >= 512 {", 1),
    # the threads that take the jobs from a shared counter
    ("queue_lists_a_job_not_run", T, "        if j >= n {\n            break;\n        }", "        if j >= n {\n            ran.push(0);\n            break;\n        }", 1),
    ("queue_skips_the_coverage_check", T, "        if !done[j] {\n            return (false, zero, njobs);\n        }", "", 1),
    ("queue_marks_jobs_of_a_failed_thread", T, "                if !r.st.ok {\n                    return (false, zero, njobs);\n                }", "", 1),
    ("EXPECT_ACCEPT_queue_ignores_a_panic", T, "                sum.hash = sum.hash.wrapping_add(r.st.hash);\n            },\n            Result::Err(_) => {\n                return (false, zero, njobs);\n            },",
     "                sum.hash = sum.hash.wrapping_add(r.st.hash);\n            },\n            Result::Err(_) => {},", 1),
    ("queue_thread_skips_hard_refutation", T, "    let ok = refute_hard(md, Ghost(s.leaves@), &mut lf, parts.hardmax);", "    let ok = true;", 1),
    ("hard_list_not_given_to_the_kernel", T, "    let ok = refute_all(&mut lf.kern, &insts);\n    if !ok {\n        return false;\n    }",
     "    let ok = true;\n    if !ok {\n        return false;\n    }", 1),
    # the heavy jobs split again
    ("refine_keeps_only_the_first_part", T, "            for i in 0..ns\n                invariant\n                    ns == sl.jobs.len(),",
     "            for i in 0..(if ns > 0 { 1usize } else { 0usize })\n                invariant\n                    ns == sl.jobs.len(),", 1),
    ("refine_splits_above_the_job", T, "        if j < heavy.len() && heavy[j] && p.len() < d2 && d2 < md.r {", "        if j < heavy.len() && heavy[j] && d2 < md.r {", 1),
    ("refine_drops_the_other_jobs", T, "            let v = p.clone();\n            out.push(v);", "            let v = p.clone();", 1),
    ("EXPECT_ACCEPT_hard_lists_with_the_search_limit", T, "        hardmax,\n    };", "        hardmax: lf.kern.maxnodes,\n    };", 2),
]
for name, f, old, new, cnt in controls:
    d = os.path.join(S, "ctlt", name)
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
