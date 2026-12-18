#!/usr/bin/env python3
"""Negative controls of the speed work (src/ip_search.rs, src/ip_bits.rs: the short rows, the window, the two-row
bound, and since 2026-12-18 the loop of child_rows without branches on the data): each planted change must make
Verus report errors.
usage: python3 controls_speed.py CRATE_DIR WORK_DIR [N...]   (CRATE_DIR holds src/ and build.sh; the log goes to WORK_DIR)"""
import os
import shutil
import subprocess
import sys

src, out = sys.argv[1], sys.argv[2]
only = set(sys.argv[3:])
Q = "src/ip_search.rs"
I = "src/ip_bits.rs"
controls = [
    ("S1 child_rows: the two-row bound with >= in place of >", Q,
     "            if g1 + g2 > cnt - need2 as u32 {",
     "            if g1 + g2 >= cnt - need2 as u32 {"),
    ("S2 child_rows: row 2 counted without its room", Q,
     "                let gj: u32 = if c2 > resj as u32 { c2 - resj as u32 } else { 0 };",
     "                let gj: u32 = c2;"),
    ("S3 child_rows: cu2 that keeps the elements of row 1", Q,
     "            cu2[wlo] = cw0 & !b0;",
     "            cu2[wlo] = cw0;"),
    ("S4 row_head: the bit of u from the wrong word of the window", Q,
     "                (a0, a1, (a0 >> s) & 1 == 1)",
     "                (a0, a1, (a1 >> s) & 1 == 1)"),
    ("S5 child_rows: the short row of the child with its two words swapped", Q,
     "                    self.actw.set((d + 1) * WS + n_out, (a0, a1));",
     "                    self.actw.set((d + 1) * WS + n_out, (a1, a0));"),
    ("S6 child_rows: the child always has its short rows", Q,
     "            self.actw_on.set(d + 1, n_out <= WS);",
     "            self.actw_on.set(d + 1, true);"),
    ("S7 child_rows: the window one word too early", Q,
     "        let deep = u / 64 >= wlo;",
     "        let deep = u / 64 + 1 >= wlo;"),
    ("S8 child_rows: the short rows of depth d without the test that it has them", Q,
     "        let win = deep && self.actw_on[d];",
     "        let win = deep;"),
    ("S9 wlo_exec: the window one word too high", Q,
     "    if nw >= 2 {\n        nw - 2\n    } else {",
     "    if nw >= 2 {\n        nw - 1\n    } else {"),
    ("S10 lemma_window_and without the premise that b lies in the window", I,
     "        wlo + 2 <= IW,\n        forall|x: int| #[trigger] ibit(b, x) ==> 64 * wlo <= x < 64 * wlo + 128,\n    ensures",
     "        wlo + 2 <= IW,\n    ensures"),
    ("S11 lemma_dead2 with any g2", Q,
     "            g2 == 0 || g2 == ccount(andp(andnp(mpred(cu), md.rowp(r1)), md.rowp(r2)), INB as int) - res2,\n",
     ""),
    ("S12 child_rows: the row that saves most kept with the room of the row before it", Q,
     "                let gk: u32 = if keep { inc - res2 as u32 } else { 0 };",
     "                let gk: u32 = if keep { inc - res as u32 } else { 0 };"),
    # the loop without branches on the data (2026-12-18)
    ("B1 child_rows: the end of the list of the child moves on every row", Q,
     "                n_out = if keep { n_out + 1 } else { n_out };",
     "                n_out = n_out + 1;"),
    ("B2 child_rows: the entry of the child with the room before u", Q,
     "                self.act.set((d + 1) * nr + n_out, (ri, res2));",
     "                self.act.set((d + 1) * nr + n_out, (ri, res));"),
    ("B3 child_rows: the test of a dead child with >= in place of >", Q,
     "((need2 as u64) + (inc as u64) > (cnt as u64) + (res2 as u64))",
     "((need2 as u64) + (inc as u64) >= (cnt as u64) + (res2 as u64))"),
    ("B4 child_rows: the row that saves most at its place in the list of the parent", Q,
     "                k1 = if better { n_out } else { k1 };",
     "                k1 = if better { k } else { k1 };"),
]
os.makedirs(out, exist_ok=True)
log = open(os.path.join(out, "controls_speed.log"), "w")
for name, f, old, new in controls:
    if only and name.split()[0] not in only:
        continue
    work = os.path.join(out, "work")
    if os.path.exists(work):
        shutil.rmtree(work)
    os.makedirs(work)
    shutil.copytree(os.path.join(src, "src"), os.path.join(work, "src"))
    shutil.copy(os.path.join(src, "build.sh"), work)
    p = os.path.join(work, f)
    s = open(p).read()
    assert s.count(old) == 1, (name, s.count(old))
    open(p, "w").write(s.replace(old, new))
    r = subprocess.run(["sh", "build.sh"], cwd=work, capture_output=True, text=True)
    res = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith("verification results") or l.startswith("error: aborting")]
    verdict = "REJECTED" if r.returncode != 0 else "ACCEPTED (a control failed)"
    line = "%s: %s; %s" % (name, verdict, "; ".join(res))
    print(line, flush=True)
    log.write(line + "\n")
    log.flush()
log.close()
