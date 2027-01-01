#!/usr/bin/env python3
# patch_sym.py: ccore_orig.rs -> ccore_sym.rs, the group rule (set_grpsym) beside --gauge and --pairsym.
#
# The rule.  At a node below the root where no group of equal first factors is partly assigned, let H be the elements
# of GL4 that fix every assigned pair (as --pairsym), and let the branching term l be in a group g of k > 1 terms
# (all unassigned).  When H is more than the identity, l becomes the head of g, and in the subtree:
#   (A) the pair (b_l, c_l) is the least of its H-orbit (key b * 4096 + c; the listing of --pairsym with H);
#   (B) b_l is the least nonzero vector of the span V of the group's b: its leading bit is at most 12 - k, and every
#       other member of g has its leading bit above it; the other members, in the order of the terms, are the reduced
#       echelon basis of their own span U (gauge_of over g without l), not reduced at the leading bit of b_l;
#   (C) c_l is the least of its coset c_l + span(c_j : j in g, j != l): it has a 0 at the leading bit of every nonzero
#       vector of that span (order_bad, as the other members get their pairs).
# Why it keeps a completion (the premise of --gauge: M_g = sum over g of b c^T has rank k in every completion).  Let
# S be a completion that extends the node and has every untouched group in reduced echelon form and every split group
# in this form.  Over h in H and G in GL_k (acting on g), take the least pair (key b * 4096 + c) that term l has in
# h G S.  The set of these pairs is closed under H, so the least is the least of its H-orbit (A).  For a fixed h the
# pairs of term l over G are the (b, c) with b in V \ 0 and c in the coset c + span(other c) (G fixing b_l moves c_l
# by the c of the other members), so the least has b = min(V \ 0), whose leading bit is below that of every other
# vector of V (B), and c least in its coset (C).  Then GL_{k-1} on the other members (it fixes b_l and c_l: the
# other b span the hyperplane U of V that c_l fixes) makes them the echelon basis of U, and each other untouched group
# returns to its echelon form by its own GL.  h fixes every assigned pair and these GL act on unassigned groups only
# (no group is partly assigned), so the result extends the node and has the pair of l that the rule lists.
# Deeper nodes: --pairsym needs no partly assigned group (unchanged), and a later application of this rule to
# another group g2 needs the same, so g is then complete and h2 fixes its pairs: (A) to (C) stay true.
# Only the depth-first search (expand) applies it; root_expand and expand_at (leafcheck's GPU path) do not.
import sys
src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()

def rep(a, b, count=1):
    global s
    n = s.count(a)
    assert n == count, f"expected {count} of {a[:80]!r}, found {n}"
    s = s.replace(a, b)

# fields
rep("    pub allsol: Option<Box<dyn FnMut(&[usize], &[u16], &[u16]) -> bool + Send + 'a>>,\n    pub nsol: u64,\n}",
    "    pub allsol: Option<Box<dyn FnMut(&[usize], &[u16], &[u16]) -> bool + Send + 'a>>,\n    pub nsol: u64,\n"
    "    pub grpsym: bool,                    // the group rule (patch_sym.py)\n"
    "    head: [u8; MAXR],                    // per group (its first term): the head term of the group rule, 255: none\n"
    "    pub gs_stat: [u64; 4],               // nodes where the rule applied, pairs listed there, pairs (C) dropped, -\n"
    "}")
rep("cands: (0..MAXR + 1).map(|_| Vec::new()).collect(), allsol: None, nsol: 0 }",
    "cands: (0..MAXR + 1).map(|_| Vec::new()).collect(), allsol: None, nsol: 0, grpsym: false, head: [255u8; MAXR], gs_stat: [0; 4] }")
rep("        self.nsol = 0;\n        for c in self.lastdead.iter() { c.set(255); }",
    "        self.nsol = 0; self.head = [255u8; MAXR];\n        for c in self.lastdead.iter() { c.set(255); }")
rep("    pub fn set_gauge(&mut self, on: bool) { self.gauge = on; }",
    "    pub fn set_gauge(&mut self, on: bool) { self.gauge = on; }\n    pub fn set_grpsym(&mut self, on: bool) { self.grpsym = on; }")

# gauge_of: the split groups
rep("""    #[inline] fn gauge_of(&self, l: usize) -> (u16, u16) {
        let g = self.grp[l];
""", """    #[inline] fn gauge_of(&self, l: usize) -> (u16, u16) {
        let g = self.grp[l];
        let hd = self.head[g] as usize;
        if hd < MAXR {
            if hd == l {
                // the head (being listed): the least vector of V, below the leading bits of the k - 1 others
                let hi = NB as i32 - self.gsz[g] as i32;
                if hi < 0 { return (0, 0); }
                return (0, ((1u32 << (hi + 1)) - 1) as u16);
            }
            // another member: the echelon basis of U over the members but the head, leading bits above the head's
            let ph = 15 - self.bb[hd].leading_zeros() as i32;
            let (mut below, mut above) = (0i32, 0i32);
            for t in 0..self.r { if t != l && t != hd && self.grp[t] == g { if t < l { below += 1; } else { above += 1; } } }
            let (mut lo, mut hi) = (ph + 1 + below, NB as i32 - 1 - above);
            let (mut zero, mut forbid) = (0u16, 0u16);
            let mut p = 0i32;
            for t in 0..self.r { if t != hd && self.grp[t] == g {
                if t != l && (self.assigned >> t) & 1 == 1 {
                    let h2 = 15 - self.bb[t].leading_zeros() as i32;
                    if t < l { zero |= 1 << h2; lo = lo.max(h2 + (below - p)); }
                    else { forbid |= self.bb[t]; hi = hi.min(h2 - (p - below)); }
                }
                p += 1;
            } }
            if lo > hi { return (zero, 0); }
            let allowed = ((((1u32 << (hi + 1)) - 1) as u16) & !(((1u32 << lo) - 1) as u16)) & !forbid;
            return (zero, allowed);
        }
""")

# children: the decision
rep("""    fn children(&mut self, l: usize, sym_now: bool, cand: &mut Vec<(u16, u16)>) {
        cand.clear();
        let psym = self.pairsym && self.cl.usesym && self.gsz[self.grp[l]] == 1 && !self.mixed_group();
        let t0 = (0..self.r).find(|&t| (self.assigned >> t) & 1 == 1);""",
"""    fn children(&mut self, l: usize, sym_now: bool, cand: &mut Vec<(u16, u16)>, allow_gs: bool) {
        cand.clear();
        let mixed = self.mixed_group();
        let psym = self.pairsym && self.cl.usesym && self.gsz[self.grp[l]] == 1 && !mixed;
        let t0 = (0..self.r).find(|&t| (self.assigned >> t) & 1 == 1);
        let gsym = allow_gs && self.grpsym && self.gauge && self.pairsym && self.cl.usesym && self.gsz[self.grp[l]] > 1 && !mixed
            && t0.is_some() && !sym_now && self.head[self.grp[l]] == 255;""")
rep("""        if psym && !rootsym { if let Some(t0) = t0 {
            h.extend(cl.stab_b[self.bb[t0] as usize].iter().map(|&g| g as usize).filter(|&g| {
                (0..self.r).all(|t| (self.assigned >> t) & 1 == 0 || (cl.act_b(g, self.bb[t]) == self.bb[t] && cl.act_c(g, self.cc[t]) == self.cc[t])) }));
            if h.len() <= 1 { h.clear(); }
        } }""",
"""        if (psym && !rootsym) || gsym { if let Some(t0) = t0 {
            h.extend(cl.stab_b[self.bb[t0] as usize].iter().map(|&g| g as usize).filter(|&g| {
                (0..self.r).all(|t| (self.assigned >> t) & 1 == 0 || (cl.act_b(g, self.bb[t]) == self.bb[t] && cl.act_c(g, self.cc[t]) == self.cc[t])) }));
            if h.len() <= 1 { h.clear(); }
        } }
        if gsym && !h.is_empty() { self.head[self.grp[l]] = l as u8; self.gs_stat[0] += 1; }""")
rep("""        self.list(l, sym_now, rootsym, if inlist { &h[..] } else { &[] }, cand);
        if psym && !rootsym {""",
"""        self.list(l, sym_now, rootsym, if inlist { &h[..] } else { &[] }, cand);
        if self.head[self.grp[l]] == l as u8 { self.gs_stat[1] += cand.len() as u64; }
        if psym && !rootsym {""")
rep("self.children(l, sym_now, &mut cand);", "self.children(l, sym_now, &mut cand, true);")
rep("self.children(l, sym_now, out);", "self.children(l, sym_now, out, false);")
rep("self.children(l2, sym_now, out);", "self.children(l2, sym_now, out, false);")

# expand: undo the head after the children
rep("""        let mut cand = std::mem::take(&mut self.cands[depth]);
        self.children(l, sym_now, &mut cand, true);""",
"""        let mut cand = std::mem::take(&mut self.cands[depth]);
        let had_head = self.head[self.grp[l]];
        self.children(l, sym_now, &mut cand, true);
        let set_here = had_head == 255 && self.head[self.grp[l]] != 255;""")
rep("""        self.inc_u(l);
        self.assigned &= !(1 << l);
        self.cands[depth] = cand;""",
"""        self.inc_u(l);
        self.assigned &= !(1 << l);
        if set_here { self.head[self.grp[l]] = 255; }
        self.cands[depth] = cand;""")

# order_bad: (C)
rep("""        if self.gauge { let (zero, allowed) = self.gauge_of(l); return b & zero != 0 || (allowed >> (15 - b.leading_zeros())) & 1 == 0; }""",
"""        if self.gauge {
            let (zero, allowed) = self.gauge_of(l);
            if b & zero != 0 || (allowed >> (15 - b.leading_zeros())) & 1 == 0 { return true; }
            let g = self.grp[l]; let hd = self.head[g] as usize;
            if hd < MAXR && hd != l {
                // (C): c of the head has a 0 at the leading bit of every nonzero vector of span(c, the assigned other c)
                let ch = self.cc[hd];
                let mut oc = [0u16; MAXR]; let mut n = 0;
                for t in 0..self.r { if t != l && t != hd && self.grp[t] == g && (self.assigned >> t) & 1 == 1 { oc[n] = self.cc[t]; n += 1; } }
                for sub in 0u32..(1u32 << n) {
                    let mut x = c; for i in 0..n { if (sub >> i) & 1 == 1 { x ^= oc[i]; } }
                    if x == 0 || (ch >> (15 - x.leading_zeros())) & 1 == 1 { return true; }
                }
            }
            return false;
        }""")
# the counter of (C) drops: in expand
rep("""            if self.gsz[self.grp[l]] > 1 && self.order_bad(l, b, c) { continue; }""",
"""            if self.gsz[self.grp[l]] > 1 && self.order_bad(l, b, c) { if self.head[self.grp[l]] < 255 && self.head[self.grp[l]] != l as u8 { self.gs_stat[2] += 1; } continue; }""")
# a test mode (environment CSOLVE_GSTRESS): below the root, when no group is partly assigned, the branching term is
# the member of a group with the fewest candidates (every term is still tested for a candidate), so that the group
# rule applies far more often.  The soundness of the rules does not depend on the choice of the branching term.
rep("    pub gs_stat: [u64; 4],               // nodes where the rule applied, pairs listed there, pairs (C) dropped, -\n",
    "    pub gs_stat: [u64; 4],               // nodes where the rule applied, pairs listed there, pairs (C) dropped, -\n"
    "    gstress: bool,                       // CSOLVE_GSTRESS: the test mode of choose\n")
rep("grpsym: false, head: [255u8; MAXR], gs_stat: [0; 4] }",
    "grpsym: false, head: [255u8; MAXR], gs_stat: [0; 4], gstress: std::env::var(\"CSOLVE_GSTRESS\").is_ok() }")
rep("""        let mut best: i64 = -1; let mut bc = u64::MAX;
        for &l in &ord[..n] {
            let c = self.count(l, bc, sym_now);""",
"""        if self.gstress && !sym_now && depth > 0 && !self.mixed_group() {
            let mut gbest: i64 = -1; let mut gbc = u64::MAX;
            for &l in &ord[..n] {
                let c = self.count(l, u64::MAX, sym_now);
                if c == 0 { self.lastdead[depth].set(l as u8); self.alive_run[depth].set(0); return None; }
                if self.gsz[self.grp[l]] > 1 && (c < gbc || (c == gbc && (l as i64) < gbest)) { gbc = c; gbest = l as i64; }
            }
            if gbest >= 0 { self.alive_run[depth].set(self.alive_run[depth].get().saturating_add(1)); return Some((gbest as usize, sym_now)); }
        }
        let mut best: i64 = -1; let mut bc = u64::MAX;
        for &l in &ord[..n] {
            let c = self.count(l, bc, sym_now);""")
# the rule at the root (set_grproot): a leaf whose first factors all occur more than once has no root rule (it is for
# a term whose coset occurs once) and no pair symmetry; there H is all of GL4 (nothing is assigned), and (A) is the
# root rule's listing: b the least of its GL4-orbit (15 b), c not lowered by the stabilizer of b (cmin).
rep("    gstress: bool,                       // CSOLVE_GSTRESS: the test mode of choose\n",
    "    gstress: bool,                       // CSOLVE_GSTRESS: the test mode of choose\n"
    "    pub grproot: bool,                   // the group rule also at the root (H = GL4)\n")
rep("gstress: std::env::var(\"CSOLVE_GSTRESS\").is_ok() }", "gstress: std::env::var(\"CSOLVE_GSTRESS\").is_ok(), grproot: false }")
rep("    pub fn set_grpsym(&mut self, on: bool) { self.grpsym = on; }",
    "    pub fn set_grpsym(&mut self, on: bool) { self.grpsym = on; }\n    pub fn set_grproot(&mut self, on: bool) { self.grproot = on; }")
rep("""        let rootsym = psym && t0.is_none() && sym_now;
        let cl = self.cl;""",
"""        let rootsym = psym && t0.is_none() && sym_now;
        if allow_gs && self.grpsym && self.grproot && self.gauge && self.pairsym && self.cl.usesym && self.gsz[self.grp[l]] > 1
            && t0.is_none() && !sym_now && self.head[self.grp[l]] == 255 {
            self.head[self.grp[l]] = l as u8; self.gs_stat[0] += 1; self.gs_stat[3] += 1;
            self.list(l, true, true, &[], cand);
            self.gs_stat[1] += cand.len() as u64;
            return;
        }
        let cl = self.cl;""")
open(dst, "w").write("// ccore_sym.rs: made by patch_sym.py from ccore_orig.rs (do not edit)\n" + s)
print("ok", dst)
