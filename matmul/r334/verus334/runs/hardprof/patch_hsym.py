# patch_hsym.py: on top of patch_root.py.  At the root of a piece (depth 1), H = the elements of GL4 that fix the
# assigned pair.  For every child (b, c) of the root: its subtree size, and whether b is the least of its H-orbit
# (b <= b S for all S in H) and whether the pair is the least of its H-orbit (key b*4096+c).  HSTAT: 0 children,
# 1 their nodes, 2 children with b least, 3 their nodes, 4 children with the pair least, 5 their nodes, 6 sum of |H|.
s = open('ccore.rs').read()
def rep(a, b):
    global s
    assert s.count(a) == 1, ('anchor', a[:70], s.count(a))
    s = s.replace(a, b)
rep("pub static CHECK_FAILS: AtomicUsize = AtomicUsize::new(0);",
    "pub static CHECK_FAILS: AtomicUsize = AtomicUsize::new(0);\npub static HSTAT: [std::sync::atomic::AtomicU64; 8] = [const { std::sync::atomic::AtomicU64::new(0) }; 8];")
rep("""        for &(b, c) in cand.iter() {
            if self.gsz[self.grp[l]] > 1 && self.order_bad(l, b, c) { continue; }""", """        let hroot: Vec<usize> = if depth == 1 && self.prof.is_some() {
            let t0 = (0..self.r).find(|&t| (self.assigned >> t) & 1 == 1 && t != l).unwrap();
            let (b0, c0) = (self.bb[t0], self.cc[t0]);
            self.cl.stab_b[b0 as usize].iter().map(|&g| g as usize).filter(|&g| self.cl.act_c(g, c0) == c0).collect()
        } else { vec![] };
        if !hroot.is_empty() { HSTAT[6].fetch_add(hroot.len() as u64, Ordering::Relaxed); }
        for &(b, c) in cand.iter() {
            if self.gsz[self.grp[l]] > 1 && self.order_bad(l, b, c) { continue; }
            let nb0 = self.nodes;""")
rep("""            if ok { self.bb[l] = b; self.cc[l] = c; self.child(depth + 1, l, b, c); }
            if self.found || self.aborted { break; }""", """            if ok { self.bb[l] = b; self.cc[l] = c; self.child(depth + 1, l, b, c); }
            if !hroot.is_empty() {
                let sub = self.nodes - nb0; let cl = self.cl;
                let bmin = hroot.iter().all(|&g| cl.act_b(g, b) >= b);
                let key = ((b as u32) << 12) | c as u32;
                let pmin = hroot.iter().all(|&g| (((cl.act_b(g, b) as u32) << 12) | cl.act_c(g, c) as u32) >= key);
                HSTAT[0].fetch_add(1, Ordering::Relaxed); HSTAT[1].fetch_add(sub, Ordering::Relaxed);
                if bmin { HSTAT[2].fetch_add(1, Ordering::Relaxed); HSTAT[3].fetch_add(sub, Ordering::Relaxed); }
                if pmin { HSTAT[4].fetch_add(1, Ordering::Relaxed); HSTAT[5].fetch_add(sub, Ordering::Relaxed); }
            }
            if self.found || self.aborted { break; }""")
open('ccore.rs', 'w').write(s); print('patched')
