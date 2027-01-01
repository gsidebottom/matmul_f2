# patch_share.py: on top of patch_stage.py.  During the lastdead test of a child, counts the tight functionals of the
# tested term t by whether the child's pair (term l) touches them: cst[14] X(a_l) = 0 (the same as at the parent, so
# their part of the test could be made once per parent), cst[15] X(a_l) = 1 (changed by the pair).
s = open('ccore.rs').read()
def rep(a, b):
    global s
    assert s.count(a) == 1, ('anchor', a[:70], s.count(a))
    s = s.replace(a, b)
rep("pub cst: [std::cell::Cell<u64>; 16], pub pretest: std::cell::Cell<bool>,", "pub cst: [std::cell::Cell<u64>; 16], pub pretest: std::cell::Cell<bool>, pub al: std::cell::Cell<usize>,")
rep("pretest: std::cell::Cell::new(false) }", "pretest: std::cell::Cell::new(false), al: std::cell::Cell::new(0) }")
rep("""        for &x in self.xs[l].iter() { let s = self.u[x as usize] as i64 - (self.rkf[x as usize] & 255) as i64; if s == 0 { tight[nt] = x; nt += 1; } else if s == 1 { s1[ns] = x; ns += 1; } }
        let mut bs = Sys::new(NB); let mut kv = [0u16; 16];""", """        for &x in self.xs[l].iter() { let s = self.u[x as usize] as i64 - (self.rkf[x as usize] & 255) as i64; if s == 0 { tight[nt] = x; nt += 1; } else if s == 1 { s1[ns] = x; ns += 1; } }
        if self.pretest.get() { let al = self.al.get(); for &x in &tight[..nt] { let q = if (al & x as usize).count_ones() & 1 == 1 { 15 } else { 14 }; self.cst[q].set(self.cst[q].get() + 1); } }
        let mut bs = Sys::new(NB); let mut kv = [0u16; 16];""")
rep("            self.pretest.set(true); let pc = self.count(t, 0, false); self.pretest.set(false);", "            self.al.set(self.a[l]); self.pretest.set(true); let pc = self.count(t, 0, false); self.pretest.set(false);")
open('ccore.rs', 'w').write(s); print('patched')
