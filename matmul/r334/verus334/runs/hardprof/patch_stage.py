# patch_stage.py: on top of patch_prof.py, counters of how the children die (Solver::cst, read by prof.rs):
#  0 non-final children; 1 of them dead at the test of the last dead term (lastdead); 12 children that reach choose;
#  13 children that get a branching term (internal).  During the lastdead test, the exit of count: 4 the left kernels
#  of the tight functionals span every b; 5 no b after the gauge; 6 the gauge leaves no place; 7 the right kernels span
#  every c; 8 no c; 9 the bilinear equations are inconsistent; 10 the enumeration of the b finds no pair; 11 a pair.
s = open('ccore.rs').read()
def rep(a, b):
    global s
    assert s.count(a) == 1, ('anchor', a[:70], s.count(a))
    s = s.replace(a, b)
rep("    pub prof: Option<Box<Prof>>,          // runs/hardprof: counters (None: off)\n",
    "    pub prof: Option<Box<Prof>>,          // runs/hardprof: counters (None: off)\n    pub cst: [std::cell::Cell<u64>; 16], pub pretest: std::cell::Cell<bool>,\n")
rep("allsol: None, nsol: 0, prof: None }", "allsol: None, nsol: 0, prof: None, cst: std::array::from_fn(|_| std::cell::Cell::new(0)), pretest: std::cell::Cell::new(false) }")
rep("if !lk.is_empty() && bs.rank() == NB { return 0; } }", "if !lk.is_empty() && bs.rank() == NB { self.st(4); return 0; } }")
rep("        if nf == 0 { return 0; }\n        if gz && allowed == 0 { return 0; }", "        if nf == 0 { self.st(5); return 0; }\n        if gz && allowed == 0 { self.st(6); return 0; }")
rep("if !rk.is_empty() && base.rank() == NC { return 0; } }", "if !rk.is_empty() && base.rank() == NC { self.st(7); return 0; } }")
rep("        if nt > 0 && nc == 0 { return 0; }", "        if nt > 0 && nc == 0 { self.st(8); return 0; }")
rep("if h == 255 { if r == 1 { return 0; } break; }", "if h == 255 { if r == 1 { self.st(9); return 0; } break; }")
rep("""            tot += 1u64 << (nc - rank);
            if tot > cap { return tot; }
        }
        tot
    }""", """            tot += 1u64 << (nc - rank);
            if tot > cap { self.st(11); return tot; }
        }
        if tot == 0 { self.st(10); } else { self.st(11); }
        tot
    }
    #[inline] fn st(&self, k: usize) { if self.pretest.get() { self.cst[k].set(self.cst[k].get() + 1); } }""")
rep("""        let sbase = self.frame();
        let t = self.lastdead[depth].get() as usize;
        let pre = t < self.r && (self.assigned >> t) & 1 == 0;
        if pre {
            let at = self.a[t];
            self.pb = b; self.pc = c;""", """        let sbase = self.frame();
        self.cst[0].set(self.cst[0].get() + 1);
        let t = self.lastdead[depth].get() as usize;
        let pre = t < self.r && (self.assigned >> t) & 1 == 0;
        if pre {
            let at = self.a[t];
            self.pb = b; self.pc = c;""")
rep("""            if self.check { self.check_virtual(l, b, c); }
            if self.count(t, 0, false) == 0 { self.restore(sbase); return; }""", """            if self.check { self.check_virtual(l, b, c); }
            self.pretest.set(true); let pc = self.count(t, 0, false); self.pretest.set(false);
            if pc == 0 { self.cst[1].set(self.cst[1].get() + 1); self.restore(sbase); return; }""")
rep("""        if let Some((l2, sym_now)) = self.choose(depth, false) {
            self.apply_res(l, b, c);
            self.expand(depth, l2, sym_now);""", """        self.cst[12].set(self.cst[12].get() + 1);
        if let Some((l2, sym_now)) = self.choose(depth, false) {
            self.cst[13].set(self.cst[13].get() + 1);
            self.apply_res(l, b, c);
            self.expand(depth, l2, sym_now);""")
open('ccore.rs', 'w').write(s)
print('patched')
