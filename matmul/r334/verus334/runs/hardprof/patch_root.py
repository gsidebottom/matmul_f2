# patch_root.py: on top of patch_group.py.  At the root of a piece (depth 1, one pair assigned) prints the assigned
# term, its group, the stabilizer of its pair in GL4, the branching term, and whether the pair symmetry applies.
s = open('ccore.rs').read()
a = "        if let Some(p) = self.prof.as_mut() { p.kids_depth[depth] += cand.len() as u64; }"
assert s.count(a) == 1
s = s.replace(a, a + """
        if depth == 1 && self.prof.is_some() {
            let t0 = (0..self.r).find(|&t| (self.assigned >> t) & 1 == 1).unwrap();
            let (b0, c0) = (self.bb[t0], self.cc[t0]);
            let hn = self.cl.stab_b[b0 as usize].iter().filter(|&&g| self.cl.act_c(g as usize, c0) == c0).count();
            let psym = self.pairsym && self.cl.usesym && self.gsz[self.grp[l]] == 1 && !self.mixed_group();
            eprintln!("ROOT assigned term {} (group size {}) b {} c {} stabilizer {} | branching term {} (group size {}) mixed {} pairsym {} | children {}",
                      t0, self.gsz[self.grp[t0]], b0, c0, hn, l, self.gsz[self.grp[l]], self.mixed_group(), psym, cand.len());
        }""")
open('ccore.rs', 'w').write(s); print('patched')
