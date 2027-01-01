# patch_prof.py: ccore_orig.rs (a frozen copy of matmul/r334/ccore.rs, sha256 6232ab62...) -> ccore.rs with counters.
# The tree and the node counts do not change: the counters only read the state at every internal node.
import sys
s = open('ccore_orig.rs').read()
def rep(a, b):
    global s
    assert s.count(a) == 1, ('anchor', a[:60], s.count(a))
    s = s.replace(a, b)
rep("    pub nsol: u64,\n}", "    pub nsol: u64,\n    pub prof: Option<Box<Prof>>,          // runs/hardprof: counters (None: off)\n}")
rep("allsol: None, nsol: 0 }", "allsol: None, nsol: 0, prof: None }")
rep("""    fn dfs_from(&mut self, depth: usize, changed: usize) {
        if self.aborted || self.found { return; }
        self.nodes += 1;""", """    fn dfs_from(&mut self, depth: usize, changed: usize) {
        if self.aborted || self.found { return; }
        self.nodes += 1;
        if let Some(p) = self.prof.as_mut() { p.nodes_depth[depth] += 1; }""")
rep("""    fn child(&mut self, depth: usize, l: usize, b: u16, c: u16) {
        if self.aborted || self.found { return; }
        self.nodes += 1;""", """    fn child(&mut self, depth: usize, l: usize, b: u16, c: u16) {
        if self.aborted || self.found { return; }
        self.nodes += 1;
        if let Some(p) = self.prof.as_mut() { p.nodes_depth[depth] += 1; }""")
rep("""    fn expand(&mut self, depth: usize, l: usize, sym_now: bool) {
        let mut cand = std::mem::take(&mut self.cands[depth]);
        self.children(l, sym_now, &mut cand);""", """    fn expand(&mut self, depth: usize, l: usize, sym_now: bool) {
        let n0 = self.nodes; let mut mine = 0u32;
        if self.prof.is_some() {
            let mask = { let p = self.prof.as_ref().unwrap(); let mut m = p.mask; for i in 0..NTEST { if p.active[i] { m &= !(1 << i); } } m };
            let f = if mask != 0 { self.prof_fails(mask) } else { 0 };
            let p = self.prof.as_mut().unwrap();
            p.evals += 1; p.internal_depth[depth] += 1;
            for i in 0..NTEST { if (f >> i) & 1 == 1 { p.active[i] = true; p.fails[i] += 1; p.fails_depth[i][depth] += 1; mine |= 1 << i; } }
        }
        let mut cand = std::mem::take(&mut self.cands[depth]);
        self.children(l, sym_now, &mut cand);
        if let Some(p) = self.prof.as_mut() { p.kids_depth[depth] += cand.len() as u64; }""")
rep("""        self.cands[depth] = cand;
    }""", """        self.cands[depth] = cand;
        if mine != 0 {
            let sub = self.nodes - n0; let p = self.prof.as_mut().unwrap();
            for i in 0..NTEST { if (mine >> i) & 1 == 1 { p.pruned[i] += sub; p.pruned_depth[i][depth] += sub; p.active[i] = false; } }
        }
    }""")
s += r'''
// ---- runs/hardprof (2026-12-28): conditions that every completion below a node meets and that the search does not
// test, evaluated at every internal node (a node with a branching term).  The descendants of the topmost node where
// a condition fails are what a test of it would cut.  Test 0 is the search's own condition (rank T(X) <= u_X for
// every functional): it holds at every node, so it is a control of the reading of the state.  Test 1: for every
// line {X, Y, X+Y} of functionals, dim(col M_X + col M_Y) and dim(row M_X + row M_Y) are at most the number of
// unassigned terms t with X(a_t) = 1 or Y(a_t) = 1, (u_X + u_Y + u_{X+Y}) / 2 (the flattenings of the residual on
// the line: each such term adds one b_t, one c_t).  Test 2: the same for the whole space of functionals: the span of
// all column spaces, and of all row spaces, has dimension at most the number of unassigned terms.
pub const NTEST: usize = 4;
pub struct Prof {
    pub mask: u32,
    pub nodes_depth: [u64; MAXR + 2], pub internal_depth: [u64; MAXR + 2], pub kids_depth: [u64; MAXR + 2],
    pub active: [bool; NTEST], pub pruned: [u64; NTEST], pub fails: [u64; NTEST],
    pub pruned_depth: [[u64; MAXR + 2]; NTEST], pub fails_depth: [[u64; MAXR + 2]; NTEST], pub evals: u64,
}
impl Prof {
    pub fn new(mask: u32) -> Prof {
        Prof { mask, nodes_depth: [0; MAXR + 2], internal_depth: [0; MAXR + 2], kids_depth: [0; MAXR + 2], active: [false; NTEST],
               pruned: [0; NTEST], fails: [0; NTEST], pruned_depth: [[0; MAXR + 2]; NTEST], fails_depth: [[0; MAXR + 2]; NTEST], evals: 0 }
    }
}
fn rank_v32(v: &[u32]) -> u32 { let mut bas = [0u32; 32]; let mut rk = 0; for &r in v { let mut x = r; while x != 0 { let h = 31 - x.leading_zeros() as usize; if bas[h] == 0 { bas[h] = x; rk += 1; break; } x ^= bas[h]; } } rk }
fn rank_v128(v: &[u128]) -> u32 { let mut bas = [0u128; 128]; let mut rk = 0; for &r in v { let mut x = r; while x != 0 { let h = 127 - x.leading_zeros() as usize; if bas[h] == 0 { bas[h] = x; rk += 1; break; } x ^= bas[h]; } } rk }
impl<'a> Solver<'a> {
    pub fn prof_fails(&self, mask: u32) -> u32 {
        let xl = self.xl; let mut out = 0u32;
        let nu = self.r as u32 - self.assigned.count_ones();
        let mut rk = [0u32; 512];
        for x in 1..xl { rk[x] = rank_rows(&self.res[x][..NB]); }
        if mask & 1 != 0 { for x in 1..xl { if rk[x] > self.u[x] { out |= 1; break; } } }
        if mask & 2 != 0 {
            'l: for x in 1..xl { for y in (x + 1)..xl { let z = x ^ y; if z <= y { continue; }
                let uu = (self.u[x] + self.u[y] + self.u[z]) / 2;
                let ub = (rk[x] + rk[y]).min(rk[x] + rk[z]).min(rk[y] + rk[z]).min(12);
                if ub <= uu { continue; }
                let mut m = [0u32; 12];
                for i in 0..NB { m[i] = self.res[x][i] as u32 | (self.res[y][i] as u32) << 12; }
                if rank_v32(&m) > uu { out |= 2; break 'l; }
                for i in 0..NC { m[i] = self.rest[x][i] as u32 | (self.rest[y][i] as u32) << 12; }
                if rank_v32(&m) > uu { out |= 2; break 'l; }
            } }
        }
        if mask & 4 != 0 && nu < 12 {
            let k = xl.trailing_zeros() as usize;
            let mut m = [0u128; 12];
            for i in 0..NB { let mut v = 0u128; for j in 0..k { v |= (self.res[1 << j][i] as u128) << (12 * j); } m[i] = v; }
            if rank_v128(&m) > nu { out |= 4; } else {
                for i in 0..NC { let mut v = 0u128; for j in 0..k { v |= (self.rest[1 << j][i] as u128) << (12 * j); } m[i] = v; }
                if rank_v128(&m) > nu { out |= 4; }
            }
        }
        out
    }
}
'''
open('ccore.rs', 'w').write(s)
print('patched')
