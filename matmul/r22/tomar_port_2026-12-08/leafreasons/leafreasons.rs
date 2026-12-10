// leafreasons: why does a leaf of a coset-profile enumeration die?
//
// A leaf is a multiset of L cosets of a subspace E of the 3x3 matrices over F2 (first factors of a would-be
// decomposition of <3,3,3> mod E).  The completion search (Tomar's tsolve4, rank333-f2/cpp/tsolve) decides whether
// nonzero (b_t, c_t) exist with  sum_{t : X(a_t) = 1} b_t c_t^T = T(X)  for every functional X that vanishes on E.
// This program runs the same search (same rules, same branching, same node counts) and records what each refutation
// USED:  the terms it branched on, and the functionals X whose count u_X = #{t : X(a_t) = 1} it relied on.
//
// Claim that makes a refutation a reusable "reason" (nogood):  if a refutation of profile P used the term set M
// and the functionals in U, then every profile P' that contains M (as a multiset of cosets) and has
// u_X(P') <= u_X(P) for all X in U is refuted by the same tree.  (Every rule gets stronger when a count drops:
// rank(Res_X) <= u_X fails sooner, a tight X stays tight or fails, a slack-1 X becomes tight.)
// The claim is CHECKED here, not assumed: a covered leaf is refuted again by a search restricted to M and U.
//
// Modes:
//   leafreasons --target T.t INST.a                      instances already in quotient coordinates (tsolve4's input)
//   leafreasons --E e1,e2,.. PROFILES [--ip IPFILE]      profiles as 9-bit coset representatives; --ip gives the
//                                                        stabilizer (the IP's G block) for symmetric images of reasons
// Options: --max N (leaves), --maxnodes N, --nodes-out F (one "verdict nodes" line per leaf, to diff with tsolve4),
//          --learn (simulate learning in file order), --min (minimise reasons by restricted re-runs),
//          --replay K (re-refute every K-th covered leaf from its reason alone), --sat-check F (profiles known
//          satisfiable: none may be covered by a learned reason), --labels (profiles are label indices of the IP,
//          in the order of --order F).
use std::collections::HashSet;
use std::env;
use std::fs;
use std::io::Write;
use std::time::Instant;

#[inline]
fn hb(a: u16) -> usize {
    15 - a.leading_zeros() as usize
}
#[inline]
fn par(x: u32) -> u32 {
    x.count_ones() & 1
}
fn rank9(m: &[u16; 9]) -> i32 {
    let mut bas = [0u16; 9];
    let mut rk = 0;
    for i in 0..9 {
        let mut v = m[i];
        while v != 0 {
            let h = hb(v);
            if bas[h] == 0 {
                bas[h] = v;
                rk += 1;
                break;
            }
            v ^= bas[h];
        }
    }
    rk
}

#[derive(Clone, Copy)]
struct Info {
    rk: i32,
    u: i32,
    cb: [u16; 9],
    cc: [u16; 9],
    ncb: usize,
    rker: [u16; 9],
    nrk: usize,
    lker: [u16; 9],
    nlk: usize,
}
impl Info {
    fn zero() -> Info {
        Info { rk: 0, u: 0, cb: [0; 9], cc: [0; 9], ncb: 0, rker: [0; 9], nrk: 0, lker: [0; 9], nlk: 0 }
    }
    // b in col(Res)?  then x with Res x = b
    #[inline]
    fn in_col(&self, b: u16) -> (bool, u16) {
        let mut a = b;
        let mut x = 0u16;
        for i in 0..self.ncb {
            let h = hb(self.cb[i]);
            if (a >> h) & 1 == 1 {
                a ^= self.cb[i];
                x ^= self.cc[i];
            }
        }
        (a == 0, x)
    }
}

#[derive(Clone, Copy)]
struct Sys {
    m: [u16; 9],
    r: [u8; 9],
    bad: bool,
}
impl Sys {
    fn new() -> Sys {
        Sys { m: [0; 9], r: [0; 9], bad: false }
    }
    #[inline]
    fn add(&mut self, mut mask: u16, mut rhs: u8) {
        if self.bad {
            return;
        }
        while mask != 0 {
            let h = hb(mask);
            if self.m[h] == 0 {
                self.m[h] = mask;
                self.r[h] = rhs;
                return;
            }
            mask ^= self.m[h];
            rhs ^= self.r[h];
        }
        if rhs != 0 {
            self.bad = true;
        }
    }
    fn rank(&self) -> u32 {
        self.m.iter().filter(|&&x| x != 0).count() as u32
    }
    fn solutions(&self, out: &mut Vec<u16>) {
        out.clear();
        if self.bad {
            return;
        }
        let mut free = [0usize; 9];
        let mut nf = 0;
        for h in 0..9 {
            if self.m[h] == 0 {
                free[nf] = h;
                nf += 1;
            }
        }
        for s in 0..(1u32 << nf) {
            let mut c: u16 = 0;
            for i in 0..nf {
                if (s >> i) & 1 == 1 {
                    c |= 1 << free[i];
                }
            }
            for h in 0..9 {
                if self.m[h] != 0 {
                    let val = (self.r[h] as u32) ^ par((self.m[h] & c & ((1u16 << h) - 1)) as u32);
                    if val != 0 {
                        c |= 1 << h;
                    }
                }
            }
            out.push(c);
        }
    }
}

struct Target {
    xl: usize,
    tx: Vec<[u16; 9]>,
    txt: Vec<[u16; 9]>,
    rk: Vec<i32>,
    tt: Vec<u8>,
    orbit_min: Vec<bool>,
    sym: bool,
}

fn mul_b(b: u16, s: &[u16; 3]) -> u16 {
    let mut r = 0u16;
    for j in 0..3 {
        let row = (b >> (3 * j)) & 7;
        let mut o = 0u16;
        for k in 0..3 {
            if (row >> k) & 1 == 1 {
                o ^= s[k];
            }
        }
        r |= o << (3 * j);
    }
    r
}

impl Target {
    // tt[x][y][z] as a flat 729 vector
    fn new(tt: Vec<u8>, xl_min: usize, want_sym: bool) -> Target {
        let mut mx = 0;
        for x in 0..9 {
            for yz in 0..81 {
                if tt[x * 81 + yz] != 0 {
                    mx = mx.max(x);
                }
            }
        }
        let mut xl = 1usize << (mx + 1);
        while xl < xl_min {
            xl <<= 1;
        }
        let mut tx = vec![[0u16; 9]; 512];
        let mut txt = vec![[0u16; 9]; 512];
        let mut rk = vec![0i32; 512];
        for xx in 1..512usize {
            for y in 0..9 {
                let mut row = 0u16;
                for z in 0..9 {
                    let mut v = 0u8;
                    for x in 0..9 {
                        if (xx >> x) & 1 == 1 {
                            v ^= tt[x * 81 + y * 9 + z];
                        }
                    }
                    row |= (v as u16) << z;
                }
                tx[xx][y] = row;
            }
            for z in 0..9 {
                let mut row = 0u16;
                for y in 0..9 {
                    if (tx[xx][y] >> z) & 1 == 1 {
                        row |= 1 << y;
                    }
                }
                txt[xx][z] = row;
            }
            rk[xx] = rank9(&tx[xx]);
        }
        // GL3(F2) as row triples
        let mut gl3: Vec<[u16; 3]> = Vec::new();
        for r0 in 1..8u16 {
            for r1 in 1..8u16 {
                for r2 in 1..8u16 {
                    let m = [r0, r1, r2];
                    let mut bas = [0u16; 3];
                    let mut rkk = 0;
                    for i in 0..3 {
                        let mut v = m[i];
                        while v != 0 {
                            let h = hb(v);
                            if bas[h] == 0 {
                                bas[h] = v;
                                rkk += 1;
                                break;
                            }
                            v ^= bas[h];
                        }
                    }
                    if rkk == 3 {
                        gl3.push(m);
                    }
                }
            }
        }
        assert_eq!(gl3.len(), 168);
        let mut orbit_min = vec![true; 512];
        for b in 0..512u16 {
            for s in gl3.iter() {
                if mul_b(b, s) < b {
                    orbit_min[b as usize] = false;
                    break;
                }
            }
        }
        // invariance of the target under b -> bS, c -> S^-1 c (tsolve3's check)
        let mut inv = want_sym;
        if want_sym {
            'outer: for s in gl3.iter() {
                // inverse of S: T with S*T = I
                let mut si: Option<[u16; 3]> = None;
                for t in gl3.iter() {
                    let mut id = true;
                    for r in 0..3 {
                        let mut row = 0u16;
                        for k in 0..3 {
                            if (s[r] >> k) & 1 == 1 {
                                row ^= t[k];
                            }
                        }
                        if row != (1 << r) {
                            id = false;
                            break;
                        }
                    }
                    if id {
                        si = Some(*t);
                        break;
                    }
                }
                let si = match si {
                    Some(v) => v,
                    None => {
                        inv = false;
                        break 'outer;
                    }
                };
                let mul_c = |c: u16| -> u16 {
                    let mut r = 0u16;
                    for rr in 0..3 {
                        let mut o = 0u16;
                        for k in 0..3 {
                            if (si[rr] >> k) & 1 == 1 {
                                o ^= (c >> (3 * k)) & 7;
                            }
                        }
                        r |= o << (3 * rr);
                    }
                    r
                };
                for x in 0..9 {
                    let mut img = [[0u8; 9]; 9];
                    for y in 0..9 {
                        for z in 0..9 {
                            if tt[x * 81 + y * 9 + z] != 0 {
                                let by = mul_b(1 << y, s);
                                let cz = mul_c(1 << z);
                                for y2 in 0..9 {
                                    if (by >> y2) & 1 == 1 {
                                        for z2 in 0..9 {
                                            if (cz >> z2) & 1 == 1 {
                                                img[y2][z2] ^= 1;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for y in 0..9 {
                        for z in 0..9 {
                            if img[y][z] != tt[x * 81 + y * 9 + z] {
                                inv = false;
                                break 'outer;
                            }
                        }
                    }
                }
            }
        }
        Target { xl, tx, txt, rk, tt, orbit_min, sym: inv }
    }
}

// what a search may look at: all terms and functionals, or only those of a reason
#[derive(Clone)]
struct Restrict {
    terms: u32,        // allowed term indices
    xok: Vec<bool>,    // allowed functionals
    xoff: Vec<i8>,     // pretend u_X is larger by this much (0 or 1): tests whether a weaker premise suffices
    sym_first: bool,   // the first branching may use the GL3 reduction
}

struct Solver<'a> {
    t: &'a Target,
    r: usize,
    a: Vec<u16>,
    xs: Vec<Vec<u16>>,
    grp: Vec<usize>,
    gsz: Vec<usize>,
    res: Vec<[u16; 9]>,
    rest: Vec<[u16; 9]>,
    u: Vec<i32>,
    assigned: u32,
    bsel: [u16; 32],
    csel: [u16; 32],
    nodes: u64,
    maxnodes: u64,
    aborted: bool,
    stuck: bool,
    found: bool,
    inf: Vec<Info>,
    restrict: Option<Restrict>,
    used_terms: u32,
    used_x: Vec<bool>,
    root_zero: bool,     // the root had a term with no candidate
    root_term: usize,
    sym_used: bool,
    order_used: bool,    // an ordering constraint among equal first factors cut a candidate
}

impl<'a> Solver<'a> {
    fn new(t: &'a Target, a: &[u16], maxnodes: u64) -> Solver<'a> {
        let r = a.len();
        let xl = t.xl;
        let mut xs = Vec::with_capacity(r);
        for l in 0..r {
            let mut v = Vec::new();
            for x in 1..xl {
                if par((a[l] as u32) & (x as u32)) == 1 {
                    v.push(x as u16);
                }
            }
            xs.push(v);
        }
        let mut grp = vec![0usize; r];
        let mut gsz = vec![0usize; r];
        for l in 0..r {
            grp[l] = l;
            for l2 in 0..l {
                if a[l2] == a[l] {
                    grp[l] = grp[l2];
                    break;
                }
            }
        }
        for l in 0..r {
            gsz[grp[l]] += 1;
        }
        let mut s = Solver {
            t,
            r,
            a: a.to_vec(),
            xs,
            grp,
            gsz,
            res: vec![[0u16; 9]; xl],
            rest: vec![[0u16; 9]; xl],
            u: vec![0; xl],
            assigned: 0,
            bsel: [0; 32],
            csel: [0; 32],
            nodes: 0,
            maxnodes,
            aborted: false,
            stuck: false,
            found: false,
            inf: vec![Info::zero(); xl],
            restrict: None,
            used_terms: 0,
            used_x: vec![false; xl],
            root_zero: false,
            root_term: usize::MAX,
            sym_used: false,
            order_used: false,
        };
        for x in 1..xl {
            s.res[x] = t.tx[x];
            s.rest[x] = t.txt[x];
        }
        for l in 0..r {
            for &x in s.xs[l].iter() {
                s.u[x as usize] += 1;
            }
        }
        s
    }
    #[inline]
    fn xallowed(&self, x: usize) -> bool {
        match &self.restrict {
            None => true,
            Some(rs) => rs.xok[x],
        }
    }
    #[inline]
    fn ueff(&self, x: usize) -> i32 {
        match &self.restrict {
            None => self.u[x],
            Some(rs) => self.u[x] + rs.xoff[x] as i32,
        }
    }
    fn apply(&mut self, l: usize, b: u16, c: u16) {
        for i in 0..self.xs[l].len() {
            let x = self.xs[l][i] as usize;
            for y in 0..9 {
                if (b >> y) & 1 == 1 {
                    self.res[x][y] ^= c;
                }
            }
            for z in 0..9 {
                if (c >> z) & 1 == 1 {
                    self.rest[x][z] ^= b;
                }
            }
            self.u[x] -= 1;
        }
    }
    fn unapply(&mut self, l: usize, b: u16, c: u16) {
        for i in 0..self.xs[l].len() {
            let x = self.xs[l][i] as usize;
            for y in 0..9 {
                if (b >> y) & 1 == 1 {
                    self.res[x][y] ^= c;
                }
            }
            for z in 0..9 {
                if (c >> z) & 1 == 1 {
                    self.rest[x][z] ^= b;
                }
            }
            self.u[x] += 1;
        }
    }
    // first functional on l whose residual rank exceeds its count
    fn check_after(&self, l: usize) -> Option<usize> {
        for &x in self.xs[l].iter() {
            let x = x as usize;
            if !self.xallowed(x) {
                continue;
            }
            if rank9(&self.res[x]) > self.ueff(x) {
                return Some(x);
            }
        }
        None
    }
    fn compute_info(&mut self, x: usize) {
        let mut inf = Info::zero();
        inf.u = self.ueff(x);
        let mut bv = [0u16; 9];
        let mut bc = [0u16; 9];
        let mut rk = 0;
        for z in 0..9 {
            let mut a = self.rest[x][z];
            let mut k = 1u16 << z;
            while a != 0 {
                let h = hb(a);
                if bv[h] == 0 {
                    bv[h] = a;
                    bc[h] = k;
                    rk += 1;
                    break;
                }
                a ^= bv[h];
                k ^= bc[h];
            }
            if a == 0 {
                inf.rker[inf.nrk] = k;
                inf.nrk += 1;
            }
        }
        inf.rk = rk;
        for h in (0..9).rev() {
            if bv[h] != 0 {
                inf.cb[inf.ncb] = bv[h];
                inf.cc[inf.ncb] = bc[h];
                inf.ncb += 1;
            }
        }
        let mut lv = [0u16; 9];
        let mut lc = [0u16; 9];
        for y in 0..9 {
            let mut a = self.res[x][y];
            let mut k = 1u16 << y;
            while a != 0 {
                let h = hb(a);
                if lv[h] == 0 {
                    lv[h] = a;
                    lc[h] = k;
                    break;
                }
                a ^= lv[h];
                k ^= lc[h];
            }
            if a == 0 {
                inf.lker[inf.nlk] = k;
                inf.nlk += 1;
            }
        }
        self.inf[x] = inf;
    }
    // candidates (b, c) of term l; the count, and the list if wanted
    fn candidates(&self, l: usize, out: Option<&mut Vec<(u16, u16)>>, cap: u64, sym_first: bool) -> u64 {
        let mut tight: Vec<usize> = Vec::new();
        let mut s1: Vec<usize> = Vec::new();
        for &x in self.xs[l].iter() {
            let x = x as usize;
            if !self.xallowed(x) {
                continue;
            }
            let s = self.inf[x].u - self.inf[x].rk;
            if s == 0 {
                tight.push(x);
            } else if s == 1 {
                s1.push(x);
            }
        }
        let mut bs = Sys::new();
        for &x in tight.iter() {
            let i = &self.inf[x];
            for k in 0..i.nlk {
                bs.add(i.lker[k], 0);
            }
        }
        let mut base = Sys::new();
        for &x in tight.iter() {
            let i = &self.inf[x];
            for k in 0..i.nrk {
                base.add(i.rker[k], 0);
            }
        }
        let mut bl: Vec<u16> = Vec::new();
        bs.solutions(&mut bl);
        let mut tot: u64 = 0;
        let mut cl: Vec<u16> = Vec::new();
        let mut out = out;
        for &b in bl.iter() {
            if b == 0 {
                continue;
            }
            if sym_first && !self.t.orbit_min[b as usize] {
                continue;
            }
            let mut s = base;
            let mut ok = true;
            for &x in tight.iter() {
                let (inc, xv) = self.inf[x].in_col(b);
                if !inc {
                    ok = false;
                    break;
                }
                s.add(xv, 1);
                if s.bad {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            for &x in s1.iter() {
                let (inc, _) = self.inf[x].in_col(b);
                if !inc {
                    let i = &self.inf[x];
                    for k in 0..i.nrk {
                        s.add(i.rker[k], 0);
                    }
                    if s.bad {
                        break;
                    }
                }
            }
            if s.bad {
                continue;
            }
            let nf = 9 - s.rank();
            let cnt = 1u64 << nf;
            if let Some(o) = out.as_deref_mut() {
                s.solutions(&mut cl);
                for &c in cl.iter() {
                    if c != 0 {
                        o.push((b, c));
                    }
                }
            }
            tot += cnt;
            if tot > cap {
                return tot;
            }
        }
        tot
    }
    // his root test (rank333-f2/cpp/include/rootcut.h, termOK): does term l have a pair (b, c), both nonzero, that meets
    // the conditions of every tight and slack-1 functional through its first factor?  Call after the infos are computed.
    fn term_ok(&self, l: usize) -> bool {
        let mut tight: Vec<usize> = Vec::new();
        let mut s1: Vec<usize> = Vec::new();
        for &x in self.xs[l].iter() {
            let x = x as usize;
            let s = self.inf[x].u - self.inf[x].rk;
            if s == 0 {
                tight.push(x);
            } else if s == 1 {
                s1.push(x);
            }
        }
        if tight.is_empty() && s1.is_empty() {
            return true;
        }
        let mut bs = Sys::new();
        let mut base = Sys::new();
        for &x in tight.iter() {
            let i = &self.inf[x];
            for k in 0..i.nlk {
                bs.add(i.lker[k], 0);
            }
            for k in 0..i.nrk {
                base.add(i.rker[k], 0);
            }
        }
        let mut bl: Vec<u16> = Vec::new();
        bs.solutions(&mut bl);
        for &b in bl.iter() {
            if b == 0 {
                continue;
            }
            let mut s = base;
            let mut ok = true;
            for &x in tight.iter() {
                let (inc, xv) = self.inf[x].in_col(b);
                if !inc {
                    ok = false;
                    break;
                }
                s.add(xv, 1);
                if s.bad {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            for &x in s1.iter() {
                if s.bad {
                    break;
                }
                let (inc, _) = self.inf[x].in_col(b);
                if !inc {
                    let i = &self.inf[x];
                    for k in 0..i.nrk {
                        s.add(i.rker[k], 0);
                    }
                }
            }
            if s.bad {
                continue;
            }
            if !tight.is_empty() || s.rank() < 9 {
                return true;
            }
        }
        false
    }
    // true when his root test drops the profile: some term has no such pair
    fn root_dead(&mut self) -> bool {
        for x in 1..self.t.xl {
            if self.u[x] > 0 {
                self.compute_info(x);
            } else {
                self.inf[x].u = 0;
                self.inf[x].rk = 0;
            }
        }
        for l in 0..self.r {
            if !self.term_ok(l) {
                return true;
            }
        }
        false
    }
    fn tallowed(&self, l: usize) -> bool {
        match &self.restrict {
            None => true,
            Some(rs) => (rs.terms >> l) & 1 == 1,
        }
    }
    fn mark_term(&mut self, l: usize) {
        self.used_terms |= 1 << l;
        for i in 0..self.xs[l].len() {
            let x = self.xs[l][i] as usize;
            if !self.xallowed(x) {
                continue;
            }
            if self.inf[x].u - self.inf[x].rk <= 1 {
                self.used_x[x] = true;
            }
        }
    }
    fn dfs(&mut self, depth: usize) {
        if self.aborted || self.found {
            return;
        }
        self.nodes += 1;
        if self.nodes > self.maxnodes {
            self.aborted = true;
            return;
        }
        let full: u32 = if self.r == 32 { u32::MAX } else { (1u32 << self.r) - 1 };
        if self.assigned == full {
            for x in 1..self.t.xl {
                for y in 0..9 {
                    if self.res[x][y] != 0 {
                        self.used_x[x] = true;
                        return;
                    }
                }
            }
            self.found = true;
            return;
        }
        for x in 1..self.t.xl {
            if self.u[x] > 0 {
                self.compute_info(x);
            } else {
                self.inf[x].u = self.ueff(x);
                self.inf[x].rk = 0;
            }
        }
        let mut best: usize = usize::MAX;
        let mut bc: u64 = u64::MAX;
        let mut sym_now = false;
        let sym_ok = self.t.sym && depth == 0 && self.restrict.as_ref().map_or(true, |r| r.sym_first);
        if sym_ok {
            for l in 0..self.r {
                if self.gsz[self.grp[l]] == 1 && self.tallowed(l) {
                    let c = self.candidates(l, None, bc, true);
                    if c < bc {
                        bc = c;
                        best = l;
                        sym_now = true;
                        if c == 0 {
                            break;
                        }
                    }
                }
            }
        }
        if !sym_now {
            bc = u64::MAX;
            best = usize::MAX;
            for l in 0..self.r {
                if (self.assigned >> l) & 1 == 0 && self.tallowed(l) {
                    let c = self.candidates(l, None, bc, false);
                    if c < bc {
                        bc = c;
                        best = l;
                        if c == 0 {
                            break;
                        }
                    }
                }
            }
        }
        if best == usize::MAX {
            // a restricted search with nothing left to branch on: the reason does not refute this profile
            self.stuck = true;
            self.aborted = true;
            return;
        }
        self.mark_term(best);
        if sym_now {
            self.sym_used = true;
        }
        if depth == 0 {
            self.root_term = best;
            self.root_zero = bc == 0;
        }
        if bc == 0 {
            return;
        }
        let mut cand: Vec<(u16, u16)> = Vec::new();
        self.candidates(best, Some(&mut cand), u64::MAX, sym_now);
        let l = best;
        self.assigned |= 1 << l;
        for &(b, c) in cand.iter() {
            if self.gsz[self.grp[l]] > 1 {
                let key = 512 * (b as u32) + c as u32;
                let mut bad = false;
                for l2 in 0..self.r {
                    if l2 != l && self.grp[l2] == self.grp[l] && (self.assigned >> l2) & 1 == 1 {
                        let k2 = 512 * (self.bsel[l2] as u32) + self.csel[l2] as u32;
                        if (l2 < l && key < k2) || (l2 > l && key > k2) {
                            bad = true;
                            break;
                        }
                    }
                }
                if bad {
                    self.order_used = true;
                    continue;
                }
            }
            self.apply(l, b, c);
            match self.check_after(l) {
                Some(xf) => {
                    self.used_x[xf] = true;
                }
                None => {
                    self.bsel[l] = b;
                    self.csel[l] = c;
                    self.dfs(depth + 1);
                }
            }
            self.unapply(l, b, c);
            if self.found || self.aborted {
                break;
            }
        }
        self.assigned &= !(1 << l);
    }
    // run from the root; returns false when a hyperplane count already fails (tsolve4's "hyperplane fail")
    fn run(&mut self) -> bool {
        let mut pre = true;
        for x in 1..self.t.xl {
            if !self.xallowed(x) {
                continue;
            }
            if self.t.rk[x] > self.ueff(x) {
                pre = false;
                self.used_x[x] = true;
                break;
            }
        }
        if pre {
            self.dfs(0);
        }
        pre
    }
    fn verify(&self) -> bool {
        for x in 0..9 {
            for y in 0..9 {
                for z in 0..9 {
                    let mut s = 0u8;
                    for l in 0..self.r {
                        s ^= (((self.a[l] >> x) & 1) & ((self.bsel[l] >> y) & 1) & ((self.csel[l] >> z) & 1)) as u8;
                    }
                    if s != self.t.tt[x * 81 + y * 9 + z] {
                        return false;
                    }
                }
            }
        }
        true
    }
}

// a reason: cosets with multiplicities, and functionals with the largest count that still refutes
#[derive(Clone, PartialEq, Eq, Hash)]
struct Reason {
    m: Vec<(u16, u8)>,
    x: Vec<(u16, u8)>,
    sym_first: bool,
}

struct Prof {
    a: Vec<u16>,     // terms in file order (quotient coordinates)
    cnt: Vec<u8>,    // per coset
    u: Vec<u8>,      // per functional
}

fn make_prof(a: &[u16], xl: usize) -> Prof {
    let mut cnt = vec![0u8; xl];
    for &v in a {
        cnt[v as usize] += 1;
    }
    let mut u = vec![0u8; xl];
    for x in 1..xl {
        let mut s = 0u32;
        for v in 1..xl {
            if cnt[v] > 0 && par((v & x) as u32) == 1 {
                s += cnt[v] as u32;
            }
        }
        u[x] = s as u8;
    }
    Prof { a: a.to_vec(), cnt, u }
}

// mask form: cosets and functionals as bits (up to 256 of each)
type M4 = [u64; 2];
#[inline]
fn m4_set(m: &mut M4, i: usize) {
    m[(i >> 6) & 1] |= 1u64 << (i & 63);
}
#[inline]
fn m4_sub(a: &M4, b: &M4) -> bool {
    // a subset of b
    (a[0] & !b[0]) | (a[1] & !b[1]) == 0
}
#[derive(Clone)]
struct CReason {
    mmask: M4,
    multi: Vec<(u16, u8)>,       // cosets needed more than once
    xg: Vec<(u8, M4)>,           // (threshold v, functionals that need u_X <= v)
}
struct CProf {
    pmask: M4,
    le: Vec<M4>,                 // le[v]: functionals with u_X <= v
}
fn compile_reason(rs: &Reason) -> CReason {
    let mut mmask = [0u64; 2];
    let mut multi = Vec::new();
    for &(v, m) in rs.m.iter() {
        m4_set(&mut mmask, v as usize);
        if m > 1 {
            multi.push((v, m));
        }
    }
    let mut xg: Vec<(u8, M4)> = Vec::new();
    for &(x, v) in rs.x.iter() {
        match xg.iter_mut().find(|e| e.0 == v) {
            Some(e) => m4_set(&mut e.1, x as usize),
            None => {
                let mut m = [0u64; 2];
                m4_set(&mut m, x as usize);
                xg.push((v, m));
            }
        }
    }
    CReason { mmask, multi, xg }
}
fn compile_prof(p: &Prof) -> CProf {
    let xl = p.cnt.len();
    let mut pmask = [0u64; 2];
    for v in 1..xl {
        if p.cnt[v] > 0 {
            m4_set(&mut pmask, v);
        }
    }
    let lmax = p.a.len() + 2;
    let mut le = vec![[0u64; 2]; lmax + 1];
    for x in 1..xl {
        let u = p.u[x] as usize;
        for v in u..=lmax {
            m4_set(&mut le[v], x);
        }
    }
    CProf { pmask, le }
}
#[inline]
fn ccovers(c: &CReason, cp: &CProf, p: &Prof) -> bool {
    if !m4_sub(&c.mmask, &cp.pmask) {
        return false;
    }
    for (v, xm) in c.xg.iter() {
        let vv = (*v as usize).min(cp.le.len() - 1);
        if !m4_sub(xm, &cp.le[vv]) {
            return false;
        }
    }
    for &(v, m) in c.multi.iter() {
        if p.cnt[v as usize] < m {
            return false;
        }
    }
    true
}
// position (1-based, in file order) of the last term of p that the reason needs
fn last_pos(rs: &Reason, p: &Prof) -> usize {
    let mut last = 0usize;
    for &(v, m) in rs.m.iter() {
        let mut need = m;
        for (l, &av) in p.a.iter().enumerate() {
            if av == v {
                need -= 1;
                if need == 0 {
                    last = last.max(l + 1);
                    break;
                }
            }
        }
    }
    last
}

#[inline]
fn covers(rs: &Reason, p: &Prof) -> bool {
    for &(v, m) in rs.m.iter() {
        if p.cnt[v as usize] < m {
            return false;
        }
    }
    for &(x, v) in rs.x.iter() {
        if p.u[x as usize] > v {
            return false;
        }
    }
    true
}

// the terms of p that play the reason's cosets: for each coset the first m terms with it
fn embed(rs: &Reason, p: &Prof) -> u32 {
    let mut mask = 0u32;
    for &(v, m) in rs.m.iter() {
        let mut need = m;
        for (l, &av) in p.a.iter().enumerate() {
            if need == 0 {
                break;
            }
            if av == v {
                mask |= 1 << l;
                need -= 1;
            }
        }
        assert_eq!(need, 0);
    }
    mask
}

fn reason_of(s: &Solver, p: &Prof) -> Reason {
    let mut m: Vec<(u16, u8)> = Vec::new();
    for l in 0..s.r {
        if (s.used_terms >> l) & 1 == 1 {
            let v = s.a[l];
            match m.iter_mut().find(|e| e.0 == v) {
                Some(e) => e.1 += 1,
                None => m.push((v, 1)),
            }
        }
    }
    m.sort();
    let mut x: Vec<(u16, u8)> = Vec::new();
    for xx in 1..s.t.xl {
        if s.used_x[xx] {
            x.push((xx as u16, p.u[xx]));
        }
    }
    Reason { m, x, sym_first: s.sym_used }
}

// refute p from a reason alone; Some(nodes) if the restricted search refutes it
fn replay(t: &Target, rs: &Reason, p: &Prof, maxnodes: u64) -> Option<u64> {
    let mut s = Solver::new(t, &p.a, maxnodes);
    let mut xok = vec![false; t.xl];
    let mut xoff = vec![0i8; t.xl];
    for &(x, v) in rs.x.iter() {
        xok[x as usize] = true;
        // the premise allows a count up to v: search as if the count were v
        let d = v as i32 - p.u[x as usize] as i32;
        assert!(d >= 0);
        xoff[x as usize] = d as i8;
    }
    s.restrict = Some(Restrict { terms: embed(rs, p), xok, xoff, sym_first: rs.sym_first });
    s.run();
    if s.found || s.aborted {
        None
    } else {
        Some(s.nodes)
    }
}

// greedy minimisation of a reason on its own profile: drop a functional, or allow one more on its count,
// then drop terms; every step is kept only if the restricted search still refutes within the budget
fn minimise(t: &Target, rs: &Reason, p: &Prof, budget: u64) -> Reason {
    let mut cur = rs.clone();
    let mut i = 0;
    while i < cur.x.len() {
        let mut trial = cur.clone();
        trial.x.remove(i);
        if replay(t, &trial, p, budget).is_some() {
            cur = trial;
            continue;
        }
        let mut trial = cur.clone();
        trial.x[i].1 += 1;
        if replay(t, &trial, p, budget).is_some() {
            cur = trial;
        }
        i += 1;
    }
    let mut i = 0;
    while i < cur.m.len() {
        let mut trial = cur.clone();
        if trial.m[i].1 > 1 {
            trial.m[i].1 -= 1;
        } else {
            trial.m.remove(i);
        }
        if !trial.m.is_empty() && replay(t, &trial, p, budget).is_some() {
            cur = trial;
            continue;
        }
        i += 1;
    }
    cur
}

struct Group {
    vperm: Vec<Vec<u16>>, // per element: coset -> coset
    xperm: Vec<Vec<u16>>, // per element: functional X -> X' with u_X'(gP) = u_X(P)
}

fn image(rs: &Reason, g: usize, grp: &Group) -> Reason {
    let mut m: Vec<(u16, u8)> = rs.m.iter().map(|&(v, k)| (grp.vperm[g][v as usize], k)).collect();
    m.sort();
    let mut x: Vec<(u16, u8)> = rs.x.iter().map(|&(xx, v)| (grp.xperm[g][xx as usize], v)).collect();
    x.sort();
    Reason { m, x, sym_first: rs.sym_first }
}

fn parse_ints(line: &str) -> Vec<i64> {
    let mut out = Vec::new();
    let body = match line.find(':') {
        Some(p) => &line[p + 1..],
        None => line,
    };
    for tok in body.split(|c: char| !(c.is_ascii_digit() || c == '-')) {
        if tok.is_empty() || tok == "-" {
            continue;
        }
        if let Ok(v) = tok.parse::<i64>() {
            out.push(v);
        }
    }
    out
}

// f(i) for i in 0..n on several threads, results in order; work is handed out in small blocks
fn par_map<T: Send, F: Fn(usize) -> T + Sync>(n: usize, nthreads: usize, f: F) -> Vec<T> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<Vec<(usize, T)>> = Vec::new();
    std::thread::scope(|sc| {
        let mut hs = Vec::new();
        for _ in 0..nthreads.max(1) {
            let (nref, fref) = (&next, &f);
            hs.push(sc.spawn(move || {
                let mut out: Vec<(usize, T)> = Vec::new();
                loop {
                    let i0 = nref.fetch_add(16, std::sync::atomic::Ordering::Relaxed);
                    if i0 >= n {
                        break;
                    }
                    for i in i0..(i0 + 16).min(n) {
                        out.push((i, fref(i)));
                    }
                }
                out
            }));
        }
        for h in hs {
            parts.push(h.join().unwrap());
        }
    });
    let mut slots: Vec<Option<T>> = (0..n).map(|_| None).collect();
    for part in parts {
        for (i, v) in part {
            slots[i] = Some(v);
        }
    }
    slots.into_iter().map(|v| v.unwrap()).collect()
}

struct LeafRes {
    verdict: u8, // 0 UNSAT, 1 SAT, 2 over the limit
    nodes: u64,
    pre: bool,
    root_zero: bool,
    order_used: bool,
    reason: Option<Reason>, // as found, not minimised
}

struct Learned {
    db: Vec<Reason>,
    cdb: Vec<CReason>,
    hits: Vec<u64>,
    killed: Vec<bool>,
    nkilled: u64,
    spent: u64,
    saved: u64,
    nbase: usize,
    replays: u64,
    replay_fail: u64,
    replay_nodes: u64,
    min_n: u64,
    min_x: (u64, u64),
    min_m: (u64, u64),
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut target_file: Option<String> = None;
    let mut e_list: Option<Vec<u16>> = None;
    let mut inst: Option<String> = None;
    let mut ip_file: Option<String> = None;
    let mut order_file: Option<String> = None;
    let mut sat_file: Option<String> = None;
    let mut nodes_out: Option<String> = None;
    let mut max_leaves = usize::MAX;
    let mut maxnodes: u64 = 300_000;
    let mut learn = false;
    let mut do_min = false;
    let mut replay_every: usize = 0;
    let mut labels = false;
    let mut nosym = false;
    let mut use_group = true;
    let mut skip_field = 0usize;
    let mut train_file: Option<String> = None;
    let mut max_train = usize::MAX;
    let mut min_cap: u64 = u64::MAX; // minimise only the reasons of searches with at most this many nodes
    let mut root_only = false;       // only his root test: flag "rz" in --nodes-out when it drops the profile
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--target" => { i += 1; target_file = Some(args[i].clone()); }
            "--E" => { i += 1; e_list = Some(args[i].split(',').map(|s| s.parse::<u16>().unwrap()).collect()); }
            "--ip" => { i += 1; ip_file = Some(args[i].clone()); }
            "--order" => { i += 1; order_file = Some(args[i].clone()); }
            "--sat-check" => { i += 1; sat_file = Some(args[i].clone()); }
            "--nodes-out" => { i += 1; nodes_out = Some(args[i].clone()); }
            "--max" => { i += 1; max_leaves = args[i].parse().unwrap(); }
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            "--replay" => { i += 1; replay_every = args[i].parse().unwrap(); }
            "--skip-field" => { i += 1; skip_field = args[i].parse().unwrap(); }
            "--train" => { i += 1; train_file = Some(args[i].clone()); }
            "--max-train" => { i += 1; max_train = args[i].parse().unwrap(); }
            "--min-cap" => { i += 1; min_cap = args[i].parse().unwrap(); }
            "--root-only" => root_only = true,
            "--learn" => learn = true,
            "--min" => do_min = true,
            "--labels" => labels = true,
            "--nosym" => nosym = true,
            "--nogroup" => use_group = false,
            s => inst = Some(s.to_string()),
        }
        i += 1;
    }
    let inst = inst.expect("no instance file");
    // quotient map, target tensor
    let mut lt = vec![0u16; 512];
    let mut tt = vec![0u8; 729];
    let mut dq = 9usize;
    if let Some(tf) = &target_file {
        for line in fs::read_to_string(tf).unwrap().lines() {
            let v = parse_ints(line);
            if v.len() == 3 {
                tt[(v[0] as usize) * 81 + (v[1] as usize) * 9 + v[2] as usize] ^= 1;
            }
        }
        for a in 0..512 {
            lt[a] = a as u16;
        }
    } else {
        let e = e_list.clone().expect("--E or --target");
        let mut basis: Vec<(usize, u16)> = Vec::new();
        for &v0 in e.iter() {
            let mut v = v0;
            for pb in basis.iter() {
                if (v >> pb.0) & 1 == 1 {
                    v ^= pb.1;
                }
            }
            if v != 0 {
                let p = hb(v);
                for pb in basis.iter_mut() {
                    if (pb.1 >> p) & 1 == 1 {
                        pb.1 ^= v;
                    }
                }
                basis.push((p, v));
            }
        }
        let piv: Vec<usize> = basis.iter().map(|pb| pb.0).collect();
        let comp: Vec<usize> = (0..9).filter(|x| !piv.contains(x)).collect();
        dq = comp.len();
        for a in 0..512u16 {
            let mut r = a;
            for pb in basis.iter() {
                if (r >> pb.0) & 1 == 1 {
                    r ^= pb.1;
                }
            }
            let mut o = 0u16;
            for (i2, &c) in comp.iter().enumerate() {
                if (r >> c) & 1 == 1 {
                    o |= 1 << i2;
                }
            }
            lt[a as usize] = o;
        }
        for i3 in 0..3 {
            for j in 0..3 {
                for k in 0..3 {
                    let x = 3 * i3 + j;
                    let y = 3 * j + k;
                    let z = 3 * k + i3;
                    let lx = lt[1 << x];
                    for xp in 0..9 {
                        if (lx >> xp) & 1 == 1 {
                            tt[xp * 81 + y * 9 + z] ^= 1;
                        }
                    }
                }
            }
        }
    }
    // label -> coset representative, when profiles are label indices
    let mut label_vec: Vec<u16> = Vec::new();
    let mut grp = Group { vperm: Vec::new(), xperm: Vec::new() };
    let mut ip_vecs: Vec<u16> = Vec::new();
    let mut ip_perms: Vec<Vec<usize>> = Vec::new();
    if let Some(ipf) = &ip_file {
        let txt = fs::read_to_string(ipf).unwrap();
        let mut lines = txt.lines();
        let _hdr = lines.next().unwrap();
        ip_vecs = parse_ints(lines.next().unwrap()).iter().map(|&v| v as u16).collect();
        let mut ng = 0usize;
        for line in lines.by_ref() {
            if line.starts_with("G ") {
                ng = parse_ints(line)[0] as usize;
                break;
            }
        }
        for _ in 0..ng {
            let p: Vec<usize> = parse_ints(lines.next().unwrap()).iter().map(|&v| v as usize).collect();
            assert_eq!(p.len(), ip_vecs.len());
            ip_perms.push(p);
        }
        if let Some(of) = &order_file {
            let ord: Vec<usize> = parse_ints(&fs::read_to_string(of).unwrap().replace('\n', " ")).iter().map(|&v| v as usize).collect();
            assert_eq!(ord.len(), ip_vecs.len());
            label_vec = ord.iter().map(|&o| ip_vecs[o]).collect();
        } else {
            label_vec = ip_vecs.clone();
        }
    }
    // instances
    let text = fs::read_to_string(&inst).unwrap();
    let mut profs_raw: Vec<Vec<u16>> = Vec::new();
    for line in text.lines() {
        let mut v = parse_ints(line);
        if v.is_empty() {
            continue;
        }
        if skip_field > 0 {
            v.drain(0..skip_field.min(v.len()));
        }
        let a: Vec<u16> = v
            .iter()
            .map(|&x| {
                let rep = if labels { label_vec[x as usize] } else { x as u16 };
                lt[(rep & 511) as usize]
            })
            .collect();
        assert!(a.iter().all(|&x| x != 0), "a coset inside E");
        profs_raw.push(a);
        if profs_raw.len() >= max_leaves {
            break;
        }
    }
    let mut or_a = 0u16;
    for p in profs_raw.iter() {
        for &v in p {
            or_a |= v;
        }
    }
    let mut xl_min = 1usize << dq.min(9);
    if target_file.is_some() {
        xl_min = 2;
        while xl_min < 512 && (or_a as usize) >= xl_min {
            xl_min <<= 1;
        }
    }
    let t = Target::new(tt, xl_min, !nosym);
    let xl = t.xl;
    eprintln!("target: {} functionals, symmetry {}; {} instances of {} terms", xl - 1, if t.sym { "on" } else { "off" }, profs_raw.len(), profs_raw.first().map_or(0, |p| p.len()));
    // the stabilizer as maps on cosets and on functionals
    if !ip_perms.is_empty() && use_group {
        let n = ip_vecs.len();
        let qv: Vec<u16> = ip_vecs.iter().map(|&v| lt[(v & 511) as usize]).collect();
        let mut lab_of = vec![usize::MAX; xl];
        for l in 0..n {
            assert!(lab_of[qv[l] as usize] == usize::MAX, "two labels in one coset");
            lab_of[qv[l] as usize] = l;
        }
        for p in ip_perms.iter() {
            let mut vp = vec![0u16; xl];
            for l in 0..n {
                vp[qv[l] as usize] = qv[p[l]];
            }
            // linear?  then the map on functionals: X' with X'(g v) = X(v) for all v
            let mut lin = true;
            for v in 1..xl {
                if lab_of[v] == usize::MAX {
                    lin = false;
                    break;
                }
            }
            if lin {
                for v in 1..xl {
                    let low = v & (v - 1);
                    if low != 0 {
                        let b = v ^ low;
                        if vp[v] != vp[low] ^ vp[b] {
                            lin = false;
                            break;
                        }
                    }
                }
            }
            assert!(lin, "a group element is not linear on the quotient");
            let mut xp = vec![0u16; xl];
            for x in 1..xl {
                let mut found = 0u16;
                for x2 in 1..xl {
                    let mut ok = true;
                    let mut bit = 1usize;
                    while bit < xl {
                        if par((x2 as u32) & (vp[bit] as u32)) != par((x & bit) as u32) {
                            ok = false;
                            break;
                        }
                        bit <<= 1;
                    }
                    if ok {
                        found = x2 as u16;
                        break;
                    }
                }
                assert!(found != 0);
                xp[x] = found;
            }
            grp.vperm.push(vp);
            grp.xperm.push(xp);
        }
        eprintln!("stabilizer: {} elements, linear on the quotient", grp.vperm.len());
    }

    assert!(xl <= 128 || !(learn || train_file.is_some()), "the mask form of reasons covers plane and line quotients only");
    let t0 = Instant::now();
    let nthreads: usize = env::var("LR_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(10);
    let read_profiles = |path: &str, maxn: usize| -> Vec<Vec<u16>> {
        let mut out: Vec<Vec<u16>> = Vec::new();
        for line in fs::read_to_string(path).unwrap().lines() {
            let mut v = parse_ints(line);
            if v.is_empty() {
                continue;
            }
            if skip_field > 0 {
                v.drain(0..skip_field.min(v.len()));
            }
            let a: Vec<u16> = v.iter().map(|&x| { let rep = if labels { label_vec[x as usize] } else { x as u16 }; lt[(rep & 511) as usize] }).collect();
            out.push(a);
            if out.len() >= maxn {
                break;
            }
        }
        out
    };
    // the full search on every profile, with the reason as found
    let solve_all = |profs: &Vec<Vec<u16>>| -> Vec<LeafRes> {
        par_map(profs.len(), nthreads, |li| {
            let a = &profs[li];
            let p = make_prof(a, xl);
            let mut s = Solver::new(&t, a, maxnodes);
            let rd = root_only && s.root_dead();
            if root_only {
                return LeafRes { verdict: 2, nodes: 0, pre: true, root_zero: rd, order_used: false, reason: None };
            }
            let pre = s.run();
            if s.found {
                assert!(s.verify(), "a found solution does not verify");
                return LeafRes { verdict: 1, nodes: s.nodes, pre, root_zero: false, order_used: false, reason: None };
            }
            if s.aborted {
                return LeafRes { verdict: 2, nodes: s.nodes, pre, root_zero: false, order_used: false, reason: None };
            }
            let rs = reason_of(&s, &p);
            // the reason must refute its own profile from its premise alone
            let ok = replay(&t, &rs, &p, 4 * maxnodes).is_some();
            LeafRes { verdict: 0, nodes: s.nodes, pre, root_zero: s.root_zero, order_used: s.order_used, reason: if ok { Some(rs) } else { None } }
        })
    };
    let add_images = |rs: &Reason, set: &mut HashSet<Reason>, out: &mut Vec<Reason>| {
        if grp.vperm.is_empty() {
            if set.insert(rs.clone()) {
                out.push(rs.clone());
            }
        } else {
            for g in 0..grp.vperm.len() {
                let im = image(rs, g, &grp);
                if set.insert(im.clone()) {
                    out.push(im);
                }
            }
        }
    };
    let describe = |rs: &Reason| -> String {
        let mut sdesc = String::from("cosets");
        for &(v, m) in rs.m.iter() {
            sdesc.push_str(&format!(" {:0w$b}{}", v, if m > 1 { format!("x{}", m) } else { String::new() }, w = dq));
        }
        sdesc.push_str(" | functionals (rank of X: slack allowed)");
        for &(x, v) in rs.x.iter() {
            sdesc.push_str(&format!(" {:0w$b}(r{}:+{})", x, t.rk[x as usize] / 3, v as i32 - t.rk[x as usize], w = dq));
        }
        sdesc
    };
    // learning in file order, in windows: coverage by the reasons of earlier windows and the minimisation of the
    // uncovered leaves run in parallel; inside a window the leaves are then taken in order, so a leaf that a reason
    // of the same window covers is still counted as killed
    let learn_windowed = |profs: &Vec<Vec<u16>>, res: &Vec<LeafRes>, verbose: bool| -> Learned {
        let n = profs.len();
        let window = 4000usize;
        let mut l = Learned { db: Vec::new(), cdb: Vec::new(), hits: Vec::new(), killed: vec![false; n], nkilled: 0, spent: 0, saved: 0, nbase: 0, replays: 0, replay_fail: 0, replay_nodes: 0, min_n: 0, min_x: (0, 0), min_m: (0, 0) };
        let mut db_set: HashSet<Reason> = HashSet::new();
        let (mut wk, mut wn, mut ws, mut wu) = (0u64, 0u64, 0u64, 0u64);
        let mut w0 = 0usize;
        while w0 < n {
            let w1 = (w0 + window).min(n);
            let cover: Vec<Option<usize>> = {
                let cdbr = &l.cdb;
                par_map(w1 - w0, nthreads, |j| {
                    let li = w0 + j;
                    if res[li].verdict != 0 {
                        return None;
                    }
                    let p = make_prof(&profs[li], xl);
                    let cp = compile_prof(&p);
                    cdbr.iter().position(|c| ccovers(c, &cp, &p))
                })
            };
            let mins: Vec<Option<Reason>> = par_map(w1 - w0, nthreads, |j| {
                let li = w0 + j;
                if res[li].verdict != 0 || cover[j].is_some() {
                    return None;
                }
                match &res[li].reason {
                    None => None,
                    Some(rs) => {
                        if do_min && res[li].nodes <= min_cap {
                            let p = make_prof(&profs[li], xl);
                            Some(minimise(&t, rs, &p, (4 * res[li].nodes).max(64)))
                        } else {
                            Some(rs.clone())
                        }
                    }
                }
            });
            let base = l.db.len();
            for j in 0..(w1 - w0) {
                let li = w0 + j;
                let r = &res[li];
                if r.verdict != 0 {
                    continue;
                }
                wu += 1;
                wn += r.nodes;
                let p = make_prof(&profs[li], xl);
                let cp = compile_prof(&p);
                let mut hit = cover[j];
                if hit.is_none() {
                    hit = (base..l.db.len()).find(|&k| ccovers(&l.cdb[k], &cp, &p));
                }
                if let Some(k) = hit {
                    l.killed[li] = true;
                    l.nkilled += 1;
                    wk += 1;
                    l.saved += r.nodes;
                    ws += r.nodes;
                    l.hits[k] += 1;
                    if replay_every > 0 && (l.nkilled as usize) % replay_every == 0 {
                        l.replays += 1;
                        match replay(&t, &l.db[k], &p, 4 * maxnodes) {
                            Some(nn) => l.replay_nodes += nn,
                            None => {
                                l.replay_fail += 1;
                                if l.replay_fail <= 5 {
                                    eprintln!("REPLAY FAILED: profile {} is covered by a reason but the restricted search does not refute it: {}", li, describe(&l.db[k]));
                                }
                            }
                        }
                    }
                } else {
                    l.spent += r.nodes;
                    if let (Some(raw), Some(rs)) = (&r.reason, &mins[j]) {
                        l.nbase += 1;
                        l.min_n += 1;
                        l.min_x.0 += raw.x.len() as u64;
                        l.min_x.1 += rs.x.len() as u64;
                        l.min_m.0 += raw.m.iter().map(|e| e.1 as u64).sum::<u64>();
                        l.min_m.1 += rs.m.iter().map(|e| e.1 as u64).sum::<u64>();
                        let mut newr: Vec<Reason> = Vec::new();
                        add_images(rs, &mut db_set, &mut newr);
                        for nr in newr {
                            l.cdb.push(compile_reason(&nr));
                            l.db.push(nr);
                            l.hits.push(0);
                        }
                    }
                }
            }
            // often-used reasons first: later cover checks stop sooner
            {
                let mut order: Vec<usize> = (0..l.db.len()).collect();
                order.sort_by(|&a, &b| l.hits[b].cmp(&l.hits[a]));
                l.db = order.iter().map(|&k| l.db[k].clone()).collect();
                l.cdb = order.iter().map(|&k| l.cdb[k].clone()).collect();
                l.hits = order.iter().map(|&k| l.hits[k]).collect();
            }
            if verbose && (w1 % 20000 == 0 || w1 == n) {
                println!("  profiles {:>7}: since the last line killed {:.1}% of leaves, saved {:.1}% of nodes | so far killed {:.1}%, saved {:.1}%, reasons {} from {} profiles ({:.0} s)", w1, 100.0 * wk as f64 / wu.max(1) as f64, 100.0 * ws as f64 / wn.max(1) as f64, 100.0 * l.nkilled as f64 / w1 as f64, 100.0 * l.saved as f64 / (l.saved + l.spent).max(1) as f64, l.db.len(), l.nbase, t0.elapsed().as_secs_f64());
                wk = 0;
                wn = 0;
                ws = 0;
                wu = 0;
            }
            w0 = w1;
        }
        l
    };
    let report_learned = |l: &Learned, n_unsat: u64, tot_nodes: u64| {
        println!("  total: {} leaves killed by a stored reason ({:.1}% of UNSAT), {} refuted by search", l.nkilled, 100.0 * l.nkilled as f64 / n_unsat.max(1) as f64, n_unsat - l.nkilled);
        println!("  search nodes spent {} of {} ({:.1}%), saved {:.1}%; reasons {} from {} profiles", l.spent, tot_nodes, 100.0 * l.spent as f64 / tot_nodes.max(1) as f64, 100.0 * l.saved as f64 / tot_nodes.max(1) as f64, l.db.len(), l.nbase);
        if do_min {
            let k = l.min_n.max(1) as f64;
            println!("  minimisation: functionals {:.1} -> {:.1} a reason, terms {:.2} -> {:.2}", l.min_x.0 as f64 / k, l.min_x.1 as f64 / k, l.min_m.0 as f64 / k, l.min_m.1 as f64 / k);
        }
        println!("  replays of covered profiles from the reason alone: {} run, {} failed, {} nodes", l.replays, l.replay_fail, l.replay_nodes);
        let mut order: Vec<usize> = (0..l.db.len()).collect();
        order.sort_by(|&a, &b| l.hits[b].cmp(&l.hits[a]));
        let tot: u64 = l.hits.iter().sum();
        let mut acc = 0u64;
        print!("  kills by the most used reasons:");
        for (k, &ix) in order.iter().enumerate() {
            acc += l.hits[ix];
            if [0usize, 9, 99, 999, 9999].contains(&k) {
                print!(" top {}: {:.1}%", k + 1, 100.0 * acc as f64 / tot.max(1) as f64);
            }
        }
        println!(" (of {} kills); reasons never used: {}", tot, l.hits.iter().filter(|&&h| h == 0).count());
        let mut mh = [0u64; 33];
        let mut xh = [0u64; 64];
        for rs in l.db.iter() {
            mh[rs.m.iter().map(|e| e.1 as usize).sum::<usize>().min(32)] += 1;
            xh[rs.x.len().min(63)] += 1;
        }
        print!("  terms in a stored reason (count: reasons):");
        for k in 0..33 {
            if mh[k] > 0 {
                print!(" {}:{}", k, mh[k]);
            }
        }
        println!();
        print!("  functionals in a stored reason (count: reasons):");
        for k in 0..64 {
            if xh[k] > 0 {
                print!(" {}:{}", k, xh[k]);
            }
        }
        println!();
        for &ix in order.iter().take(6) {
            println!("    {:>7} kills: {}", l.hits[ix], describe(&l.db[ix]));
        }
    };

    let lres = solve_all(&profs_raw);
    let nleaf = profs_raw.len();
    if let Some(f) = nodes_out.as_ref() {
        let mut fo = fs::File::create(f).unwrap();
        for r in lres.iter() {
            writeln!(fo, "{} {}{}{}", ["UNSAT", "SAT", "ABORT"][r.verdict as usize], r.nodes, if r.pre { "" } else { " hp" }, if r.root_zero { " rz" } else { "" }).unwrap();
        }
    }
    let n_unsat = lres.iter().filter(|r| r.verdict == 0).count() as u64;
    let n_sat = lres.iter().filter(|r| r.verdict == 1).count() as u64;
    let n_abort = lres.iter().filter(|r| r.verdict == 2).count() as u64;
    let n_pre = lres.iter().filter(|r| r.verdict == 0 && !r.pre).count() as u64;
    let tot_nodes: u64 = lres.iter().filter(|r| r.verdict == 0).map(|r| r.nodes).sum();
    let root_zero = lres.iter().filter(|r| r.verdict == 0 && r.root_zero).count() as u64;
    let nodes_root_zero: u64 = lres.iter().filter(|r| r.verdict == 0 && r.root_zero).map(|r| r.nodes).sum();
    let self_fail = lres.iter().filter(|r| r.verdict == 0 && r.reason.is_none()).count();
    let mut hist = [0u64; 16];
    let mut hist_nodes = [0u64; 16];
    for r in lres.iter().filter(|r| r.verdict == 0) {
        let b = (64 - (r.nodes + 1).leading_zeros() as usize).min(15);
        hist[b] += 1;
        hist_nodes[b] += r.nodes;
    }
    println!("leaves {}: UNSAT {} (hyperplane count {}), SAT {}, over the node limit {}; {:.1} s on {} threads", nleaf, n_unsat, n_pre, n_sat, n_abort, t0.elapsed().as_secs_f64(), nthreads);
    println!("nodes of the UNSAT leaves: {} in all, {:.2} a leaf", tot_nodes, tot_nodes as f64 / n_unsat.max(1) as f64);
    println!("refuted at the root because a term has no candidate: {} leaves ({:.1}%), {:.1}% of the nodes", root_zero, 100.0 * root_zero as f64 / n_unsat.max(1) as f64, 100.0 * nodes_root_zero as f64 / tot_nodes.max(1) as f64);
    print!("by search size (nodes+1 in [2^(k-1), 2^k)): leaves / share of all nodes:");
    for k in 0..16 {
        if hist[k] > 0 {
            print!(" k={}: {} / {:.1}%", k, hist[k], 100.0 * hist_nodes[k] as f64 / tot_nodes.max(1) as f64);
        }
    }
    println!();
    println!("leaves whose search used an ordering cut among equal first factors: {}; reasons that failed to refute their own profile: {}", lres.iter().filter(|r| r.order_used).count(), self_fail);
    if learn {
        println!("LEARNING in file order{}{}:", if grp.vperm.is_empty() { "" } else { ", with the stabilizer images of every reason" }, if do_min { ", minimised reasons" } else { "" });
        let l = learn_windowed(&profs_raw, &lres, true);
        report_learned(&l, n_unsat, tot_nodes);
        if let Some(sf) = &sat_file {
            let sat_profs = read_profiles(sf, usize::MAX);
            let flags: Vec<(bool, bool)> = par_map(sat_profs.len(), nthreads, |i| {
                let a = &sat_profs[i];
                let p = make_prof(a, xl);
                let cp = compile_prof(&p);
                let mut s = Solver::new(&t, a, 50 * maxnodes);
                s.run();
                (s.found, l.cdb.iter().any(|c| ccovers(c, &cp, &p)))
            });
            let nsat = flags.iter().filter(|f| f.0).count();
            let bad = flags.iter().filter(|f| f.0 && f.1).count();
            println!("  satisfiable profiles checked against the {} reasons: {} profiles satisfiable of {} given, {} covered (must be 0)", l.db.len(), nsat, sat_profs.len(), bad);
        }
    }
    // reasons from a training file, applied to these leaves: who is covered, and how high in the tree
    if let Some(tf) = &train_file {
        let t1 = Instant::now();
        let train = read_profiles(tf, max_train);
        let tres = solve_all(&train);
        let train_unsat = tres.iter().filter(|r| r.verdict == 0).count() as u64;
        let train_nodes: u64 = tres.iter().filter(|r| r.verdict == 0).map(|r| r.nodes).sum();
        println!("TRAINING on {} profiles of {} ({} search nodes):", train.len(), tf, train_nodes);
        let l = learn_windowed(&train, &tres, true);
        report_learned(&l, train_unsat, train_nodes);
        println!("  training took {:.0} s", t1.elapsed().as_secs_f64());
        let (db, cdb) = (&l.db, &l.cdb);
        let l_terms = profs_raw.first().map_or(0, |p| p.len());
        let n = profs_raw.len();
        // for every test leaf: the smallest prefix that already holds the cosets of a covering reason (255: not covered)
        let dstar: Vec<u8> = par_map(n, nthreads, |li| {
            let a = &profs_raw[li];
            let p = make_prof(a, xl);
            let cp = compile_prof(&p);
            let mut best = 255u8;
            for (k, cr) in cdb.iter().enumerate() {
                if ccovers(cr, &cp, &p) {
                    let lp = last_pos(&db[k], &p) as u8;
                    if lp < best {
                        best = lp;
                    }
                }
            }
            best
        });
        let mut cov = 0u64;
        let mut cov_nodes = 0u64;
        let mut unsat = 0u64;
        let mut bad_cover = 0u64;
        let mut dhist = vec![0u64; l_terms + 2];
        for (li, r) in lres.iter().enumerate() {
            if r.verdict != 0 {
                if dstar[li] != 255 {
                    bad_cover += 1;
                }
                continue;
            }
            unsat += 1;
            if dstar[li] != 255 {
                cov += 1;
                cov_nodes += r.nodes;
                dhist[(dstar[li] as usize).min(l_terms + 1)] += 1;
            }
        }
        println!("APPLIED to the {} UNSAT leaves of {}: {} covered ({:.1}%), holding {:.1}% of the search nodes; {:.0} s; covered profiles that are NOT unsat: {} (must be 0)", unsat, inst, cov, 100.0 * cov as f64 / unsat.max(1) as f64, 100.0 * cov_nodes as f64 / tot_nodes.max(1) as f64, t1.elapsed().as_secs_f64(), bad_cover);
        print!("  covered leaves by the prefix length that already holds a covering reason's cosets:");
        for d in 0..dhist.len() {
            if dhist[d] > 0 {
                print!(" {}:{}", d, dhist[d]);
            }
        }
        println!();
        // the tree of prefixes of these leaves (file order = search order): a node is dead when every leaf below it
        // is covered by a reason whose cosets lie in the node's prefix
        let mut nodes_d = vec![0u64; l_terms + 1];
        let mut node_id = vec![0usize; l_terms + 1];
        let mut node_max: Vec<Vec<u8>> = vec![Vec::new(); l_terms + 1];
        let mut leaf_node: Vec<Vec<u32>> = vec![Vec::with_capacity(n); l_terms + 1];
        let mut prev: Option<&Vec<u16>> = None;
        for (li, a) in profs_raw.iter().enumerate() {
            let mut lcp = 0usize;
            if let Some(pv) = prev {
                while lcp < l_terms && pv[lcp] == a[lcp] {
                    lcp += 1;
                }
            }
            for d in lcp + 1..=l_terms {
                nodes_d[d] += 1;
                node_max[d].push(0);
                node_id[d] = node_max[d].len() - 1;
            }
            let ds = if lres[li].verdict == 0 { dstar[li] } else { 255 };
            for d in 1..=l_terms {
                let id = node_id[d];
                if ds > node_max[d][id] {
                    node_max[d][id] = ds;
                }
                leaf_node[d].push(id as u32);
            }
            prev = Some(a);
        }
        let mut cut_hist = vec![0u64; l_terms + 2];
        let mut alive_d = vec![0u64; l_terms + 1];
        let mut alive_seen: Vec<Vec<bool>> = (0..=l_terms).map(|d| vec![false; node_max[d].len()]).collect();
        for li in 0..n {
            let mut cut = l_terms + 1;
            for d in 1..=l_terms {
                let id = leaf_node[d][li] as usize;
                if (node_max[d][id] as usize) <= d {
                    cut = d;
                    break;
                }
            }
            cut_hist[cut] += 1;
            for d in 1..=l_terms.min(cut) {
                let id = leaf_node[d][li] as usize;
                if !alive_seen[d][id] {
                    alive_seen[d][id] = true;
                    alive_d[d] += 1;
                }
            }
        }
        let tot_trie: u64 = nodes_d.iter().sum();
        let tot_alive: u64 = alive_d.iter().sum();
        println!("  prefix tree of these leaves: {} nodes; with every dead subtree cut at its top: {} nodes ({:.1}%)", tot_trie, tot_alive, 100.0 * tot_alive as f64 / tot_trie.max(1) as f64);
        print!("  nodes by depth (all/kept):");
        for d in 1..=l_terms {
            print!(" {}:{}/{}", d, nodes_d[d], alive_d[d]);
        }
        println!();
        print!("  leaves by the depth where their path is cut ({} = never: the leaf needs a search):", l_terms + 1);
        for d in 1..=l_terms + 1 {
            if cut_hist[d] > 0 {
                print!(" {}:{}", d, cut_hist[d]);
            }
        }
        println!();
        let gen_leaves: u64 = cut_hist[l_terms] + cut_hist[l_terms + 1];
        let search_nodes: u64 = lres.iter().enumerate().filter(|(li, r)| r.verdict == 0 && dstar[*li] == 255).map(|(_, r)| r.nodes).sum();
        println!("  leaves still generated: {} of {} ({:.1}%); of them {} need a search, holding {:.1}% of all search nodes", gen_leaves, n, 100.0 * gen_leaves as f64 / n.max(1) as f64, cut_hist[l_terms + 1], 100.0 * search_nodes as f64 / tot_nodes.max(1) as f64);
    }
    let _ = (n_sat, n_abort);
}
