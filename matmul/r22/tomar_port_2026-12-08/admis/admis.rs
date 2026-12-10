// admis: an independent model of Tomar's admissible sets (arXiv:2610.11823, Definition 6.1) and a search for them.
//
// A set F of 22 distinct nonzero 3x3 matrices over F2 is admissible if |F n S| <= cap(S) for every subspace S of
// the family K.  The file kept_*.txt of rank333-f2 lists K: one row "dim cap v1 v2 ..." per subspace, the v's
// being its nonzero matrices as 9-bit integers (bit 3i+j = entry (i,j)).  The 511 hyperplanes are rows of K with
// cap 22 - 3 rk(phi), which is condition (b) of the definition.  Cases: (I) at most 12 matrices of rank one,
// (I') exactly 13, (II) at least 14 (then K also holds the 441 lines of class 479 at cap 1, and a condition on the
// type of F that this program does not yet apply).
//
// Order: by rank, then by the integer; case II takes rank 1, 2, 3, cases I and I' rank 3, 2, 1.  A set is canonical
// if it is the smallest in its orbit under G = { a -> P a Q, a -> P a^T Q } (order 56,448), where F < F' when the
// smallest element of the symmetric difference lies in F.
//
// Modes:
//   admis check  KEPT SETS [--order 321|123]      gates: his sets satisfy every row and are canonical; K is G-invariant
//   admis nodes  KEPT SETS [--order ..]           for the prefixes of his sets: candidates and active rows by depth
//   admis search KEPT [--order ..] [--kmin a --kmax b] [--out F] ...   the search (see below)
use std::collections::HashMap;
use std::env;
use std::fs;
use std::io::Write;
use std::time::Instant;

// the completion kernel (../kernel/ckern.rs): here for his root test at the leaves
#[allow(dead_code)]
mod ck {
    include!("ckern_lib.rs");
}

type Mask = [u64; 8];
const NE: usize = 511;

#[inline]
fn m_set(m: &mut Mask, i: usize) {
    m[i >> 6] |= 1u64 << (i & 63);
}
#[inline]
fn m_get(m: &Mask, i: usize) -> bool {
    (m[i >> 6] >> (i & 63)) & 1 == 1
}
#[inline]
fn m_and_pop(a: &Mask, b: &Mask) -> u32 {
    let mut s = 0;
    for k in 0..8 {
        s += (a[k] & b[k]).count_ones();
    }
    s
}
#[inline]
fn m_pop(a: &Mask) -> u32 {
    a.iter().map(|x| x.count_ones()).sum()
}

fn rank3(x: u16) -> u8 {
    let mut bas: Vec<u16> = Vec::new();
    for i in 0..3 {
        let mut r = (x >> (3 * i)) & 7;
        for &b in bas.iter() {
            r = r.min(r ^ b);
        }
        if r != 0 {
            bas.push(r);
        }
    }
    bas.len() as u8
}

struct Model {
    idx_of: Vec<u16>,     // 9-bit matrix -> position in the order (0..510); idx_of[0] unused
    elem: Vec<u16>,       // position -> matrix
    rank: Vec<u8>,        // by position
    class_start: [usize; 4], // positions of the three rank classes in order: class c occupies class_start[c]..class_start[c+1]
    class_rank: [u8; 3],
    rows: Vec<Mask>,      // in position space
    cap: Vec<u8>,
    dim: Vec<u8>,
    gperm: Vec<u16>,      // gperm[g * 512 + position] -> position
    ng: usize,
}

fn gl3() -> Vec<[u16; 3]> {
    let mut out = Vec::new();
    for r0 in 1..8u16 {
        for r1 in 1..8u16 {
            for r2 in 1..8u16 {
                // rank 3?
                let m = [r0, r1, r2];
                let mut bas = [0u16; 3];
                let mut rk = 0;
                for i in 0..3 {
                    let mut v = m[i];
                    while v != 0 {
                        let h = 15 - v.leading_zeros() as usize;
                        if bas[h] == 0 {
                            bas[h] = v;
                            rk += 1;
                            break;
                        }
                        v ^= bas[h];
                    }
                }
                if rk == 3 {
                    out.push(m);
                }
            }
        }
    }
    assert_eq!(out.len(), 168);
    out
}
// rows of a (3 bits each) -> a Q
fn mul_right(a: u16, q: &[u16; 3]) -> u16 {
    let mut r = 0u16;
    for i in 0..3 {
        let row = (a >> (3 * i)) & 7;
        let mut o = 0u16;
        for k in 0..3 {
            if (row >> k) & 1 == 1 {
                o ^= q[k];
            }
        }
        r |= o << (3 * i);
    }
    r
}
// P a: row i of the result is the sum of the rows k of a with P[i][k] = 1
fn mul_left(p: &[u16; 3], a: u16) -> u16 {
    let mut r = 0u16;
    for i in 0..3 {
        let mut o = 0u16;
        for k in 0..3 {
            if (p[i] >> k) & 1 == 1 {
                o ^= (a >> (3 * k)) & 7;
            }
        }
        r |= o << (3 * i);
    }
    r
}
fn transpose(a: u16) -> u16 {
    let mut r = 0u16;
    for i in 0..3 {
        for j in 0..3 {
            if (a >> (3 * i + j)) & 1 == 1 {
                r |= 1 << (3 * j + i);
            }
        }
    }
    r
}

fn load_model(kept: &str, order: &str) -> Model {
    let t0 = Instant::now();
    // order of the rank classes
    let class_rank: [u8; 3] = match order {
        "321" => [3, 2, 1],
        "123" => [1, 2, 3],
        _ => panic!("--order 321 or 123"),
    };
    let mut elem: Vec<u16> = Vec::with_capacity(NE);
    let mut class_start = [0usize; 4];
    for (c, &rk) in class_rank.iter().enumerate() {
        class_start[c] = elem.len();
        for v in 1..512u16 {
            if rank3(v) == rk {
                elem.push(v);
            }
        }
    }
    class_start[3] = elem.len();
    assert_eq!(elem.len(), NE);
    let mut idx_of = vec![0u16; 512];
    for (i, &v) in elem.iter().enumerate() {
        idx_of[v as usize] = i as u16;
    }
    let rank: Vec<u8> = elem.iter().map(|&v| rank3(v)).collect();
    // the rows
    let data = fs::read(kept).expect("kept file");
    let mut rows: Vec<Mask> = Vec::new();
    let mut cap: Vec<u8> = Vec::new();
    let mut dim: Vec<u8> = Vec::new();
    let mut pos = 0usize;
    let n = data.len();
    let mut nums: Vec<u32> = Vec::with_capacity(260);
    while pos < n {
        nums.clear();
        while pos < n && data[pos] != b'\n' {
            while pos < n && data[pos] == b' ' {
                pos += 1;
            }
            if pos < n && data[pos].is_ascii_digit() {
                let mut v = 0u32;
                while pos < n && data[pos].is_ascii_digit() {
                    v = v * 10 + (data[pos] - b'0') as u32;
                    pos += 1;
                }
                nums.push(v);
            } else if pos < n && data[pos] != b'\n' {
                pos += 1;
            }
        }
        pos += 1;
        if nums.len() < 3 {
            continue;
        }
        let d = nums[0] as usize;
        assert_eq!(nums.len(), 2 + (1usize << d) - 1, "row length does not match its dimension");
        let mut m: Mask = [0; 8];
        for &v in nums[2..].iter() {
            m_set(&mut m, idx_of[v as usize] as usize);
        }
        rows.push(m);
        cap.push(nums[1] as u8);
        dim.push(d as u8);
    }
    // the group
    let g3 = gl3();
    let mut gperm: Vec<u16> = Vec::with_capacity(56448 * 512);
    for tr in 0..2 {
        for p in g3.iter() {
            for q in g3.iter() {
                for i in 0..512usize {
                    if i >= NE {
                        gperm.push(0);
                        continue;
                    }
                    let mut a = elem[i];
                    if tr == 1 {
                        a = transpose(a);
                    }
                    let b = mul_left(p, mul_right(a, q));
                    gperm.push(idx_of[b as usize]);
                }
            }
        }
    }
    let ng = gperm.len() / 512;
    eprintln!("model: {} rows, {} group elements, order {}; loaded in {:.1} s", rows.len(), ng, order, t0.elapsed().as_secs_f64());
    Model { idx_of, elem, rank, class_start, class_rank, rows, cap, dim, gperm, ng }
}

fn read_sets(path: &str, md: &Model) -> Vec<Vec<u16>> {
    let mut out = Vec::new();
    for line in fs::read_to_string(path).unwrap().lines() {
        let v: Vec<u16> = line.split_whitespace().filter_map(|t| t.parse::<u16>().ok()).map(|x| md.idx_of[x as usize]).collect();
        if v.is_empty() {
            continue;
        }
        let mut s = v.clone();
        s.sort_unstable();
        out.push(s);
    }
    out
}

fn mask_of(set: &[u16]) -> Mask {
    let mut m: Mask = [0; 8];
    for &x in set {
        m_set(&mut m, x as usize);
    }
    m
}

// the smallest element of (gF symmetric-difference F), and whether it lies in gF; None if gF = F
fn first_diff(md: &Model, g: usize, set: &[u16], fm: &Mask) -> Option<(usize, bool)> {
    let gp = &md.gperm[g * 512..g * 512 + 512];
    let mut im: Mask = [0; 8];
    for &x in set {
        m_set(&mut im, gp[x as usize] as usize);
    }
    for k in 0..8 {
        let d = im[k] ^ fm[k];
        if d != 0 {
            let b = d.trailing_zeros() as usize;
            return Some((64 * k + b, (im[k] >> b) & 1 == 1));
        }
    }
    None
}
// canonical by definition: no group element maps the set to a smaller one
fn canonical_brute(md: &Model, set: &[u16]) -> bool {
    let fm = mask_of(set);
    for g in 0..md.ng {
        if let Some((_, in_image)) = first_diff(md, g, set, &fm) {
            if in_image {
                return false;
            }
        }
    }
    true
}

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
                    let i0 = nref.fetch_add(4, std::sync::atomic::Ordering::Relaxed);
                    if i0 >= n {
                        break;
                    }
                    for i in i0..(i0 + 4).min(n) {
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

// Corollary 4.6 of the paper (his --typecut 95): the ranks sum to at least 28, and five types are excluded
fn type_excluded(n2: i32, n3: i32) -> bool {
    let dl = n2 + 2 * n3 - 5;
    dl < 1 || (dl == 1 && (n3 >= 3 || (n3 >= 2 && n2 >= 2) || (n3 >= 1 && n2 >= 4))) || (n2 == 3 && n3 == 2) || (n2 == 1 && n3 == 3)
}
const INF: u16 = u16::MAX;
const R22: usize = 22;
static STOP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

struct Stats {
    nodes: [u64; 24],     // nodes entered, by depth
    children: [u64; 24],  // children tried at nodes of this depth
    rej_canon: [u64; 24],
    rej_count: [u64; 24],
    rej_look: [u64; 24],
    rej_k: [u64; 24],
    act_sum: [u64; 24],   // total length of the active-row lists of the nodes of this depth
    leaves: u64,
    root_ok: u64,
    finals: u64,
    hash: u64,
    rej_type: u64,
    rej_type_early: u64,
    rej_dual: [u64; 23],
    finals_extra: u64,
    hash_extra: u64,
    comp_nodes: u64,
    comp_unsat: u64,
    comp_sat: u64,
    comp_abort: u64,
    canon_checks: u64,
    canon_mismatch: u64,
}
impl Stats {
    fn new() -> Stats {
        Stats { nodes: [0; 24], children: [0; 24], rej_canon: [0; 24], rej_count: [0; 24], rej_look: [0; 24], rej_k: [0; 24], act_sum: [0; 24], leaves: 0, root_ok: 0, finals: 0, hash: 0, rej_type: 0, rej_type_early: 0, rej_dual: [0; 23], finals_extra: 0, hash_extra: 0, comp_nodes: 0, comp_unsat: 0, comp_sat: 0, comp_abort: 0, canon_checks: 0, canon_mismatch: 0 }
    }
    fn add(&mut self, o: &Stats) {
        for d in 0..24 {
            self.nodes[d] += o.nodes[d];
            self.children[d] += o.children[d];
            self.rej_canon[d] += o.rej_canon[d];
            self.rej_count[d] += o.rej_count[d];
            self.rej_look[d] += o.rej_look[d];
            self.rej_k[d] += o.rej_k[d];
            self.act_sum[d] += o.act_sum[d];
        }
        self.leaves += o.leaves;
        self.root_ok += o.root_ok;
        self.finals += o.finals;
        self.hash = self.hash.wrapping_add(o.hash);
        self.rej_type += o.rej_type;
        self.rej_type_early += o.rej_type_early;
        for d in 0..23 {
            self.rej_dual[d] += o.rej_dual[d];
        }
        self.finals_extra += o.finals_extra;
        self.hash_extra = self.hash_extra.wrapping_add(o.hash_extra);
        self.comp_nodes += o.comp_nodes;
        self.comp_unsat += o.comp_unsat;
        self.comp_sat += o.comp_sat;
        self.comp_abort += o.comp_abort;
        self.canon_checks += o.canon_checks;
        self.canon_mismatch += o.canon_mismatch;
    }
}

struct Search<'a> {
    md: &'a Model,
    kmin: usize,
    kmax: usize,
    rank1_mask: Mask,        // positions of the rank-one matrices
    class_of: Vec<u8>,       // position -> index of its rank class in the order
    above: Vec<Mask>,        // above[u]: positions greater than u
    set: Vec<u16>,
    fm: Mask,
    k1: usize,
    act: Vec<Vec<(u32, u8)>>,   // per depth: rows that can still bind, with what is left of their capacity
    live: Vec<Vec<(u32, u16)>>, // per depth: group elements that can still make a completion non-canonical
    st: Stats,
    out: Vec<Vec<u16>>,
    check_canon: u64,
    split: usize,               // collect the nodes of this depth instead of searching below them (0: search all)
    jobs: Vec<Vec<u16>>,
    typecut: bool,
    root: Option<&'a RootTest>,
    resid: Option<(&'a Vec<Mask>, &'a Vec<u8>)>,
    keep_sets: bool,
    tick: u64,
    deadline: Option<(Instant, f64)>,
    forb: Vec<Vec<Mask>>,       // per depth, per candidate: what taking it forbids
    cand_at: Vec<Mask>,         // per depth: the candidates of the node on the current path
    ckr: Option<ck::Solver<'a>>,  // the kernel, for the root test with its sets
    complete: bool,               // run the completion search on every set that passes the root test
    extra: Option<(&'a Vec<Mask>, &'a Vec<u8>)>, // rows to count the final sets against
    dual2: bool,                  // the two-row bound of the rank-one phase
    dual_rounds: usize,
    tail_on: bool,              // the rank-one phase in one word (rank one last, all 49 in the last word)
    tact: Vec<Vec<(u64, u8)>>,  // per depth in that phase: (row restricted to the rank-one candidates, what is left)
    tforb: Vec<[u64; 64]>,      // per depth, per candidate bit: what taking it forbids
    dual: bool,                 // the greedy bound over several rows
    sav: Vec<u8>,               // scratch: what each row of the child saves
    ord: Vec<u32>,              // scratch: the rows of the child by saving, largest first
}

impl<'a> Search<'a> {
    fn new(md: &'a Model, kmin: usize, kmax: usize) -> Search<'a> {
        let mut rank1_mask: Mask = [0; 8];
        let mut class_of = vec![0u8; NE];
        for x in 0..NE {
            if md.rank[x] == 1 {
                m_set(&mut rank1_mask, x);
            }
            for c in 0..3 {
                if x >= md.class_start[c] && x < md.class_start[c + 1] {
                    class_of[x] = c as u8;
                }
            }
        }
        let mut above: Vec<Mask> = Vec::with_capacity(NE);
        for u in 0..NE {
            let mut m: Mask = [0; 8];
            for x in u + 1..NE {
                m_set(&mut m, x);
            }
            above.push(m);
        }
        let mut act: Vec<Vec<(u32, u8)>> = (0..=R22).map(|_| Vec::new()).collect();
        act[0] = (0..md.rows.len()).map(|r| (r as u32, md.cap[r])).collect();
        let mut live: Vec<Vec<(u32, u16)>> = (0..=R22).map(|_| Vec::new()).collect();
        live[0] = (0..md.ng).map(|g| (g as u32, INF)).collect();
        let forb: Vec<Vec<Mask>> = (0..=R22).map(|_| vec![[0u64; 8]; NE]).collect();
        Search { md, kmin, kmax, rank1_mask, class_of, above, set: Vec::new(), fm: [0; 8], k1: 0, act, live, st: Stats::new(), out: Vec::new(), check_canon: 0, split: 0, jobs: Vec::new(), typecut: false, root: None, resid: None, keep_sets: true, tick: 0, deadline: None, forb, cand_at: vec![[0u64; 8]; R22 + 2], ckr: None, complete: false, extra: None, dual2: false, dual_rounds: 4, tail_on: md.class_rank[2] == 1 && md.class_start[2] >= 448, tact: (0..=R22 + 1).map(|_| Vec::new()).collect(), tforb: vec![[0u64; 64]; R22 + 2], dual: false, sav: Vec::new(), ord: Vec::new() }
    }
    // is F0 + u canonical, given the live list of F0?  fills the live list of the child
    fn canon_child(&mut self, d: usize, u: usize) -> bool {
        let md = self.md;
        let (lo, hi) = self.live.split_at_mut(d + 1);
        let live_in = &lo[d];
        let live_out = &mut hi[0];
        live_out.clear();
        let cu = self.class_of[u];
        let mut newset: Option<(Vec<u16>, Mask)> = None;
        for &(g, c) in live_in.iter() {
            let gu = md.gperm[g as usize * 512 + u] as usize;
            if c == INF {
                if gu < u {
                    return false;
                } else if gu == u {
                    live_out.push((g, INF));
                } else {
                    live_out.push((g, u as u16));
                }
            } else {
                let c = c as usize;
                if gu < c {
                    return false;
                }
                if gu == c {
                    if newset.is_none() {
                        let mut s2 = self.set.clone();
                        s2.push(u as u16);
                        let mut m2 = self.fm;
                        m_set(&mut m2, u);
                        newset = Some((s2, m2));
                    }
                    let (s2, m2) = newset.as_ref().unwrap();
                    match first_diff(md, g as usize, s2, m2) {
                        None => live_out.push((g, INF)),
                        Some((m, in_image)) => {
                            if in_image {
                                return false;
                            }
                            if self.class_of[m] >= cu {
                                live_out.push((g, m as u16));
                            }
                        }
                    }
                } else if self.class_of[c] >= cu {
                    // a first difference in an earlier rank class can never be undercut again
                    live_out.push((g, c as u16));
                }
            }
        }
        true
    }
    fn at_leaf(&mut self) {
    let mut ok_type = true;
    if self.typecut {
        // Corollary 4.6: the ranks sum to at least 28, and five types are excluded
        let n3 = self.set.iter().filter(|&&x| self.md.rank[x as usize] == 3).count() as i32;
        let n2 = self.set.iter().filter(|&&x| self.md.rank[x as usize] == 2).count() as i32;
        if type_excluded(n2, n3) {
            ok_type = false;
            self.st.rej_type += 1;
        }
    }
    if ok_type && self.k1 >= self.kmin && self.k1 <= self.kmax {
        self.st.leaves += 1;
        let vals: Vec<u16> = self.set.iter().map(|&x| self.md.elem[x as usize]).collect();
        let mut keep = true;
        if let Some(sv) = self.ckr.as_mut() {
            if sv.load(&vals) && sv.root_alive() {
                self.st.root_ok += 1;
                if self.complete {
                    // the completion search on the set: it must be refuted
                    sv.dfs(0);
                    self.st.comp_nodes += sv.nodes;
                    if sv.found {
                        self.st.comp_sat += 1;
                    } else if sv.aborted {
                        self.st.comp_abort += 1;
                    } else {
                        self.st.comp_unsat += 1;
                    }
                }
            } else {
                keep = false;
            }
        } else if let Some(rt) = self.root {
            if rt.leaf_ok(&vals) {
                self.st.root_ok += 1;
            } else {
                keep = false;
            }
        }
        if keep {
            if let Some((rm, rc)) = self.resid {
                for r in 0..rm.len() {
                    if m_and_pop(&rm[r], &self.fm) > rc[r] as u32 {
                        keep = false;
                        break;
                    }
                }
            }
        }
        if keep {
            self.st.finals += 1;
            // an order-free check value of the list of final sets
            let mut h: u64 = 0xcbf29ce484222325;
            for &v in vals.iter() {
                h = (h ^ v as u64).wrapping_mul(0x100000001b3);
            }
            self.st.hash = self.st.hash.wrapping_add(h);
            // rows that are counted, not enforced (--count-rows): how many final sets respect all of them?
            if let Some((xm, xc)) = self.extra {
                let mut ok = true;
                for r in 0..xm.len() {
                    if m_and_pop(&xm[r], &self.fm) > xc[r] as u32 {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    self.st.finals_extra += 1;
                    self.st.hash_extra = self.st.hash_extra.wrapping_add(h);
                }
            }
            if self.keep_sets {
                self.out.push(vals);
            }
        }
    }
    }

    fn dfs(&mut self, d: usize, cand: Mask) {
        self.st.nodes[d] += 1;
        self.tick += 1;
        if self.tick & 0x3FFF == 0 {
            if let Some((t0, lim)) = self.deadline {
                if t0.elapsed().as_secs_f64() > lim {
                    STOP.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            }
        }
        if STOP.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        if d == R22 {
            self.at_leaf();
            return;
        }
        self.st.act_sum[d] += self.act[d].len() as u64;
        if self.split > 0 && d == self.split {
            self.jobs.push(self.set.clone());
            return;
        }
        let md = self.md;
        let need2 = (R22 - d - 1) as u32; // elements still needed after this child
        // what each candidate would forbid: the rows with one place left that hold it
        if need2 > 0 {
            for w in 0..8 {
                let mut bits = cand[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    self.forb[d][64 * w + b] = [0; 8];
                }
            }
            for &(r, res) in self.act[d].iter() {
                if res == 1 {
                    let row = &md.rows[r as usize];
                    for w in 0..8 {
                        let mut bits = row[w] & cand[w];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let f = &mut self.forb[d][64 * w + b];
                            for k in 0..8 {
                                f[k] |= row[k];
                            }
                        }
                    }
                }
            }
        }
        for w in 0..8 {
            let mut bits = cand[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let u = 64 * w + b;
                self.st.children[d] += 1;
                let is1 = md.rank[u] == 1;
                // the case: no more than kmax matrices of rank one; rank-one matrices come first or last in the order
                if is1 && self.k1 + 1 > self.kmax {
                    self.st.rej_k[d] += 1;
                    continue;
                }
                if !is1 && md.class_rank[0] == 1 && self.k1 < self.kmin {
                    // rank one comes first: once a matrix of higher rank is taken no rank-one matrix can follow
                    self.st.rej_k[d] += 1;
                    continue;
                }
                if is1 && self.k1 == 0 && md.class_rank[2] == 1 {
                    // rank one comes last: with the first rank-one matrix the type is fixed, (22 - d, n2, n3)
                    let n1 = R22 - d;
                    if n1 < self.kmin || n1 > self.kmax {
                        self.st.rej_k[d] += 1;
                        continue;
                    }
                    if self.typecut {
                        let n3 = self.set.iter().filter(|&&x| md.rank[x as usize] == 3).count() as i32;
                        let n2 = d as i32 - n3;
                        if type_excluded(n2, n3) {
                            self.st.rej_type_early += 1;
                            continue;
                        }
                    }
                }
                let k_now = self.k1 + is1 as usize;
                let uw = u >> 6;
                let ub = 1u64 << (u & 63);
                let mut cu: Mask = [0; 8];
                let mut cnt = 0u32;
                if need2 > 0 {
                    // enough candidates left, with the bound on rank-one matrices (cheap: before the canonicity test)
                    let f = self.forb[d][u];
                    for k in 0..8 {
                        cu[k] = cand[k] & self.above[u][k] & !f[k];
                    }
                    cnt = m_pop(&cu);
                    let r1c = m_and_pop(&cu, &self.rank1_mask);
                    let usable = cnt - r1c + r1c.min((self.kmax - k_now) as u32);
                    if usable < need2 {
                        self.st.rej_count[d] += 1;
                        continue;
                    }
                    if k_now + (r1c as usize) < self.kmin {
                        self.st.rej_k[d] += 1;
                        continue;
                    }
                } else if k_now < self.kmin {
                    self.st.rej_k[d] += 1;
                    continue;
                }
                // canonicity
                let ok = self.canon_child(d, u);
                if self.check_canon > 0 {
                    self.st.canon_checks += 1;
                    if self.st.canon_checks % self.check_canon == 0 {
                        let mut s2 = self.set.clone();
                        s2.push(u as u16);
                        if canonical_brute(md, &s2) != ok {
                            self.st.canon_mismatch += 1;
                        }
                    }
                }
                if !ok {
                    self.st.rej_canon[d] += 1;
                    continue;
                }
                if need2 > 0 {
                    // the rows of the child, and the look-ahead: a row must be able to take what cannot go outside it
                    let (lo, hi) = self.act.split_at_mut(d + 1);
                    let act_in = &lo[d];
                    let act_out = &mut hi[0];
                    act_out.clear();
                    let mut dead = false;
                    let dual = self.dual;
                    self.sav.clear();
                    for &(r, res) in act_in.iter() {
                        let row = &md.rows[r as usize];
                        let has = (row[uw] & ub != 0) as u8;
                        let res2 = res - has;
                        // a row with room for everything still to come can never bind again
                        if res2 == 0 || res2 as u32 >= need2 {
                            continue;
                        }
                        let inc = m_and_pop(row, &cu);
                        if inc <= res2 as u32 {
                            continue;
                        }
                        if need2 > cnt - inc + res2 as u32 {
                            dead = true;
                            break;
                        }
                        act_out.push((r, res2));
                        if dual {
                            self.sav.push((inc - res2 as u32).min(255) as u8);
                        }
                    }
                    if dead {
                        self.st.rej_look[d] += 1;
                        continue;
                    }
                    if dual && !act_out.is_empty() {
                        // a bound from several rows: at most (what is left in the chosen rows) + (candidates outside
                        // them) elements can still come.  Rows are taken greedily, the largest saving first, each for
                        // what it saves beyond the candidates already covered.
                        let slack = cnt - need2;
                        let n = act_out.len();
                        let mut count = [0u32; 256];
                        for &sv in self.sav.iter() {
                            count[sv as usize] += 1;
                        }
                        let mut start = [0u32; 256];
                        let mut acc = 0u32;
                        for sv in (0..256).rev() {
                            start[sv] = acc;
                            acc += count[sv];
                        }
                        self.ord.clear();
                        self.ord.resize(n, 0);
                        for i in 0..n {
                            let sv = self.sav[i] as usize;
                            self.ord[start[sv] as usize] = i as u32;
                            start[sv] += 1;
                        }
                        let mut free = cu;
                        let mut gain = 0u32;
                        for &i in self.ord.iter() {
                            let (r, res2) = act_out[i as usize];
                            let row = &md.rows[r as usize];
                            let inc = m_and_pop(row, &free);
                            if inc > res2 as u32 {
                                gain += inc - res2 as u32;
                                if gain > slack {
                                    dead = true;
                                    break;
                                }
                                for k in 0..8 {
                                    free[k] &= !row[k];
                                }
                            }
                        }
                        if dead {
                            self.st.rej_dual[d] += 1;
                            continue;
                        }
                    }
                }
                self.set.push(u as u16);
                m_set(&mut self.fm, u);
                self.k1 = k_now;
                self.cand_at[d + 1] = cu;
                if self.tail_on && is1 {
                    self.enter_tail(d + 1, cu[7]);
                } else {
                    self.dfs(d + 1, cu);
                }
                self.k1 -= is1 as usize;
                self.fm[uw] &= !ub;
                self.set.pop();
            }
        }
    }
    // the rank-one phase: the rows of the node, restricted to the rank-one candidates left; rows with one
    // restriction are merged (the smallest remaining capacity stays)
    fn enter_tail(&mut self, d1: usize, cu7: u64) {
        let md = self.md;
        let mut list = std::mem::take(&mut self.tact[d1]);
        list.clear();
        for &(r, res) in self.act[d1].iter() {
            let m = md.rows[r as usize][7] & cu7;
            if m.count_ones() > res as u32 {
                list.push((m, res));
            }
        }
        list.sort_unstable();
        list.dedup_by_key(|e| e.0);
        // for the several-row bound: the rows that save most first (the lists keep this order below)
        list.sort_unstable_by_key(|e| (e.1 as i32 - e.0.count_ones() as i32, e.0));
        self.tact[d1] = list;
        self.dfs_tail(d1, cu7);
    }

    // dfs for the rank-one phase: every candidate is a rank-one matrix, a bit of the last word
    fn dfs_tail(&mut self, d: usize, cand: u64) {
        self.st.nodes[d] += 1;
        self.tick += 1;
        if self.tick & 0x3FFF == 0 {
            if let Some((t0, lim)) = self.deadline {
                if t0.elapsed().as_secs_f64() > lim {
                    STOP.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            }
        }
        if STOP.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        if d == R22 {
            self.at_leaf();
            return;
        }
        self.st.act_sum[d] += self.tact[d].len() as u64;
        if self.split > 0 && d == self.split {
            self.jobs.push(self.set.clone());
            return;
        }
        let need2 = (R22 - d - 1) as u32;
        if need2 > 0 {
            let mut bits = cand;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                self.tforb[d][b] = 0;
            }
            for i in 0..self.tact[d].len() {
                let (m, res) = self.tact[d][i];
                if res == 1 {
                    let mut bits = m & cand;
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        self.tforb[d][b] |= m;
                    }
                }
            }
        }
        let mut bits = cand;
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let u = 448 + b;
            self.st.children[d] += 1;
            if self.k1 + 1 > self.kmax {
                self.st.rej_k[d] += 1;
                continue;
            }
            let k_now = self.k1 + 1;
            let ubit = 1u64 << b;
            let mut cu = 0u64;
            let mut cnt = 0u32;
            if need2 > 0 {
                let above = if b == 63 { 0 } else { !0u64 << (b + 1) };
                cu = cand & above & !self.tforb[d][b];
                cnt = cu.count_ones();
                let usable = cnt.min((self.kmax - k_now) as u32);
                if usable < need2 {
                    self.st.rej_count[d] += 1;
                    continue;
                }
                if k_now + (cnt as usize) < self.kmin {
                    self.st.rej_k[d] += 1;
                    continue;
                }
            } else if k_now < self.kmin {
                self.st.rej_k[d] += 1;
                continue;
            }
            let ok = self.canon_child(d, u);
            if self.check_canon > 0 {
                self.st.canon_checks += 1;
                if self.st.canon_checks % self.check_canon == 0 {
                    let mut s2 = self.set.clone();
                    s2.push(u as u16);
                    if canonical_brute(self.md, &s2) != ok {
                        self.st.canon_mismatch += 1;
                    }
                }
            }
            if !ok {
                self.st.rej_canon[d] += 1;
                continue;
            }
            if need2 > 0 {
                let (lo, hi) = self.tact.split_at_mut(d + 1);
                let act_in = &lo[d];
                let act_out = &mut hi[0];
                act_out.clear();
                let mut dead = false;
                let dual = self.dual;
                let mut sum_sav = 0u32;
                let mut g1 = 0u32;
                let mut m1 = 0u64;
                for &(m, res) in act_in.iter() {
                    let res2 = res - ((m & ubit != 0) as u8);
                    if res2 == 0 || res2 as u32 >= need2 {
                        continue;
                    }
                    let inc = (m & cu).count_ones();
                    if inc <= res2 as u32 {
                        continue;
                    }
                    if need2 > cnt - inc + res2 as u32 {
                        dead = true;
                        break;
                    }
                    act_out.push((m, res2));
                    sum_sav += inc - res2 as u32;
                    if inc - res2 as u32 > g1 {
                        g1 = inc - res2 as u32;
                        m1 = m;
                    }
                }
                if dead {
                    self.st.rej_look[d] += 1;
                    continue;
                }
                let slack = cnt - need2;
                if self.dual2 && 2 * g1 > slack {
                    // two rows: the row that saves most, and the row that saves most beyond it.  A second row saves
                    // at most what the first does, so this is tried only when twice the first can pass the slack.
                    let free = cu & !m1;
                    let mut g2 = 0u32;
                    for &(m, res2) in act_out.iter() {
                        let g = (m & free).count_ones().saturating_sub(res2 as u32);
                        if g > g2 {
                            g2 = g;
                        }
                    }
                    if g1 + g2 > slack {
                        self.st.rej_dual[d] += 1;
                        continue;
                    }
                }
                if dual && sum_sav > slack {
                    // a bound from several rows: at most (what is left in the chosen rows) + (candidates outside
                    // them) elements can still come.  In each round the row that saves most beyond the candidates
                    // already covered is taken; a few rounds decide.
                    let mut free = cu;
                    let mut gain = 0u32;
                    for _round in 0..self.dual_rounds {
                        let mut best = 0u32;
                        let mut bm = 0u64;
                        for &(m, res2) in act_out.iter() {
                            let inc = (m & free).count_ones();
                            let g = inc.saturating_sub(res2 as u32);
                            if g > best {
                                best = g;
                                bm = m;
                            }
                        }
                        if best == 0 {
                            break;
                        }
                        gain += best;
                        if gain > slack {
                            dead = true;
                            break;
                        }
                        free &= !bm;
                    }
                    if dead {
                        self.st.rej_dual[d] += 1;
                        continue;
                    }
                }
            }
            self.set.push(u as u16);
            self.fm[7] |= ubit;
            self.k1 = k_now;
            self.cand_at[d + 1] = [0, 0, 0, 0, 0, 0, 0, cu];
            self.dfs_tail(d + 1, cu);
            self.k1 -= 1;
            self.fm[7] &= !ubit;
            self.set.pop();
        }
    }

    // rebuild the state of a prefix (a job), then search below it.  The levels this prefix shares with the one
    // before it on this thread are kept.
    fn run_job(&mut self, prefix: &[u16]) {
        let md = self.md;
        let mut lcp = 0usize;
        while lcp < prefix.len() && lcp < self.set.len() && self.set[lcp] == prefix[lcp] {
            lcp += 1;
        }
        self.set.truncate(lcp);
        self.fm = mask_of(&self.set);
        self.k1 = self.set.iter().filter(|&&x| md.rank[x as usize] == 1).count();
        if lcp == 0 {
            let mut all: Mask = [0; 8];
            for x in 0..NE {
                m_set(&mut all, x);
            }
            self.cand_at[0] = all;
        }
        for d in lcp..prefix.len() {
            let u = prefix[d] as usize;
            let cand = self.cand_at[d];
            let ok = self.canon_child(d, u);
            assert!(ok, "a job prefix is not canonical");
            let uw = u >> 6;
            let ub = 1u64 << (u & 63);
            let mut forb: Mask = [0; 8];
            for &(r, res) in self.act[d].iter() {
                if res == 1 && md.rows[r as usize][uw] & ub != 0 {
                    for k in 0..8 {
                        forb[k] |= md.rows[r as usize][k];
                    }
                }
            }
            let mut cu: Mask = [0; 8];
            for k in 0..8 {
                cu[k] = cand[k] & self.above[u][k] & !forb[k];
            }
            let (lo, hi) = self.act.split_at_mut(d + 1);
            let act_in = &lo[d];
            let act_out = &mut hi[0];
            act_out.clear();
            for &(r, res) in act_in.iter() {
                let row = &md.rows[r as usize];
                let has = (row[uw] & ub != 0) as u8;
                let res2 = res - has;
                if res2 == 0 || res2 as usize >= R22 - d - 1 {
                    continue;
                }
                let inc = m_and_pop(row, &cu);
                if inc <= res2 as u32 {
                    continue;
                }
                act_out.push((r, res2));
            }
            self.set.push(prefix[d]);
            m_set(&mut self.fm, u);
            if md.rank[u] == 1 {
                self.k1 += 1;
            }
            self.cand_at[d + 1] = cu;
        }
        let d0 = prefix.len();
        self.split = 0;
        // the job root was counted when the top of the tree was searched
        self.st.nodes[d0] = self.st.nodes[d0].wrapping_sub(1);
        self.st.act_sum[d0] = self.st.act_sum[d0].wrapping_sub(self.act[d0].len() as u64);
        let c0 = self.cand_at[d0];
        if self.tail_on && self.k1 >= 1 {
            self.enter_tail(d0, c0[7]);
        } else {
            self.dfs(d0, c0);
        }
    }
}

// the class table: one record per subspace (basis rows, class bound); its capacity is 22 - bound
fn load_table(path: &str, md: &Model, min_dim: usize) -> (Vec<Mask>, Vec<u8>, Vec<u8>) {
    let data = fs::read(path).expect("table file");
    let n = data.len() / 24;
    let mut rows: Vec<Mask> = Vec::new();
    let mut cap: Vec<u8> = Vec::new();
    let mut dim: Vec<u8> = Vec::new();
    for i in 0..n {
        let hi = u64::from_le_bytes(data[24 * i..24 * i + 8].try_into().unwrap());
        let lo = u64::from_le_bytes(data[24 * i + 8..24 * i + 16].try_into().unwrap());
        let lb = data[24 * i + 16] as i8;
        let k = data[24 * i + 17] as i8 as usize;
        if k < min_dim || k >= 9 {
            continue;
        }
        let key: u128 = ((hi as u128) << 64) | lo as u128;
        let basis: Vec<u16> = (0..k).map(|j| ((key >> (9 * j)) & 511) as u16).collect();
        let mut m: Mask = [0; 8];
        for t in 1..(1usize << k) {
            let mut v = 0u16;
            for j in 0..k {
                if (t >> j) & 1 == 1 {
                    v ^= basis[j];
                }
            }
            m_set(&mut m, md.idx_of[v as usize] as usize);
        }
        assert_eq!(m_pop(&m) as usize, (1usize << k) - 1, "a table key is not a basis");
        rows.push(m);
        cap.push((R22 as i32 - lb as i32).max(0) as u8);
        dim.push(k as u8);
    }
    (rows, cap, dim)
}

// His root test (rank333-f2/cpp/include/rootcut.h): for the full tensor, T(X) is fixed for each functional X, of rank
// 3 rk(X).  With hits[X] = #{a in F : X(a) = 1}: X is tight when hits = rank, slack-1 when hits = rank + 1.  A term a
// is dead when no pair (b, c), both nonzero, meets the conditions of every tight and slack-1 X through a; a set with a
// dead term has no decomposition.
#[derive(Clone, Copy)]
struct RInfo {
    rk: i32,
    cb: [u16; 9],
    cc: [u16; 9],
    ncb: usize,
    rker: [u16; 9],
    nrk: usize,
    lker: [u16; 9],
    nlk: usize,
}
#[derive(Clone, Copy)]
struct RSys {
    m: [u16; 9],
    r: [u8; 9],
    bad: bool,
}
impl RSys {
    fn new() -> RSys {
        RSys { m: [0; 9], r: [0; 9], bad: false }
    }
    #[inline]
    fn add(&mut self, mut mask: u16, mut rhs: u8) {
        if self.bad {
            return;
        }
        while mask != 0 {
            let h = 15 - mask.leading_zeros() as usize;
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
    fn rank(&self) -> usize {
        self.m.iter().filter(|&&x| x != 0).count()
    }
}
struct RootTest {
    inf: Vec<RInfo>,
    xs: Vec<Vec<u16>>, // functionals through each matrix
}
impl RootTest {
    fn new() -> RootTest {
        let mut tt = [[[0u8; 9]; 9]; 9];
        for i in 0..3 {
            for j in 0..3 {
                for k in 0..3 {
                    tt[3 * i + j][3 * j + k][3 * k + i] = 1;
                }
            }
        }
        let zero = RInfo { rk: 0, cb: [0; 9], cc: [0; 9], ncb: 0, rker: [0; 9], nrk: 0, lker: [0; 9], nlk: 0 };
        let mut inf = vec![zero; 512];
        for x in 1..512usize {
            let mut res = [0u16; 9];
            let mut rest = [0u16; 9];
            for y in 0..9 {
                let mut row = 0u16;
                for z in 0..9 {
                    let mut v = 0u8;
                    for xx in 0..9 {
                        if (x >> xx) & 1 == 1 {
                            v ^= tt[xx][y][z];
                        }
                    }
                    row |= (v as u16) << z;
                }
                res[y] = row;
            }
            for z in 0..9 {
                let mut row = 0u16;
                for y in 0..9 {
                    if (res[y] >> z) & 1 == 1 {
                        row |= 1 << y;
                    }
                }
                rest[z] = row;
            }
            let mut i = zero;
            let mut bv = [0u16; 9];
            let mut bc = [0u16; 9];
            for z in 0..9 {
                let mut a = rest[z];
                let mut k = 1u16 << z;
                while a != 0 {
                    let h = 15 - a.leading_zeros() as usize;
                    if bv[h] == 0 {
                        bv[h] = a;
                        bc[h] = k;
                        i.rk += 1;
                        break;
                    }
                    a ^= bv[h];
                    k ^= bc[h];
                }
                if a == 0 {
                    i.rker[i.nrk] = k;
                    i.nrk += 1;
                }
            }
            for h in (0..9).rev() {
                if bv[h] != 0 {
                    i.cb[i.ncb] = bv[h];
                    i.cc[i.ncb] = bc[h];
                    i.ncb += 1;
                }
            }
            let mut lv = [0u16; 9];
            let mut lc = [0u16; 9];
            for y in 0..9 {
                let mut a = res[y];
                let mut k = 1u16 << y;
                while a != 0 {
                    let h = 15 - a.leading_zeros() as usize;
                    if lv[h] == 0 {
                        lv[h] = a;
                        lc[h] = k;
                        break;
                    }
                    a ^= lv[h];
                    k ^= lc[h];
                }
                if a == 0 {
                    i.lker[i.nlk] = k;
                    i.nlk += 1;
                }
            }
            assert_eq!(i.rk, 3 * rank3(x as u16) as i32);
            inf[x] = i;
        }
        let mut xs: Vec<Vec<u16>> = vec![Vec::new(); 512];
        for a in 1..512usize {
            for x in 1..512usize {
                if (a & x).count_ones() & 1 == 1 {
                    xs[a].push(x as u16);
                }
            }
        }
        RootTest { inf, xs }
    }
    #[inline]
    fn in_col(i: &RInfo, b: u16) -> (bool, u16) {
        let mut a = b;
        let mut x = 0u16;
        for t in 0..i.ncb {
            let h = 15 - i.cb[t].leading_zeros() as usize;
            if (a >> h) & 1 == 1 {
                a ^= i.cb[t];
                x ^= i.cc[t];
            }
        }
        (a == 0, x)
    }
    fn term_ok(&self, a: usize, hits: &[i32; 512]) -> bool {
        let mut tight = [0u16; 256];
        let mut s1 = [0u16; 256];
        let (mut nt, mut ns) = (0usize, 0usize);
        for &x in self.xs[a].iter() {
            let s = hits[x as usize] - self.inf[x as usize].rk;
            if s == 0 {
                tight[nt] = x;
                nt += 1;
            } else if s == 1 {
                s1[ns] = x;
                ns += 1;
            }
        }
        if nt == 0 && ns == 0 {
            return true;
        }
        let mut bs = RSys::new();
        let mut base = RSys::new();
        for t in 0..nt {
            let i = &self.inf[tight[t] as usize];
            for k in 0..i.nlk {
                bs.add(i.lker[k], 0);
            }
            for k in 0..i.nrk {
                base.add(i.rker[k], 0);
            }
        }
        let mut fr = [0usize; 9];
        let mut nf = 0;
        for h in 0..9 {
            if bs.m[h] == 0 {
                fr[nf] = h;
                nf += 1;
            }
        }
        for sidx in 1..(1u32 << nf) {
            let mut b = 0u16;
            for t in 0..nf {
                if (sidx >> t) & 1 == 1 {
                    b |= 1 << fr[t];
                }
            }
            for h in 0..9 {
                if bs.m[h] != 0 {
                    let val = (bs.r[h] as u32) ^ ((bs.m[h] & b & ((1u16 << h) - 1)).count_ones() & 1);
                    if val != 0 {
                        b |= 1 << h;
                    }
                }
            }
            if b == 0 {
                continue;
            }
            let mut s = base;
            let mut ok = true;
            for t in 0..nt {
                let (inc, xv) = RootTest::in_col(&self.inf[tight[t] as usize], b);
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
            for t in 0..ns {
                if s.bad {
                    break;
                }
                let i = &self.inf[s1[t] as usize];
                let (inc, _) = RootTest::in_col(i, b);
                if !inc {
                    for k in 0..i.nrk {
                        s.add(i.rker[k], 0);
                    }
                }
            }
            if s.bad {
                continue;
            }
            if nt > 0 || s.rank() < 9 {
                return true;
            }
        }
        false
    }
    // vals: the matrices of the set
    fn leaf_ok(&self, vals: &[u16]) -> bool {
        let mut hits = [0i32; 512];
        for &a in vals {
            for &x in self.xs[a as usize].iter() {
                hits[x as usize] += 1;
            }
        }
        for &a in vals {
            if !self.term_ok(a as usize, &hits) {
                return false;
            }
        }
        true
    }
}

// the table subspaces of dimension >= 5 that the kept rows do not decide: not a kept row with a capacity at most the
// table's, and no kept superspace with a capacity at most the table's (his "summed at leaves" list)
fn residual_table_rows(md: &Model, trows: &[Mask], tcap: &[u8], tdim: &[u8]) -> (Vec<Mask>, Vec<u8>) {
    let mut kept_index: HashMap<Mask, u8> = HashMap::with_capacity(md.rows.len() * 2);
    for r in 0..md.rows.len() {
        kept_index.insert(md.rows[r], md.cap[r]);
    }
    let mut out_m = Vec::new();
    let mut out_c = Vec::new();
    for r in 0..trows.len() {
        if tdim[r] < 5 {
            continue;
        }
        let u = &trows[r];
        let c = tcap[r];
        if let Some(&kc) = kept_index.get(u) {
            if kc <= c {
                continue;
            }
        }
        // superspaces of every dimension above: closures of u with 1, 2, 3 further elements
        let mut dominated = false;
        let mut frontier: Vec<Mask> = vec![*u];
        let mut seen: std::collections::HashSet<Mask> = std::collections::HashSet::new();
        for _level in tdim[r]..8 {
            let mut next: Vec<Mask> = Vec::new();
            for w in frontier.iter() {
                // elements outside w, one per coset
                let mut covered = *w;
                for x in 0..NE {
                    if m_get(&covered, x) {
                        continue;
                    }
                    // w + <x>: w, x, and x + every element of w
                    let mut sup = *w;
                    m_set(&mut sup, x);
                    let vx = md.elem[x];
                    for k in 0..8 {
                        let mut bits = w[k];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let vy = md.elem[64 * k + b];
                            m_set(&mut sup, md.idx_of[(vx ^ vy) as usize] as usize);
                        }
                    }
                    for k in 0..8 {
                        covered[k] |= sup[k];
                    }
                    if !seen.insert(sup) {
                        continue;
                    }
                    if let Some(&kc) = kept_index.get(&sup) {
                        if kc <= c {
                            dominated = true;
                            break;
                        }
                    }
                    next.push(sup);
                }
                if dominated {
                    break;
                }
            }
            if dominated {
                break;
            }
            frontier = next;
        }
        if !dominated {
            out_m.push(*u);
            out_c.push(c);
        }
    }
    (out_m, out_c)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: admis check|nodes|search KEPT [SETS] [options]");
        return;
    }
    let mode = args[1].as_str();
    let kept = args[2].as_str();
    let mut order = "321".to_string();
    let mut sets_file: Option<String> = None;
    let mut kmin = 0usize;
    let mut kmax = 22usize;
    let mut out_file: Option<String> = None;
    let mut split = 3usize;
    let mut check_canon = 0u64;
    let mut max_jobs = usize::MAX;
    let mut table_file: Option<String> = None;
    let mut prefix_file: Option<String> = None;
    let mut lines: Vec<usize> = Vec::new();
    let mut typecut = false;
    let mut time_limit = 0.0f64;
    let mut root_test = false;
    let mut sample = 0usize;
    let mut seed = 1u64;
    let mut shuffle = false;
    let mut dual = false;
    let mut no_tail = false;
    let mut dual2 = false;
    let mut fast_root = false;
    let mut count_rows: Option<String> = None;
    let mut complete = false;
    let mut dual_rounds = 4usize;
    let mut job_range: (usize, usize) = (0, usize::MAX);
    let mut job_file: Option<String> = None;
    let mut i = 3;
    let nthreads: usize = env::var("ADMIS_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(10);
    while i < args.len() {
        match args[i].as_str() {
            "--order" => {
                i += 1;
                order = args[i].clone();
            }
            "--kmin" => { i += 1; kmin = args[i].parse().unwrap(); }
            "--kmax" => { i += 1; kmax = args[i].parse().unwrap(); }
            "--out" => { i += 1; out_file = Some(args[i].clone()); }
            "--split" => { i += 1; split = args[i].parse().unwrap(); }
            "--check-canon" => { i += 1; check_canon = args[i].parse().unwrap(); }
            "--max-jobs" => { i += 1; max_jobs = args[i].parse().unwrap(); }
            "--table" => { i += 1; table_file = Some(args[i].clone()); }
            "--prefixes" => { i += 1; prefix_file = Some(args[i].clone()); }
            "--lines" => { i += 1; lines = args[i].split(',').map(|t| t.parse::<usize>().unwrap()).collect(); }
            "--typecut" => typecut = true,
            "--time-limit" => { i += 1; time_limit = args[i].parse().unwrap(); }
            "--root-test" => root_test = true,
            "--sample" => { i += 1; sample = args[i].parse().unwrap(); }
            "--seed" => { i += 1; seed = args[i].parse().unwrap(); }
            "--shuffle" => shuffle = true,
            "--dual" => dual = true,
            "--no-tail" => no_tail = true,
            "--dual2" => dual2 = true,
            "--fast-root" => fast_root = true,
            "--count-rows" => { i += 1; count_rows = Some(args[i].clone()); }
            "--complete" => { fast_root = true; complete = true; }
            "--dual-rounds" => { i += 1; dual_rounds = args[i].parse().unwrap(); }
            "--job-range" => { i += 1; let v: Vec<usize> = args[i].split(',').map(|t| t.parse().unwrap()).collect(); job_range = (v[0], v[1]); }
            "--job-stats" => { i += 1; job_file = Some(args[i].clone()); }
            s => {
                if sets_file.is_none() {
                    sets_file = Some(s.to_string());
                }
            }
        }
        i += 1;
    }
    let md = load_model(kept, &order);
    let nrows = md.rows.len();
    if mode == "check" {
        let sets = read_sets(sets_file.as_ref().expect("a file of sets"), &md);
        println!("sets: {}; sizes {:?}", sets.len(), { let mut h: HashMap<usize, usize> = HashMap::new(); for s in sets.iter() { *h.entry(s.len()).or_insert(0) += 1; } h });
        // gate 1: every set satisfies every row
        let t0 = Instant::now();
        let viol: Vec<(u32, u32)> = par_map(sets.len(), nthreads, |si| {
            let fm = mask_of(&sets[si]);
            let mut bad = 0u32;
            let mut tight = 0u32;
            for r in 0..nrows {
                let c = m_and_pop(&md.rows[r], &fm);
                if c > md.cap[r] as u32 {
                    bad += 1;
                } else if c == md.cap[r] as u32 {
                    tight += 1;
                }
            }
            (bad, tight)
        });
        let nbad = viol.iter().filter(|v| v.0 > 0).count();
        let tight_avg = viol.iter().map(|v| v.1 as f64).sum::<f64>() / sets.len().max(1) as f64;
        println!("gate 1: sets that break a row: {} of {} (must be 0); rows at capacity, mean per set: {:.0}; {:.1} s", nbad, sets.len(), tight_avg, t0.elapsed().as_secs_f64());
        // gate 2: canonical under the definition
        let t0 = Instant::now();
        let canon: Vec<bool> = par_map(sets.len(), nthreads, |si| canonical_brute(&md, &sets[si]));
        println!("gate 2: sets that are canonical: {} of {} (must be all); {:.1} s", canon.iter().filter(|&&c| c).count(), sets.len(), t0.elapsed().as_secs_f64());
        // gate 3: the family of rows is invariant under the group: for generators, every image of a row is a row
        // with the same capacity
        let t0 = Instant::now();
        let mut index: HashMap<Mask, u8> = HashMap::with_capacity(nrows * 2);
        for r in 0..nrows {
            index.insert(md.rows[r], md.cap[r]);
        }
        assert_eq!(index.len(), nrows, "duplicate rows");
        // a few group elements: P-only, Q-only, the transpose, and some arbitrary ones
        let gens: Vec<usize> = vec![1, 2, 167, 168, 169, 168 * 5 + 3, 28223, 28224, 28225, 40000, 56447];
        let mut missing = 0usize;
        for &g in gens.iter() {
            let gp = &md.gperm[g * 512..g * 512 + 512];
            let bad: Vec<bool> = par_map(nrows, nthreads, |r| {
                let mut im: Mask = [0; 8];
                for k in 0..8 {
                    let mut w = md.rows[r][k];
                    while w != 0 {
                        let b = w.trailing_zeros() as usize;
                        w &= w - 1;
                        m_set(&mut im, gp[64 * k + b] as usize);
                    }
                }
                index.get(&im) != Some(&md.cap[r])
            });
            missing += bad.iter().filter(|&&b| b).count();
        }
        println!("gate 3: images of rows under {} group elements that are not rows of the same capacity: {} (must be 0); {:.1} s", gens.len(), missing, t0.elapsed().as_secs_f64());
        // the group acts by permutations of the rank classes
        let mut okrank = true;
        for g in 0..md.ng {
            for x in 0..NE {
                if md.rank[md.gperm[g * 512 + x] as usize] != md.rank[x] {
                    okrank = false;
                }
            }
        }
        let mut distinct: HashMap<Vec<u16>, usize> = HashMap::new();
        for g in 0..md.ng {
            distinct.insert(md.gperm[g * 512..g * 512 + 16].to_vec(), g);
        }
        println!("group: {} elements, rank preserved {}, distinct on the first 16 positions {}", md.ng, okrank, distinct.len());
        return;
    }
    if mode == "search" {
        let t0 = Instant::now();
        let root = if root_test || fast_root { Some(RootTest::new()) } else { None };
        // rows "dim cap v1 v2 .." that are counted against the final sets, not enforced
        let extra: Option<(Vec<Mask>, Vec<u8>)> = count_rows.as_ref().map(|f| {
            let mut ms: Vec<Mask> = Vec::new();
            let mut cs: Vec<u8> = Vec::new();
            for line in fs::read_to_string(f).expect("cannot read --count-rows").lines() {
                let v: Vec<usize> = line.split_whitespace().filter_map(|t| t.parse().ok()).collect();
                if v.len() < 3 {
                    continue;
                }
                let mut m: Mask = [0; 8];
                for &e in v[2..].iter() {
                    m_set(&mut m, md.idx_of[e] as usize);
                }
                ms.push(m);
                cs.push(v[1] as u8);
            }
            eprintln!("count-rows: {} rows", ms.len());
            (ms, cs)
        });
        // the kernel's tables and the full tensor, for the root test with sets (--fast-root)
        let ck_tb = ck::Tables::new();
        let ck_t = {
            let mut tt = vec![0u8; 729];
            for i3 in 0..3 {
                for j in 0..3 {
                    for k in 0..3 {
                        tt[(3 * i3 + j) * 81 + (3 * j + k) * 9 + 3 * k + i3] = 1;
                    }
                }
            }
            ck::Target::new(tt, 512, true, &ck_tb)
        };
        // the table subspaces the kept rows do not decide
        let resid: Option<(Vec<Mask>, Vec<u8>)> = table_file.as_ref().map(|tf| {
            let (trows, tcap, tdim) = load_table(tf, &md, 5);
            let n5 = trows.len();
            let (rm, rc) = residual_table_rows(&md, &trows, &tcap, &tdim);
            eprintln!("table: {} subspaces of dimension >= 5, {} of them not decided by the kept rows; {:.1} s", n5, rm.len(), t0.elapsed().as_secs_f64());
            (rm, rc)
        });
        // the top of the tree on one thread, down to the split depth
        let mut top = Search::new(&md, kmin, kmax);
        top.check_canon = check_canon;
        top.typecut = typecut;
        // the top of the tree runs without the several-row bound, so that the jobs are the same with and without it
        top.split = split;
        if no_tail {
            top.tail_on = false;
        }
        top.root = root.as_ref();
        if fast_root {
            top.ckr = Some(ck::Solver::new(&ck_t, &ck_tb));
        }
        top.complete = complete;
        top.extra = extra.as_ref().map(|e| (&e.0, &e.1));
        top.resid = resid.as_ref().map(|r| (&r.0, &r.1));
        top.keep_sets = out_file.is_some();
        let mut all: Mask = [0; 8];
        for x in 0..NE {
            m_set(&mut all, x);
        }
        if let Some(pf) = &prefix_file {
            // jobs given as prefixes: "index v1 v2 ..." lines of a frontier file, or the lines chosen with --lines
            let txt = fs::read_to_string(pf).unwrap();
            for (ln, line) in txt.lines().enumerate() {
                if !lines.is_empty() && !lines.contains(&ln) {
                    continue;
                }
                let v: Vec<u16> = line.split_whitespace().skip(1).filter_map(|t| t.parse::<u16>().ok()).map(|x| md.idx_of[x as usize]).collect();
                if !v.is_empty() {
                    top.jobs.push(v);
                }
            }
        } else {
            top.dfs(0, all);
        }
        let all_jobs = std::mem::take(&mut top.jobs);
        let njobs_all = all_jobs.len();
        // a random sample of the jobs, or the first ones, or all
        let mut pick: Vec<usize> = (0..njobs_all).filter(|&j| j >= job_range.0 && j <= job_range.1).collect();
        if sample > 0 && sample < pick.len() {
            let njobs_all = pick.len();
            let mut x: u64 = seed.wrapping_mul(0x9E3779B97F4A7C15) | 1;
            for i in (1..njobs_all).rev() {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                let j = (x % (i as u64 + 1)) as usize;
                pick.swap(i, j);
            }
            pick.truncate(sample);
            if !shuffle {
                // in the order of the frontier; with --shuffle the sample runs in its random order
                pick.sort_unstable();
            }
        }
        if pick.len() > max_jobs {
            pick.truncate(max_jobs);
        }
        eprintln!("top: {} jobs at depth {}, {} taken; {:.1} s", njobs_all, split, pick.len(), t0.elapsed().as_secs_f64());
        let mut total = Stats::new();
        total.add(&top.st);
        let mut sets: Vec<Vec<u16>> = std::mem::take(&mut top.out);
        drop(top);
        // jobs finished in an earlier run (lines "index nodes sets rootok final hash seconds 1" of the job log) are not run again
        let mut done_before: HashMap<usize, (u64, u64, u64, u64, u64, f64)> = HashMap::new();
        let mut extra_before: HashMap<usize, (u64, u64)> = HashMap::new();
        let mut comp_before: HashMap<usize, (u64, u64, u64, u64)> = HashMap::new();
        if let Some(jf) = &job_file {
            if let Ok(txt) = fs::read_to_string(jf) {
                for line in txt.lines() {
                    let a: Vec<&str> = line.split_whitespace().collect();
                    if a.len() >= 8 && a[7] == "1" {
                        if a.len() >= 10 {
                            extra_before.insert(a[0].parse().unwrap(), (a[8].parse().unwrap(), u64::from_str_radix(a[9], 16).unwrap()));
                        }
                        if a.len() >= 14 {
                            comp_before.insert(a[0].parse().unwrap(), (a[10].parse().unwrap(), a[11].parse().unwrap(), a[12].parse().unwrap(), a[13].parse().unwrap()));
                        }
                        done_before.insert(a[0].parse().unwrap(), (a[1].parse().unwrap(), a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), u64::from_str_radix(a[5], 16).unwrap(), a[6].parse().unwrap()));
                    }
                }
            }
        }
        let n_before = pick.iter().filter(|j| done_before.contains_key(j)).count();
        let (mut b_nodes, mut b_sets, mut b_root, mut b_final, mut b_hash, mut b_secs) = (0u64, 0u64, 0u64, 0u64, 0u64, 0f64);
        for j in pick.iter() {
            if let Some(v) = done_before.get(j) {
                b_nodes += v.0;
                b_sets += v.1;
                b_root += v.2;
                b_final += v.3;
                b_hash = b_hash.wrapping_add(v.4);
                b_secs += v.5;
            }
        }
        if n_before > 0 {
            eprintln!("resume: {} of the jobs were finished before ({} nodes, {} final sets)", n_before, b_nodes, b_final);
        }
        let picked_before: std::collections::HashSet<usize> = pick.iter().filter(|j| done_before.contains_key(j)).cloned().collect();
        pick.retain(|j| !done_before.contains_key(j));
        let job_log: Option<std::sync::Mutex<fs::File>> = job_file.as_ref().map(|jf| std::sync::Mutex::new(fs::OpenOptions::new().create(true).append(true).open(jf).unwrap()));
        let next = std::sync::atomic::AtomicUsize::new(0);
        // per job: index, nodes, leaves, finals, seconds on its thread, finished
        let results: Vec<(Stats, Vec<Vec<u16>>, Vec<(usize, u64, u64, u64, f64, bool)>)> = {
            let mut res = Vec::new();
            std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for _ in 0..nthreads.max(1) {
                    let (mdr, jr, pr, nr, rootr, residr, logr) = (&md, &all_jobs, &pick, &next, &root, &resid, &job_log);
                    let (cktr, cktbr) = (&ck_t, &ck_tb);
                    let extrar = &extra;
                    let keep = out_file.is_some();
                    hs.push(sc.spawn(move || {
                        let mut s = Search::new(mdr, kmin, kmax);
                        s.check_canon = check_canon;
                        s.typecut = typecut;
                        s.dual = dual;
                        s.dual_rounds = dual_rounds;
                        s.dual2 = dual2;
                        if no_tail {
                            s.tail_on = false;
                        }
                        s.root = rootr.as_ref();
                        if fast_root {
                            s.ckr = Some(ck::Solver::new(cktr, cktbr));
                        }
                        s.complete = complete;
                        s.extra = extrar.as_ref().map(|e| (&e.0, &e.1));
                        s.resid = residr.as_ref().map(|r| (&r.0, &r.1));
                        s.keep_sets = keep;
                        if time_limit > 0.0 {
                            s.deadline = Some((t0, time_limit));
                        }
                        let mut per: Vec<(usize, u64, u64, u64, f64, bool)> = Vec::new();
                        loop {
                            let j = nr.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if j >= pr.len() || STOP.load(std::sync::atomic::Ordering::Relaxed) {
                                break;
                            }
                            let tj = Instant::now();
                            let (n0, l0, r0, f0, h0) = (s.st.nodes.iter().sum::<u64>(), s.st.leaves, s.st.root_ok, s.st.finals, s.st.hash);
                            let (x0, hx0) = (s.st.finals_extra, s.st.hash_extra);
                            let (cu0, cs0, ca0, cn0) = (s.st.comp_unsat, s.st.comp_sat, s.st.comp_abort, s.st.comp_nodes);
                            s.run_job(&jr[pr[j]]);
                            let done = !STOP.load(std::sync::atomic::Ordering::Relaxed);
                            let rec = (pr[j], s.st.nodes.iter().sum::<u64>().wrapping_sub(n0), s.st.leaves - l0, s.st.finals - f0, tj.elapsed().as_secs_f64(), done);
                            if let Some(lg) = logr {
                                let mut f = lg.lock().unwrap();
                                // index nodes sets root-ok final check seconds done | final sets that respect the counted rows, their check | completions: refuted, satisfiable, over the limit, nodes
                                writeln!(f, "{} {} {} {} {} {:016x} {:.3} {} {} {:016x} {} {} {} {}", rec.0, rec.1, rec.2, s.st.root_ok - r0, rec.3, s.st.hash.wrapping_sub(h0), rec.4, done as u8, s.st.finals_extra - x0, s.st.hash_extra.wrapping_sub(hx0), s.st.comp_unsat - cu0, s.st.comp_sat - cs0, s.st.comp_abort - ca0, s.st.comp_nodes - cn0).unwrap();
                            }
                            per.push(rec);
                        }
                        (s.st, s.out, per)
                    }));
                }
                for h in hs {
                    res.push(h.join().unwrap());
                }
            });
            res
        };
        let mut per_all: Vec<(usize, u64, u64, u64, f64, bool)> = Vec::new();
        for (st, out, per) in results {
            total.add(&st);
            sets.extend(out);
            per_all.extend(per);
        }
        per_all.sort_by_key(|p| p.0);
        let el = t0.elapsed().as_secs_f64();
        total.leaves += b_sets;
        total.root_ok += b_root;
        total.finals += b_final;
        total.hash = total.hash.wrapping_add(b_hash);
        for (j, v) in extra_before.iter() {
            if picked_before.contains(j) {
                total.finals_extra += v.0;
                total.hash_extra = total.hash_extra.wrapping_add(v.1);
            }
        }
        for (j, v) in comp_before.iter() {
            if picked_before.contains(j) {
                total.comp_unsat += v.0;
                total.comp_sat += v.1;
                total.comp_abort += v.2;
                total.comp_nodes += v.3;
            }
        }
        let nn: u64 = total.nodes.iter().sum::<u64>() + b_nodes;
        let ndone = per_all.iter().filter(|p| p.5).count() + n_before;
        let secs_all: f64 = per_all.iter().map(|p| p.4).sum::<f64>() + b_secs;
        if STOP.load(std::sync::atomic::Ordering::Relaxed) {
            println!("INCOMPLETE: stopped at the time limit of {} s; the counts below are partial", time_limit);
        }
        println!("search: order {}, rank-one count {}..{}{}: {} nodes, {:.1} s wall on {} threads", order, kmin, kmax, if typecut { ", type condition" } else { "" }, nn, el, nthreads);
        println!("jobs: {} at depth {}, {} taken ({} finished in an earlier run), {} finished; seconds on their threads {:.1}", njobs_all, split, pick.len() + n_before, n_before, ndone, secs_all);
        println!("sets: {} respect the kept rows{}; {} complete sets of an excluded type were dropped, and {} subtrees whose type was already excluded", total.leaves, if typecut { " and the type condition" } else { "" }, total.rej_type, total.rej_type_early);
        if complete {
            println!("completion search on the sets that pass the root test: {} refuted, {} SATISFIABLE, {} over the node limit; {} nodes", total.comp_unsat, total.comp_sat, total.comp_abort, total.comp_nodes);
        }
        if root.is_some() {
            println!("      {} pass the root test", total.root_ok);
        }
        println!("      {} final{}; check value {:016x}", total.finals, if resid.is_some() { " (root test and table subspaces)" } else { "" }, total.hash);
        if extra.is_some() {
            println!("      {} of the final sets respect the counted rows; check value {:016x}", total.finals_extra, total.hash_extra);
        }
        let ndone_now = per_all.iter().filter(|p| p.5).count();
        if sample > 0 && ndone_now > 0 {
            // every job has the same chance: scale by jobs / sample
            let ndone = ndone_now;
            let f = njobs_all as f64 / ndone as f64;
            let sn: f64 = per_all.iter().filter(|p| p.5).map(|p| p.1 as f64).sum();
            let sl: f64 = per_all.iter().filter(|p| p.5).map(|p| p.2 as f64).sum();
            let sf: f64 = per_all.iter().filter(|p| p.5).map(|p| p.3 as f64).sum();
            let ss: f64 = per_all.iter().filter(|p| p.5).map(|p| p.4).sum();
            let mut big: Vec<f64> = per_all.iter().filter(|p| p.5).map(|p| p.4).collect();
            big.sort_by(|a, b| b.partial_cmp(a).unwrap());
            println!("ESTIMATE for all {} jobs from {} finished sample jobs: nodes {:.3e}, sets {:.3e}, final {:.3e}, CPU {:.1} h; the largest sample job took {:.1} s, the 5 largest {:.0}% of the sample's time", njobs_all, ndone, f * sn, f * sl, f * sf, f * ss / 3600.0, big[0], 100.0 * big.iter().take(5).sum::<f64>() / ss.max(1e-9));
        }
        println!("depth: nodes | children tried | rejected by canonicity, count, look-ahead, case, several rows | mean active rows");
        for d in 0..=R22 {
            if total.nodes[d] > 0 {
                println!("  {:>2}: {:>11} | {:>12} | {:>10} {:>11} {:>11} {:>9} {:>11} | {:>9.0}", d, total.nodes[d], total.children[d], total.rej_canon[d], total.rej_count[d], total.rej_look[d], total.rej_k[d], total.rej_dual[d], total.act_sum[d] as f64 / total.nodes[d] as f64);
            }
        }
        if check_canon > 0 {
            println!("canonicity cross-checks against the definition: {} tests, every {}th checked, {} mismatches (must be 0)", total.canon_checks, check_canon, total.canon_mismatch);
        }
        if let Some(f) = out_file {
            sets.sort();
            let mut fo = std::io::BufWriter::new(fs::File::create(&f).unwrap());
            for s2 in sets.iter() {
                let line: Vec<String> = s2.iter().map(|x| x.to_string()).collect();
                writeln!(fo, "{}", line.join(" ")).unwrap();
            }
        }
        return;
    }
    if mode == "filter" {
        // SETS: candidate sets; keep those that satisfy every kept row and every table subspace of dimension >= 5
        let table = table_file.as_ref().expect("--table FILE");
        let sets_path = sets_file.as_ref().expect("a file of sets");
        let raw: Vec<Vec<u16>> = fs::read_to_string(sets_path).unwrap().lines().map(|l| l.split_whitespace().filter_map(|t| t.parse::<u16>().ok()).collect::<Vec<u16>>()).filter(|v: &Vec<u16>| !v.is_empty()).collect();
        let t0 = Instant::now();
        let (trows, tcap, tdim) = load_table(table, &md, 2);
        let mut by_dim = [0usize; 10];
        for &d in tdim.iter() {
            by_dim[d as usize] += 1;
        }
        eprintln!("table: {} subspaces of dimension 2..8 {:?}, {:.1} s", trows.len(), &by_dim[2..9], t0.elapsed().as_secs_f64());
        // how the table relates to the kept rows
        let mut kept_index: HashMap<Mask, u8> = HashMap::with_capacity(nrows * 2);
        for r in 0..nrows {
            kept_index.insert(md.rows[r], md.cap[r]);
        }
        let (mut same, mut kept_lower, mut kept_higher, mut absent) = ([0usize; 10], [0usize; 10], [0usize; 10], [0usize; 10]);
        for r in 0..trows.len() {
            let d = tdim[r] as usize;
            match kept_index.get(&trows[r]) {
                Some(&c) if c == tcap[r] => same[d] += 1,
                Some(&c) if c < tcap[r] => kept_lower[d] += 1,
                Some(_) => kept_higher[d] += 1,
                None => absent[d] += 1,
            }
        }
        println!("table subspaces against the kept rows, by dimension 2..8:");
        println!("  kept with the table's capacity {:?}", &same[2..9]);
        println!("  kept with a lower capacity     {:?}", &kept_lower[2..9]);
        println!("  kept with a higher capacity    {:?}", &kept_higher[2..9]);
        println!("  not kept                       {:?}", &absent[2..9]);
        let res: Vec<(u32, u32, u32)> = par_map(raw.len(), nthreads, |si| {
            let pos: Vec<u16> = raw[si].iter().map(|&x| md.idx_of[x as usize]).collect();
            let fm = mask_of(&pos);
            let mut bad_kept = 0u32;
            for r in 0..nrows {
                if m_and_pop(&md.rows[r], &fm) > md.cap[r] as u32 {
                    bad_kept += 1;
                }
            }
            let (mut bad_hi, mut bad_lo) = (0u32, 0u32);
            for r in 0..trows.len() {
                if m_and_pop(&trows[r], &fm) > tcap[r] as u32 {
                    if tdim[r] >= 5 {
                        bad_hi += 1;
                    } else {
                        bad_lo += 1;
                    }
                }
            }
            (bad_kept, bad_hi, bad_lo)
        });
        let n_kept_bad = res.iter().filter(|r| r.0 > 0).count();
        let n_hi_bad = res.iter().filter(|r| r.0 == 0 && r.1 > 0).count();
        let n_lo_only = res.iter().filter(|r| r.0 == 0 && r.1 == 0 && r.2 > 0).count();
        println!("sets {}: break a kept row {}; pass the kept rows but break a table subspace of dimension >= 5: {}; pass both but break a table subspace of dimension <= 4: {}; {:.1} s", raw.len(), n_kept_bad, n_hi_bad, n_lo_only, t0.elapsed().as_secs_f64());
        if let Some(f) = out_file {
            let mut fo = std::io::BufWriter::new(fs::File::create(&f).unwrap());
            let mut nkeep = 0;
            for (si, r) in res.iter().enumerate() {
                if r.0 == 0 && r.1 == 0 {
                    nkeep += 1;
                    let line: Vec<String> = raw[si].iter().map(|x| x.to_string()).collect();
                    writeln!(fo, "{}", line.join(" ")).unwrap();
                }
            }
            println!("kept {} sets in {}", nkeep, f);
        }
        return;
    }
    let _ = (&md.dim, std::io::stdout().flush());
    eprintln!("mode {} is not built yet", mode);
}
