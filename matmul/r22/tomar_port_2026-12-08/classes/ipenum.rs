// ipenum: orderly enumeration of the solutions of an occupation IP in the format of Tomar's lineenum
// (rank333-f2-kernel, generators/e1g/cpp/lineenum9qe.cc):
//
//   R <size> N <labels>
//   <the vector of each label>
//   C <k> <cap> <n> <label> ... <label>      a row: a set U of n labels that holds at most cap elements of a solution
//   G <count>                                 then one permutation of the labels per line
//
// A solution is a multiset of R labels with m(U) <= cap(U) for every row U.  Solutions are counted up to the group:
// one per orbit, the one whose sequence, sorted in the chosen order of the labels, is the smallest.
//
// The search is the one of ../admis/admis.rs: no LP and no independent-set bound; per level it keeps the pool of
// elements that can still be taken, the rows that can still bind with what is left of their capacity, and the group
// elements that can still make a completion non-canonical.  A multiset is handled as a set of copies of its labels:
// the copies of a label are neighbours in the order, and a copy can be taken only right after the copy before it.
//
// build: rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o ipenum     (add --cfg wide for more than 256 copies)
//
// usage: ipenum search IPFILE [--order FILE | --orbit-order a,b,..] [--split D] [--prefixes FRONTIERFILE]
//                [--job-range a,b] [--sample N --seed S] [--shuffle] [--job-stats FILE] [--out FILE]
//                [--check-canon N] [--time-limit SECONDS]
//                [--complete --E e1,e2,.. [--maxnodes N] [--hard-out FILE] [--schemes-out FILE]]
//        ipenum info IPFILE [--order ..]
// threads: IPENUM_THREADS (default 10)
//
// With --complete every solution goes to the completion kernel.  Its target is <3,3,3> with the first factor taken
// modulo E, the span of the --E matrices (--E 0 gives E = {0}: the tensor itself).  A solution that the kernel
// completes gives a scheme: a decomposition of that quotient whose first factors are the matrices of the solution.
// ipenum prints each scheme with two checks (report_scheme), on stderr and with --schemes-out also in a file.

use std::collections::HashMap;
use std::env;
use std::fs;
use std::io::Write;
use std::time::Instant;

// the completion kernel (../kernel/ckern.rs): with --complete every solution is refuted on the spot
#[allow(dead_code)]
mod ck {
    include!("ckern_lib.rs");
}

#[cfg(wide)]
const W: usize = 8;
#[cfg(not(wide))]
const W: usize = 4;
type Mask = [u64; W];
const NONE: u16 = u16::MAX;
static STOP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

// The schemes that the completion search finds.  In the runs of the point and the classes there must be none: a
// found scheme would be a decomposition of the quotient with R terms, and the class would not be raised.  How many
// were found, the file that --schemes-out names, and the most lines that report_scheme prints.
static SCHEMES_FOUND: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static SCHEME_FILE: std::sync::OnceLock<std::sync::Mutex<fs::File>> = std::sync::OnceLock::new();
const SCHEMES_PRINTED_MAX: u64 = 100;

// a 3x3 matrix over F2 as 9 characters: character 3r+s is entry (r, s), that is bit 3r+s of its code
fn bits9(v: u16) -> String {
    (0..9).map(|p| if (v >> p) & 1 == 1 { '1' } else { '0' }).collect()
}

// IsDecomp of Tomar's Lean files (lean/RootSound/Tensor.lean) taken modulo E, independent of the kernel and of its
// coordinates.  IsDecomp says: for all i, j, j', k, k', i',  sum_s a_s(i,j) b_s(j',k) c_s(k',i') = [j = j' and
// k = k' and i = i'] over F2, where entry (r, s) of a matrix is bit 3r+s of its code.  Modulo E the sum over i and
// j is weighted by a matrix P with <P, e> = 0 for every e in E, where <P, a> = sum_{i,j} P(i,j) a(i,j):
//   for every such P and all j', k, k', i':  sum_s <P, a_s> b_s(j',k) c_s(k',i') = [k = k'] P(i',j').
// This holds exactly when sum_s a_s x b_s x c_s and <3,3,3> differ by a tensor whose first factors lie in E.
// The matrices P are found by trying all 512.  With E = {0} every P counts; the 9 P with one entry give IsDecomp.
fn is_decomp_mod(terms: &[(u16, u16, u16)], e: &[u16]) -> bool {
    let ent = |m: u16, r: usize, s: usize| ((m >> (3 * r + s)) & 1) as u8;
    let dot = |p: u16, a: u16| ((p & a).count_ones() & 1) as u8;
    for p in 0..512u16 {
        if e.iter().any(|&v| dot(p, v) == 1) {
            continue;
        }
        for j2 in 0..3 {
            for k in 0..3 {
                for k2 in 0..3 {
                    for i2 in 0..3 {
                        let mut s = 0u8;
                        for &(a, b, c) in terms {
                            s ^= dot(p, a) & ent(b, j2, k) & ent(c, k2, i2);
                        }
                        let rhs = if k == k2 { ent(p, i2, j2) } else { 0 };
                        if s != rhs {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

// prints a scheme that the completion search found, on stderr and in the file of --schemes-out, at most
// SCHEMES_PRINTED_MAX of them: "SCHEME n LABEL terms R E e1,e2,.. kernel-check ok IsDecomp-mod-E-check ok: a:b:c
// a:b:c ..." with the factors in the form of bits9.  The first factors a are the matrices of the solution.
// kernel_ok is the kernel's own check of its decomposition, in its coordinates (Solver::sol_ok).
fn report_scheme(label: &str, terms: &[(u16, u16, u16)], e: &[u16], kernel_ok: bool) {
    let n = SCHEMES_FOUND.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
    if n > SCHEMES_PRINTED_MAX {
        return;
    }
    let es: Vec<String> = e.iter().map(|v| v.to_string()).collect();
    let mut line = format!("SCHEME {} {} terms {} E {} kernel-check {} IsDecomp-mod-E-check {}:", n, label, terms.len(), es.join(","),
                           if kernel_ok { "ok" } else { "FAILED" }, if is_decomp_mod(terms, e) { "ok" } else { "FAILED" });
    for &(a, b, c) in terms {
        line.push_str(&format!(" {}:{}:{}", bits9(a), bits9(b), bits9(c)));
    }
    eprintln!("{}", line);
    if let Some(f) = SCHEME_FILE.get() {
        let mut f = f.lock().unwrap();
        writeln!(f, "{}", line).unwrap();
    }
}

// the gate of is_decomp_mod, run before a search with --complete.  Laderman's scheme reduced mod 2 is the lists LA,
// LB, LC of Tomar's lean/R22B/Corollaries.lean (rank333-f2, Apache 2.0), where Lean proves laderman_isDecomp.  The
// check must accept the scheme with E = {0} and refuse it with one bit changed.  Without its term whose first factor
// is the matrix 1 (entry (0,0) alone) it must accept it modulo E = <1> and refuse it with E = {0} and with E = <2>.
fn gate_scheme_check() -> bool {
    const LA: [u16; 23] = [415, 9, 16, 25, 24, 1, 193, 65, 192, 247, 128, 388, 260, 4, 384, 52, 36, 48, 2, 32, 8, 64, 256];
    const LB: [u16; 23] = [16, 18, 379, 19, 3, 1, 37, 36, 5, 32, 253, 208, 144, 64, 192, 352, 288, 320, 8, 128, 4, 2, 256];
    const LC: [u16; 23] = [8, 18, 2, 26, 24, 351, 324, 260, 320, 64, 4, 44, 36, 239, 40, 194, 130, 192, 1, 16, 128, 32, 256];
    let lad: Vec<(u16, u16, u16)> = (0..23).map(|s| (LA[s], LB[s], LC[s])).collect();
    let mut changed = lad.clone();
    changed[0].1 ^= 1;
    let short: Vec<(u16, u16, u16)> = lad.iter().filter(|t| t.0 != 1).cloned().collect();
    is_decomp_mod(&lad, &[0]) && !is_decomp_mod(&changed, &[0]) && short.len() == 22 && is_decomp_mod(&short, &[1])
        && !is_decomp_mod(&short, &[0]) && !is_decomp_mod(&short, &[2])
}

#[inline(always)]
fn m_set(m: &mut Mask, i: usize) {
    m[i >> 6] |= 1u64 << (i & 63);
}
#[inline(always)]
fn m_get(m: &Mask, i: usize) -> bool {
    (m[i >> 6] >> (i & 63)) & 1 == 1
}
#[inline(always)]
fn m_and_pop(a: &Mask, b: &Mask) -> u32 {
    let mut s = 0;
    for k in 0..W {
        s += (a[k] & b[k]).count_ones();
    }
    s
}
#[inline(always)]
fn m_pop(a: &Mask) -> u32 {
    let mut s = 0;
    for k in 0..W {
        s += a[k].count_ones();
    }
    s
}

struct Model {
    r: usize,            // size of a solution
    nl: usize,           // labels in the file
    vecs: Vec<u32>,      // label -> its vector, as in the file
    ub: Vec<u8>,         // label -> how often it can occur
    orbit_of: Vec<usize>,
    orbits: Vec<Vec<usize>>,
    nx: usize,           // elements: the copies of the labels, in search order
    elab: Vec<u16>,      // element -> label
    first: Mask,         // the first copies
    next: Vec<u16>,      // element -> the next copy of its label, or NONE
    rows: Vec<Mask>,
    cap: Vec<u8>,
    rows_in_file: usize,
    ng: usize,           // group elements other than the identity, without repeats
    ng_file: usize,
    gperm: Vec<u16>,     // g * nx + element -> element
    gsuf: Vec<u16>,      // g * nx + element -> the smallest image of a later element (NONE if there is none)
    above: Vec<Mask>,    // above[u]: the elements after u
    pool0: Mask,
}

fn parse_ints<T: std::str::FromStr>(s: &str) -> Vec<T> {
    s.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<T>().ok()).collect()
}

fn load_model(path: &str, order_file: &Option<String>, orbit_order: &Option<Vec<usize>>) -> Model {
    let txt = fs::read_to_string(path).expect("cannot read the IP file");
    let mut it = txt.lines();
    let head: Vec<&str> = it.next().unwrap().split_whitespace().collect();
    assert!(head.len() == 4 && head[0] == "R" && head[2] == "N", "first line must be: R <size> N <labels>");
    let r: usize = head[1].parse().unwrap();
    let nl: usize = head[3].parse().unwrap();
    let vecs: Vec<u32> = parse_ints(it.next().unwrap());
    assert_eq!(vecs.len(), nl);
    let mut ub: Vec<i64> = vec![r as i64; nl];
    let mut raw_rows: Vec<(Vec<u16>, i64)> = Vec::new();
    let mut perms: Vec<Vec<u16>> = Vec::new();
    let mut ng_file = 0usize;
    while let Some(line) = it.next() {
        if line.starts_with("C ") {
            let v: Vec<i64> = parse_ints(&line[2..]);
            let (cap, n) = (v[1], v[2] as usize);
            assert_eq!(v.len(), 3 + n);
            if n == 1 {
                let l = v[3] as usize;
                ub[l] = ub[l].min(cap.max(0));
            } else {
                raw_rows.push((v[3..].iter().map(|&x| x as u16).collect(), cap));
            }
        } else if line.starts_with("G ") {
            ng_file = line[2..].trim().parse().unwrap();
            for _ in 0..ng_file {
                let p: Vec<u16> = parse_ints(it.next().unwrap());
                assert_eq!(p.len(), nl);
                perms.push(p);
            }
            break;
        } else if !line.trim().is_empty() {
            panic!("unknown line in the IP file: {}", &line[..line.len().min(40)]);
        }
    }
    let rows_in_file = raw_rows.len();
    // a row bounds each of its labels
    for (ls, cap) in raw_rows.iter() {
        assert!(*cap >= 0, "a row with a negative capacity: the IP has no solution");
        for &l in ls.iter() {
            ub[l as usize] = ub[l as usize].min(*cap);
        }
    }
    let ub: Vec<u8> = ub.iter().map(|&x| x.min(255) as u8).collect();
    // orbits of the labels
    let mut orbit_of = vec![usize::MAX; nl];
    let mut orbits: Vec<Vec<usize>> = Vec::new();
    for l in 0..nl {
        if orbit_of[l] == usize::MAX {
            let mut orb: Vec<usize> = perms.iter().map(|p| p[l] as usize).collect();
            orb.push(l);
            orb.sort_unstable();
            orb.dedup();
            for &x in orb.iter() {
                orbit_of[x] = orbits.len();
            }
            orbits.push(orb);
        }
    }
    for p in perms.iter() {
        for l in 0..nl {
            assert_eq!(ub[l], ub[p[l] as usize], "the group does not keep the bounds of the labels");
        }
    }
    // the order of the labels
    let order: Vec<usize> = if let Some(f) = order_file {
        let o: Vec<usize> = parse_ints(&fs::read_to_string(f).expect("cannot read the order file"));
        assert_eq!(o.len(), nl, "the order file must list every label");
        o
    } else if let Some(oo) = orbit_order {
        let mut o = Vec::new();
        let mut used = vec![false; orbits.len()];
        for &i in oo.iter() {
            assert!(i < orbits.len() && !used[i], "bad --orbit-order");
            used[i] = true;
            o.extend(orbits[i].iter().cloned());
        }
        for i in 0..orbits.len() {
            if !used[i] {
                o.extend(orbits[i].iter().cloned());
            }
        }
        o
    } else {
        (0..nl).collect()
    };
    {
        let mut seen = vec![false; nl];
        for &l in order.iter() {
            assert!(l < nl && !seen[l], "the order is not a permutation of the labels");
            seen[l] = true;
        }
    }
    // elements: the copies of the labels, in search order
    let mut elab: Vec<u16> = Vec::new();
    let mut first: Mask = [0; W];
    let mut next: Vec<u16> = Vec::new();
    let mut elem_of: Vec<usize> = vec![usize::MAX; nl]; // label -> its first copy
    for &l in order.iter() {
        for c in 0..ub[l] as usize {
            let e = elab.len();
            assert!(e < 64 * W, "more than {} copies: build with --cfg wide", 64 * W);
            if c == 0 {
                elem_of[l] = e;
                m_set(&mut first, e);
            }
            elab.push(l as u16);
            next.push(if c + 1 < ub[l] as usize { (e + 1) as u16 } else { NONE });
        }
    }
    let nx = elab.len();
    // rows over the elements; a row that can never bind is left out
    let mut rows: Vec<Mask> = Vec::with_capacity(raw_rows.len());
    let mut cap: Vec<u8> = Vec::with_capacity(raw_rows.len());
    for (ls, c) in raw_rows.iter() {
        let mut m: Mask = [0; W];
        let mut tot = 0i64;
        for &l in ls.iter() {
            let l = l as usize;
            for k in 0..ub[l] as usize {
                m_set(&mut m, elem_of[l] + k);
                tot += 1;
            }
        }
        if tot <= *c || *c >= r as i64 {
            continue;
        }
        rows.push(m);
        cap.push(*c as u8);
    }
    // the group on the elements, without the identity and without repeats
    let mut seen: HashMap<Vec<u16>, ()> = HashMap::new();
    let mut gperm: Vec<u16> = Vec::new();
    let mut ng = 0usize;
    for p in perms.iter() {
        let mut q: Vec<u16> = vec![0; nx];
        let mut ident = true;
        for e in 0..nx {
            let l = elab[e] as usize;
            let k = e - elem_of[l];
            let img = elem_of[p[l] as usize] + k;
            q[e] = img as u16;
            if img != e {
                ident = false;
            }
        }
        if ident || seen.contains_key(&q) {
            continue;
        }
        seen.insert(q.clone(), ());
        gperm.extend(q);
        ng += 1;
    }
    let mut gsuf: Vec<u16> = vec![NONE; ng * nx];
    for g in 0..ng {
        let mut best = NONE;
        for e in (0..nx).rev() {
            gsuf[g * nx + e] = best;
            best = best.min(gperm[g * nx + e]);
        }
    }
    let mut above: Vec<Mask> = Vec::with_capacity(nx);
    for u in 0..nx {
        let mut m: Mask = [0; W];
        for x in u + 1..nx {
            m_set(&mut m, x);
        }
        above.push(m);
    }
    let mut pool0: Mask = [0; W];
    for e in 0..nx {
        m_set(&mut pool0, e);
    }
    Model { r, nl, vecs, ub, orbit_of, orbits, nx, elab, first, next, rows, cap, rows_in_file, ng, ng_file, gperm, gsuf, above, pool0 }
}

// the smallest element of the symmetric difference of g(F) and F, and whether it lies in g(F)
#[inline]
fn first_diff(md: &Model, g: usize, set: &[u16], fm: &Mask) -> Option<(usize, bool)> {
    let mut gm: Mask = [0; W];
    let base = g * md.nx;
    for &x in set.iter() {
        m_set(&mut gm, md.gperm[base + x as usize] as usize);
    }
    for k in 0..W {
        let d = gm[k] ^ fm[k];
        if d != 0 {
            let b = d.trailing_zeros() as usize;
            return Some((64 * k + b, (gm[k] >> b) & 1 == 1));
        }
    }
    None
}

// the definition: no group element gives a smaller set
fn canonical_brute(md: &Model, set: &[u16]) -> bool {
    let mut fm: Mask = [0; W];
    for &x in set.iter() {
        m_set(&mut fm, x as usize);
    }
    for g in 0..md.ng {
        if let Some((_, true)) = first_diff(md, g, set, &fm) {
            return false;
        }
    }
    true
}

const MAXR: usize = 64;

#[derive(Clone)]
struct Stats {
    nodes: [u64; MAXR + 1],
    children: [u64; MAXR + 1],
    rej_canon: [u64; MAXR + 1],
    rej_count: [u64; MAXR + 1],
    rej_look: [u64; MAXR + 1],
    rej_dual: [u64; MAXR + 1],
    act_sum: [u64; MAXR + 1],
    live_sum: [u64; MAXR + 1],
    leaves: u64,
    hash: u64,
    canon_checks: u64,
    canon_mismatch: u64,
    comp_unsat: u64,
    comp_sat: u64,
    comp_abort: u64,
    comp_nodes: u64,
    comp_le1: u64,
}

impl Stats {
    fn new() -> Stats {
        Stats { nodes: [0; MAXR + 1], children: [0; MAXR + 1], rej_canon: [0; MAXR + 1], rej_count: [0; MAXR + 1], rej_look: [0; MAXR + 1], rej_dual: [0; MAXR + 1], act_sum: [0; MAXR + 1], live_sum: [0; MAXR + 1], leaves: 0, hash: 0, canon_checks: 0, canon_mismatch: 0, comp_unsat: 0, comp_sat: 0, comp_abort: 0, comp_nodes: 0, comp_le1: 0 }
    }
    fn add(&mut self, o: &Stats) {
        for d in 0..=MAXR {
            self.nodes[d] = self.nodes[d].wrapping_add(o.nodes[d]);
            self.children[d] += o.children[d];
            self.rej_canon[d] += o.rej_canon[d];
            self.rej_count[d] += o.rej_count[d];
            self.rej_look[d] += o.rej_look[d];
            self.rej_dual[d] += o.rej_dual[d];
            self.act_sum[d] = self.act_sum[d].wrapping_add(o.act_sum[d]);
            self.live_sum[d] = self.live_sum[d].wrapping_add(o.live_sum[d]);
        }
        self.leaves += o.leaves;
        self.hash = self.hash.wrapping_add(o.hash);
        self.canon_checks += o.canon_checks;
        self.canon_mismatch += o.canon_mismatch;
        self.comp_unsat += o.comp_unsat;
        self.comp_sat += o.comp_sat;
        self.comp_abort += o.comp_abort;
        self.comp_nodes += o.comp_nodes;
        self.comp_le1 += o.comp_le1;
    }
    fn total_nodes(&self) -> u64 {
        let mut s = 0u64;
        for d in 0..=MAXR {
            s = s.wrapping_add(self.nodes[d]);
        }
        s
    }
}

struct Search<'a> {
    md: &'a Model,
    set: Vec<u16>,
    fm: Mask,
    act: Vec<Vec<(u32, u8)>>,   // per depth: rows that can still bind, with what is left of their capacity
    live: Vec<Vec<(u32, u16)>>, // per depth: group elements that can still make a completion non-canonical
    forb: Vec<Vec<Mask>>,       // per depth, per candidate: what taking it forbids
    pool_at: Vec<Mask>,         // per depth: the pool of the node on the current path
    st: Stats,
    out: Vec<Vec<u32>>,
    keep_sets: bool,
    check_canon: u64,
    split: usize,               // collect the nodes of this depth instead of searching below them (0: search all)
    jobs: Vec<Vec<u16>>,
    tick: u64,
    deadline: Option<(Instant, f64)>,
    out_every: u64,             // keep one solution in this many
    ckr: Option<ck::Solver<'a>>, // the kernel: every solution is given to the completion search
    lt: Option<&'a Vec<u16>>,    // matrix -> its coset in the coordinates of the kernel's target
    inst: Vec<u16>,
    hard: Vec<Vec<u32>>,        // solutions that the completion search did not refute: over the node limit, or completed
    dual: bool,                 // the greedy bound over several rows
    sav: Vec<u8>,               // scratch: what each row of the child saves
    ord: Vec<u32>,              // scratch: the rows of the child by saving, largest first
    ev: Vec<u16>,               // the matrices of --E, which span E: for the check of a found scheme
    cur_job: usize,             // the job being searched, for the line of a found scheme (usize::MAX: the top)
}

impl<'a> Search<'a> {
    fn new(md: &'a Model) -> Search<'a> {
        let r = md.r;
        let mut act: Vec<Vec<(u32, u8)>> = (0..=r).map(|_| Vec::new()).collect();
        act[0] = (0..md.rows.len()).map(|i| (i as u32, md.cap[i])).collect();
        let mut live: Vec<Vec<(u32, u16)>> = (0..=r).map(|_| Vec::new()).collect();
        live[0] = (0..md.ng).map(|g| (g as u32, NONE)).collect();
        let forb: Vec<Vec<Mask>> = (0..=r).map(|_| vec![[0u64; W]; md.nx]).collect();
        let mut pool_at = vec![[0u64; W]; r + 2];
        pool_at[0] = md.pool0;
        Search { md, set: Vec::new(), fm: [0; W], act, live, forb, pool_at, st: Stats::new(), out: Vec::new(), keep_sets: false, check_canon: 0, split: 0, jobs: Vec::new(), tick: 0, deadline: None, out_every: 1, ckr: None, lt: None, inst: Vec::new(), hard: Vec::new(), dual: false, sav: Vec::new(), ord: Vec::new(), ev: Vec::new(), cur_job: usize::MAX }
    }

    // is F0 + u canonical, given the live list of F0?  fills the live list of the child.
    // An entry (g, c): c is the smallest element of the symmetric difference of g(F0) and F0 (it lies in F0),
    // or NONE when g(F0) = F0.  An entry is dropped when no later element can have an image at or below c.
    fn canon_child(&mut self, d: usize, u: usize) -> bool {
        let md = self.md;
        let nx = md.nx;
        let (lo, hi) = self.live.split_at_mut(d + 1);
        let live_in = &lo[d];
        let live_out = &mut hi[0];
        live_out.clear();
        let mut have_new = false;
        let mut s2: Vec<u16> = Vec::new();
        let mut m2: Mask = self.fm;
        for &(g, c) in live_in.iter() {
            let gi = g as usize * nx + u;
            let gu = md.gperm[gi] as usize;
            if c == NONE {
                if gu < u {
                    return false;
                } else if gu == u {
                    live_out.push((g, NONE));
                } else if md.gsuf[gi] as usize <= u {
                    live_out.push((g, u as u16));
                }
            } else {
                let c = c as usize;
                if gu < c {
                    return false;
                }
                if gu == c {
                    if !have_new {
                        s2 = self.set.clone();
                        s2.push(u as u16);
                        m_set(&mut m2, u);
                        have_new = true;
                    }
                    match first_diff(md, g as usize, &s2, &m2) {
                        None => live_out.push((g, NONE)),
                        Some((m, in_image)) => {
                            if in_image {
                                return false;
                            }
                            if md.gsuf[gi] as usize <= m {
                                live_out.push((g, m as u16));
                            }
                        }
                    }
                } else if md.gsuf[gi] as usize <= c {
                    live_out.push((g, c as u16));
                }
            }
        }
        true
    }

    fn leaf(&mut self) {
        self.st.leaves += 1;
        let md = self.md;
        let mut h: u64 = 0xcbf29ce484222325;
        for &x in self.set.iter() {
            h = (h ^ md.vecs[md.elab[x as usize] as usize] as u64).wrapping_mul(0x100000001b3);
        }
        self.st.hash = self.st.hash.wrapping_add(h);
        let mut is_hard = false;
        if let (Some(sv), Some(lt)) = (self.ckr.as_mut(), self.lt) {
            self.inst.clear();
            for &x in self.set.iter() {
                self.inst.push(lt[(md.vecs[md.elab[x as usize] as usize] & 511) as usize]);
            }
            if sv.load(&self.inst) {
                sv.dfs(0);
            }
            self.st.comp_nodes += sv.nodes;
            if sv.nodes <= 1 {
                self.st.comp_le1 += 1;
            }
            if sv.found {
                self.st.comp_sat += 1;
                is_hard = true;
                // a decomposition of the target with the first factors of this solution: print it and check it twice
                // (report_scheme).  The kernel keeps the terms in the order of its instance, which is that of the set.
                let terms: Vec<(u16, u16, u16)> = self.set.iter().zip(sv.sol.iter())
                    .map(|(&x, &(_, b, c))| ((md.vecs[md.elab[x as usize] as usize] & 511) as u16, b, c)).collect();
                let label = if self.cur_job == usize::MAX { "top".to_string() } else { format!("job {}", self.cur_job) };
                report_scheme(&label, &terms, &self.ev, sv.sol_ok());
            } else if sv.aborted {
                self.st.comp_abort += 1;
                is_hard = true;
            } else {
                self.st.comp_unsat += 1;
            }
        }
        if is_hard {
            self.hard.push(self.set.iter().map(|&x| md.vecs[md.elab[x as usize] as usize]).collect());
        }
        if self.keep_sets && self.st.leaves % self.out_every == 0 {
            self.out.push(self.set.iter().map(|&x| md.vecs[md.elab[x as usize] as usize]).collect());
        }
    }

    fn dfs(&mut self, d: usize) {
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
        let md = self.md;
        let r = md.r;
        if d == r {
            self.leaf();
            return;
        }
        self.st.act_sum[d] += self.act[d].len() as u64;
        self.st.live_sum[d] += self.live[d].len() as u64;
        if self.split > 0 && d == self.split {
            self.jobs.push(self.set.clone());
            return;
        }
        let pool = self.pool_at[d];
        let need2 = (r - d - 1) as u32; // elements still needed after this child
        // what can be taken now: a first copy from the pool, or the next copy of the element taken last
        let mut cand: Mask = [0; W];
        for k in 0..W {
            cand[k] = pool[k] & md.first[k];
        }
        if let Some(&last) = self.set.last() {
            let nxt = md.next[last as usize];
            if nxt != NONE && m_get(&pool, nxt as usize) {
                m_set(&mut cand, nxt as usize);
            }
        }
        // what each candidate would forbid: the rows with one place left that hold it
        if need2 > 0 {
            for w in 0..W {
                let mut bits = cand[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    self.forb[d][64 * w + b] = [0; W];
                }
            }
            for &(ri, res) in self.act[d].iter() {
                if res == 1 {
                    let row = &md.rows[ri as usize];
                    for w in 0..W {
                        let mut bits = row[w] & cand[w];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let f = &mut self.forb[d][64 * w + b];
                            for k in 0..W {
                                f[k] |= row[k];
                            }
                        }
                    }
                }
            }
        }
        for w in 0..W {
            let mut bits = cand[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let u = 64 * w + b;
                self.st.children[d] += 1;
                let uw = u >> 6;
                let ubit = 1u64 << (u & 63);
                let mut cu: Mask = [0; W];
                let mut cnt = 0u32;
                if need2 > 0 {
                    let f = self.forb[d][u];
                    for k in 0..W {
                        cu[k] = pool[k] & md.above[u][k] & !f[k];
                    }
                    cnt = m_pop(&cu);
                    if cnt < need2 {
                        self.st.rej_count[d] += 1;
                        continue;
                    }
                }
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
                    for &(ri, res) in act_in.iter() {
                        let row = &md.rows[ri as usize];
                        let has = (row[uw] & ubit != 0) as u8;
                        let res2 = res - has;
                        // a full row took its elements out of the pool; a row with room for all that comes cannot bind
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
                        act_out.push((ri, res2));
                        if dual {
                            self.sav.push((inc - res2 as u32) as u8);
                        }
                    }
                    if dead {
                        self.st.rej_look[d] += 1;
                        continue;
                    }
                    if dual && !act_out.is_empty() {
                        // a bound from several rows: at most (sum of what is left in the chosen rows) + (pool outside
                        // them) elements can still come.  Rows are taken greedily, the largest saving first, each
                        // for what it saves beyond the elements already covered.
                        let slack = cnt - need2;
                        let n = act_out.len();
                        let mut count = [0u32; 256];
                        for &sv in self.sav.iter() {
                            count[sv as usize] += 1;
                        }
                        let mut start = [0u32; 257];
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
                            let (ri, res2) = act_out[i as usize];
                            let row = &md.rows[ri as usize];
                            let inc = m_and_pop(row, &free);
                            if inc > res2 as u32 {
                                gain += inc - res2 as u32;
                                if gain > slack {
                                    dead = true;
                                    break;
                                }
                                for k in 0..W {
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
                self.fm[uw] |= ubit;
                self.pool_at[d + 1] = cu;
                self.dfs(d + 1);
                self.fm[uw] &= !ubit;
                self.set.pop();
            }
        }
    }

    // rebuild the state of a prefix (a job), then search below it.  The levels this prefix shares with the one
    // before it on this thread are kept.  Returns false when the prefix is not a node of this search.
    fn run_job(&mut self, prefix: &[u16], strict: bool) -> bool {
        let md = self.md;
        let r = md.r;
        let mut lcp = 0usize;
        while lcp < prefix.len() && lcp < self.set.len() && self.set[lcp] == prefix[lcp] {
            lcp += 1;
        }
        self.set.truncate(lcp);
        self.fm = [0; W];
        for &x in self.set.iter() {
            m_set(&mut self.fm, x as usize);
        }
        for d in lcp..prefix.len() {
            let u = prefix[d] as usize;
            let pool = self.pool_at[d];
            let legal = m_get(&pool, u) && (m_get(&md.first, u) || (d > 0 && md.next[prefix[d - 1] as usize] as usize == u));
            if !legal || !self.canon_child(d, u) {
                assert!(!strict, "a job prefix is not a node of this search");
                self.set.clear();
                self.fm = [0; W];
                return false;
            }
            let uw = u >> 6;
            let ubit = 1u64 << (u & 63);
            let mut forb: Mask = [0; W];
            for &(ri, res) in self.act[d].iter() {
                if res == 1 && md.rows[ri as usize][uw] & ubit != 0 {
                    for k in 0..W {
                        forb[k] |= md.rows[ri as usize][k];
                    }
                }
            }
            let mut cu: Mask = [0; W];
            for k in 0..W {
                cu[k] = pool[k] & md.above[u][k] & !forb[k];
            }
            let need2 = (r - d - 1) as u32;
            let (lo, hi) = self.act.split_at_mut(d + 1);
            let act_in = &lo[d];
            let act_out = &mut hi[0];
            act_out.clear();
            for &(ri, res) in act_in.iter() {
                let row = &md.rows[ri as usize];
                let has = (row[uw] & ubit != 0) as u8;
                let res2 = res - has;
                if res2 == 0 || res2 as u32 >= need2 {
                    continue;
                }
                let inc = m_and_pop(row, &cu);
                if inc <= res2 as u32 {
                    continue;
                }
                act_out.push((ri, res2));
            }
            self.set.push(prefix[d]);
            m_set(&mut self.fm, u);
            self.pool_at[d + 1] = cu;
        }
        let d0 = prefix.len();
        self.split = 0;
        self.dfs(d0);
        true
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: ipenum search|info IPFILE [options]   (see the head of the source)");
        std::process::exit(1);
    }
    let mode = args[1].as_str();
    let ipfile = args[2].clone();
    let nthreads: usize = env::var("IPENUM_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(10);
    let mut order_file: Option<String> = None;
    let mut orbit_order: Option<Vec<usize>> = None;
    let mut split = 0usize;
    let mut prefix_file: Option<String> = None;
    let mut job_range: (usize, usize) = (0, usize::MAX);
    let mut sample = 0usize;
    let mut seed = 1u64;
    let mut shuffle = false;
    let mut dual = false;
    let mut out_every = 1u64;
    let mut e_list: Option<Vec<u16>> = None;
    let mut complete = false;
    let mut maxnodes = u64::MAX;
    let mut job_file: Option<String> = None;
    let mut out_file: Option<String> = None;
    let mut hard_file: Option<String> = None;
    let mut schemes_out: Option<String> = None;
    let mut check_canon = 0u64;
    let mut time_limit = 0.0f64;
    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--order" => { i += 1; order_file = Some(args[i].clone()); }
            "--orbit-order" => { i += 1; orbit_order = Some(parse_ints(&args[i])); }
            "--split" => { i += 1; split = args[i].parse().unwrap(); }
            "--prefixes" => { i += 1; prefix_file = Some(args[i].clone()); }
            "--job-range" => { i += 1; let v: Vec<usize> = parse_ints(&args[i]); job_range = (v[0], v[1]); }
            "--sample" => { i += 1; sample = args[i].parse().unwrap(); }
            "--seed" => { i += 1; seed = args[i].parse().unwrap(); }
            "--shuffle" => shuffle = true,
            "--dual" => dual = true,
            "--out-every" => { i += 1; out_every = args[i].parse().unwrap(); }
            "--E" => { i += 1; e_list = Some(parse_ints(&args[i])); }
            "--complete" => complete = true,
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            "--job-stats" => { i += 1; job_file = Some(args[i].clone()); }
            "--out" => { i += 1; out_file = Some(args[i].clone()); }
            "--hard-out" => { i += 1; hard_file = Some(args[i].clone()); }
            "--schemes-out" => { i += 1; schemes_out = Some(args[i].clone()); }
            "--check-canon" => { i += 1; check_canon = args[i].parse().unwrap(); }
            "--time-limit" => { i += 1; time_limit = args[i].parse().unwrap(); }
            x => panic!("unknown option {}", x),
        }
        i += 1;
    }
    if let Some(p) = schemes_out.as_ref() {
        let f = fs::OpenOptions::new().create(true).append(true).open(p).unwrap();
        let _ = SCHEME_FILE.set(std::sync::Mutex::new(f));
    }
    let ev_all: Vec<u16> = e_list.clone().unwrap_or_default();
    let t_load = Instant::now();
    let md = load_model(&ipfile, &order_file, &orbit_order);
    eprintln!("model: R {}, {} labels, {} elements, {} of {} rows can bind, {} of {} group elements act (identity and repeats left out); loaded in {:.1} s", md.r, md.nl, md.nx, md.rows.len(), md.rows_in_file, md.ng, md.ng_file, t_load.elapsed().as_secs_f64());
    {
        let mut pos_of_label = vec![usize::MAX; md.nl];
        for e in (0..md.nx).rev() {
            pos_of_label[md.elab[e] as usize] = e;
        }
        for (i, orb) in md.orbits.iter().enumerate() {
            let ubs: Vec<u8> = { let mut v: Vec<u8> = orb.iter().map(|&l| md.ub[l]).collect(); v.sort_unstable(); v.dedup(); v };
            let ps: Vec<usize> = orb.iter().map(|&l| pos_of_label[l]).filter(|&p| p != usize::MAX).collect();
            eprintln!("  orbit {}: {} labels, bound {:?}, elements {}..{}, first vectors {:?}", i, orb.len(), ubs, ps.iter().min().map(|x| x.to_string()).unwrap_or("-".into()), ps.iter().max().map(|x| (x + ubs[0] as usize - 1).to_string()).unwrap_or("-".into()), orb.iter().take(4).map(|&l| md.vecs[l]).collect::<Vec<u32>>());
        }
        let _ = &md.orbit_of;
    }
    if mode == "info" {
        return;
    }
    assert!(mode == "search", "unknown mode");
    assert!(md.r <= MAXR);
    // --complete: the target of the completion search is the quotient of <3,3,3> by E (as in ckern --E)
    let ck_tb = ck::Tables::new();
    let mut lt: Vec<u16> = (0..512u16).collect();
    let ck_t = {
        let mut tt = vec![0u8; 729];
        let e = e_list.clone().unwrap_or_default();
        let mut basis: Vec<(usize, u16)> = Vec::new();
        for &v0 in e.iter() {
            let mut v = v0;
            for pb in basis.iter() {
                if (v >> pb.0) & 1 == 1 {
                    v ^= pb.1;
                }
            }
            if v != 0 {
                let p = (15 - v.leading_zeros()) as usize;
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
                    let (x, y, z) = (3 * i3 + j, 3 * j + k, 3 * k + i3);
                    let lx = lt[1 << x];
                    for xp in 0..9 {
                        if (lx >> xp) & 1 == 1 {
                            tt[xp * 81 + y * 9 + z] ^= 1;
                        }
                    }
                }
            }
        }
        ck::Target::new(tt, 1 << comp.len(), true, &ck_tb)
    };
    if complete {
        assert!(e_list.is_some(), "--complete needs --E, the basis of the subspace");
        if !gate_scheme_check() {
            eprintln!("the check of found schemes (is_decomp_mod) fails its gate on Laderman's scheme");
            std::process::exit(1);
        }
        eprintln!("gate of the check of found schemes (is_decomp_mod on Laderman's scheme, 5 cases): ok");
    }
    let t0 = Instant::now();
    // the jobs: prefixes from a frontier file of lineenum ("index v1,v2,.."), or the nodes of depth --split
    let mut all_jobs: Vec<Vec<u16>> = Vec::new();
    let mut job_names: Vec<usize> = Vec::new();
    let mut top_hard: Vec<Vec<u32>> = Vec::new();
    let mut total = Stats::new();
    let mut sets: Vec<Vec<u32>> = Vec::new();
    let strict = prefix_file.is_none();
    if let Some(pf) = &prefix_file {
        let mut first_of_vec: HashMap<u32, usize> = HashMap::new();
        for e in (0..md.nx).rev() {
            first_of_vec.insert(md.vecs[md.elab[e] as usize], e);
        }
        for line in fs::read_to_string(pf).expect("cannot read the prefix file").lines() {
            let mut it = line.split_whitespace();
            let (Some(ix), Some(vs)) = (it.next(), it.next()) else { continue };
            let vals: Vec<u32> = parse_ints(vs);
            let mut used: HashMap<u32, usize> = HashMap::new();
            let mut pre: Vec<u16> = Vec::new();
            let mut bad = false;
            for v in vals.iter() {
                match first_of_vec.get(v) {
                    Some(&e0) => {
                        let k = used.entry(*v).or_insert(0);
                        pre.push((e0 + *k) as u16);
                        *k += 1;
                    }
                    None => bad = true,
                }
            }
            pre.sort_unstable();
            if bad {
                pre.clear();
                pre.push(NONE);
            }
            all_jobs.push(pre);
            job_names.push(ix.parse().unwrap());
        }
    } else {
        let mut top = Search::new(&md);
        top.check_canon = check_canon;
        top.dual = dual;
        top.out_every = out_every;
        top.ev = ev_all.clone();
        if complete {
            let mut sv = ck::Solver::new(&ck_t, &ck_tb);
            sv.maxnodes = maxnodes;
            top.ckr = Some(sv);
            top.lt = Some(&lt);
        }
        top.split = split;
        top.keep_sets = out_file.is_some();
        top.dfs(0);
        top_hard = std::mem::take(&mut top.hard);
        all_jobs = std::mem::take(&mut top.jobs);
        job_names = (0..all_jobs.len()).collect();
        // the job roots are counted again when their jobs run
        if split > 0 {
            top.st.nodes[split] = 0;
            top.st.act_sum[split] = 0;
            top.st.live_sum[split] = 0;
        }
        total.add(&top.st);
        sets = std::mem::take(&mut top.out);
    }
    let njobs_all = all_jobs.len();
    let mut pick: Vec<usize> = (0..njobs_all).filter(|&j| j >= job_range.0 && j <= job_range.1).collect();
    let in_range = pick.len();
    if sample > 0 && sample < pick.len() {
        let n = pick.len();
        let mut x: u64 = seed.wrapping_mul(0x9E3779B97F4A7C15) | 1;
        for i in (1..n).rev() {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let j = (x % (i as u64 + 1)) as usize;
            pick.swap(i, j);
        }
        pick.truncate(sample);
        if !shuffle {
            pick.sort_unstable();
        }
    }
    // jobs finished in an earlier run (lines "index name nodes leaves hash seconds 1" of the job log) are not run again
    let mut done_before: HashMap<usize, (u64, u64, u64, f64)> = HashMap::new();
    let mut comp_before: HashMap<usize, (u64, u64, u64, u64)> = HashMap::new();
    if let Some(jf) = &job_file {
        if let Ok(txt) = fs::read_to_string(jf) {
            for line in txt.lines() {
                let a: Vec<&str> = line.split_whitespace().collect();
                if a.len() >= 7 && a[6] == "1" {
                    done_before.insert(a[0].parse().unwrap(), (a[2].parse().unwrap(), a[3].parse().unwrap(), u64::from_str_radix(a[4], 16).unwrap(), a[5].parse().unwrap()));
                    if a.len() >= 11 {
                        comp_before.insert(a[0].parse().unwrap(), (a[7].parse().unwrap(), a[8].parse().unwrap(), a[9].parse().unwrap(), a[10].parse().unwrap()));
                    }
                }
            }
        }
    }
    let (mut b_nodes, mut b_leaves, mut b_hash, mut b_secs, mut n_before) = (0u64, 0u64, 0u64, 0f64, 0usize);
    for j in pick.iter() {
        if let Some(v) = done_before.get(j) {
            b_nodes += v.0;
            b_leaves += v.1;
            b_hash = b_hash.wrapping_add(v.2);
            b_secs += v.3;
            n_before += 1;
        }
    }
    let (mut bc_unsat, mut bc_sat, mut bc_abort, mut bc_nodes) = (0u64, 0u64, 0u64, 0u64);
    for j in pick.iter() {
        if done_before.contains_key(j) {
            if let Some(v) = comp_before.get(j) {
                bc_unsat += v.0;
                bc_sat += v.1;
                bc_abort += v.2;
                bc_nodes += v.3;
            }
        }
    }
    pick.retain(|j| !done_before.contains_key(j));
    eprintln!("top: {} jobs, {} in the range, {} to run, {} finished before; {:.1} s", njobs_all, in_range, pick.len(), n_before, t0.elapsed().as_secs_f64());
    let job_log: Option<std::sync::Mutex<fs::File>> = job_file.as_ref().map(|jf| std::sync::Mutex::new(fs::OpenOptions::new().create(true).append(true).open(jf).unwrap()));
    // the solutions that the completion search did not refute, one a line; a job's are written before its line in the job log,
    // so a job that counts as finished has them here (a job that is run again writes them again: the file can hold duplicates)
    let hard_log: Option<std::sync::Mutex<fs::File>> = hard_file.as_ref().map(|hf| std::sync::Mutex::new(fs::OpenOptions::new().create(true).append(true).open(hf).unwrap()));
    if let Some(hl) = &hard_log {
        let mut f = hl.lock().unwrap();
        for h in top_hard.iter() {
            let line: Vec<String> = h.iter().map(|x| x.to_string()).collect();
            writeln!(f, "{}", line.join(",")).unwrap();
        }
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let keep = out_file.is_some();
    // per job: index, nodes, leaves, seconds on its thread, finished
    let results: Vec<(Stats, Vec<Vec<u32>>, Vec<(usize, u64, u64, f64, bool)>, usize)> = {
        let mut res = Vec::new();
        std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for _ in 0..nthreads.max(1) {
                let (mdr, jr, pr, nr, logr, namer) = (&md, &all_jobs, &pick, &next, &job_log, &job_names);
                let hardr = &hard_log;
                let (cktr, cktbr, ltr) = (&ck_t, &ck_tb, &lt);
                let evr = &ev_all;
                hs.push(sc.spawn(move || {
                    let mut s = Search::new(mdr);
                    s.check_canon = check_canon;
                    s.dual = dual;
                    s.out_every = out_every;
                    s.ev = evr.clone();
                    if complete {
                        let mut sv = ck::Solver::new(cktr, cktbr);
                        sv.maxnodes = maxnodes;
                        s.ckr = Some(sv);
                        s.lt = Some(ltr);
                    }
                    s.keep_sets = keep;
                    if time_limit > 0.0 {
                        s.deadline = Some((t0, time_limit));
                    }
                    let mut per: Vec<(usize, u64, u64, f64, bool)> = Vec::new();
                    let mut not_nodes = 0usize;
                    loop {
                        let j = nr.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if j >= pr.len() || STOP.load(std::sync::atomic::Ordering::Relaxed) {
                            break;
                        }
                        let tj = Instant::now();
                        let (n0, l0, h0) = (s.st.total_nodes(), s.st.leaves, s.st.hash);
                        let (cu0, cs0, ca0, cn0) = (s.st.comp_unsat, s.st.comp_sat, s.st.comp_abort, s.st.comp_nodes);
                        let pre = &jr[pr[j]];
                        s.cur_job = pr[j];
                        let is_node = if pre.len() == 1 && pre[0] == NONE { false } else { s.run_job(pre, strict) };
                        if !is_node {
                            not_nodes += 1;
                        }
                        let done = !STOP.load(std::sync::atomic::Ordering::Relaxed);
                        let rec = (pr[j], s.st.total_nodes().wrapping_sub(n0), s.st.leaves - l0, tj.elapsed().as_secs_f64(), done);
                        if done && !s.hard.is_empty() {
                            if let Some(hl) = hardr {
                                let mut f = hl.lock().unwrap();
                                for h in s.hard.iter() {
                                    let line: Vec<String> = h.iter().map(|x| x.to_string()).collect();
                                    writeln!(f, "{}", line.join(",")).unwrap();
                                }
                                f.flush().unwrap();
                            }
                        }
                        s.hard.clear();
                        if let Some(lg) = logr {
                            let mut f = lg.lock().unwrap();
                            // index name nodes solutions check seconds done | completions: refuted, satisfiable, over the limit, nodes
                            writeln!(f, "{} {} {} {} {:016x} {:.3} {} {} {} {} {}", rec.0, namer[rec.0], rec.1, rec.2, s.st.hash.wrapping_sub(h0), rec.3, done as u8, s.st.comp_unsat - cu0, s.st.comp_sat - cs0, s.st.comp_abort - ca0, s.st.comp_nodes - cn0).unwrap();
                        }
                        per.push(rec);
                    }
                    (s.st, s.out, per, not_nodes)
                }));
            }
            for h in hs {
                res.push(h.join().unwrap());
            }
        });
        res
    };
    let mut per_all: Vec<(usize, u64, u64, f64, bool)> = Vec::new();
    let mut not_nodes = 0usize;
    for (st, out, per, nn) in results {
        total.add(&st);
        sets.extend(out);
        per_all.extend(per);
        not_nodes += nn;
    }
    per_all.sort_by_key(|p| p.0);
    let el = t0.elapsed().as_secs_f64();
    let nn_now = total.total_nodes();
    let ndone_now = per_all.iter().filter(|p| p.4).count();
    let secs_now: f64 = per_all.iter().map(|p| p.3).sum();
    if STOP.load(std::sync::atomic::Ordering::Relaxed) {
        println!("INCOMPLETE: stopped at the time limit of {} s; the counts below are partial", time_limit);
    }
    println!("search: {} nodes and {} solutions in this run, {:.1} s wall on {} threads", nn_now, total.leaves, el, nthreads);
    println!("jobs: {} in all, {} taken ({} finished in an earlier run), {} finished now; seconds on their threads {:.1}", njobs_all, per_all.len() + n_before, n_before, ndone_now, secs_now + b_secs);
    if not_nodes > 0 {
        println!("      {} prefixes are not nodes of this search (another order or stronger tests): no solutions below them here", not_nodes);
    }
    println!("TOTAL with earlier runs: nodes {}, solutions {}, check value {:016x}", nn_now + b_nodes, total.leaves + b_leaves, total.hash.wrapping_add(b_hash));
    if complete {
        println!("completion search on every solution (with earlier runs): {} refuted, {} SATISFIABLE, {} over the node limit; {} nodes; {} of this run with at most one node", total.comp_unsat + bc_unsat, total.comp_sat + bc_sat, total.comp_abort + bc_abort, total.comp_nodes + bc_nodes, total.comp_le1);
    }
    if sample > 0 && ndone_now > 0 {
        let f = in_range as f64 / ndone_now as f64;
        let sn: f64 = per_all.iter().filter(|p| p.4).map(|p| p.1 as f64).sum();
        let sl: f64 = per_all.iter().filter(|p| p.4).map(|p| p.2 as f64).sum();
        let ss: f64 = per_all.iter().filter(|p| p.4).map(|p| p.3).sum();
        println!("ESTIMATE for the {} jobs of the range from {} finished sample jobs: nodes {:.3e}, solutions {:.3e}, CPU {:.1} h", in_range, ndone_now, f * sn, f * sl, f * ss / 3600.0);
    }
    println!("depth: nodes | children tried | rejected by count, canonicity, look-ahead, several rows | mean rows that can bind | mean live group elements");
    for d in 0..=md.r {
        if total.nodes[d] > 0 {
            println!("  {:>2}: {:>12} | {:>13} | {:>12} {:>12} {:>12} {:>12} | {:>9.0} | {:>6.0}", d, total.nodes[d], total.children[d], total.rej_count[d], total.rej_canon[d], total.rej_look[d], total.rej_dual[d], total.act_sum[d] as f64 / total.nodes[d] as f64, total.live_sum[d] as f64 / total.nodes[d] as f64);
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
            writeln!(fo, "{}", line.join(",")).unwrap();
        }
    }
}
