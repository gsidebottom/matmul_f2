// rowcls: the class of each row of a capacity table, with a group element that maps the row onto the class's
// representative.
//
// Wang sorted the subspaces of the 3x3 matrices over F2 into 496 classes under the group G of the maps a -> P a Q
// and a -> P a^T Q (order 56,448).  class_table.tsv (decode_class_table.py) gives a representative K_c of each
// class, the bound of Rudich and Rousseau and Tomar's bound.  A row of a capacity table is a subspace U with a
// capacity.  Its capacity is valid when a bound of its class is: for that, the verified ladder
// (../verus_ckern/src/ladder.rs, stage R3 of PLAN_reduction.md) needs the class c of U and a group element g with
// g(U) = K_c.  This program finds them.  It is not verified: the ladder checks every witness.
//
//   rowcls kept CLASS_TABLE KEPT OUT [--threads N]
//       the rows of the kept table of the search at rank 22: "dim cap v1 v2 ...", the nonzero matrices of U
//   rowcls ip CLASS_TABLE IP E OUT [--threads N]
//       the rows of an IP file (Tomar's format; E as "v1,v2,..."): the space of a row is E with the cosets of the
//       labels of the row
//   rowcls points CLASS_TABLE OUT
//       the 511 points: line v (from 1) is "class tr P Q" for the subspace {0, v}
//   rowcls closure CLASS_TABLE KEPT KEPT_WIT OUT
//       the closure classes: the classes with kept rows whose capacity is below 22 minus the table's bound.  For
//       each, OUT gets "K class capacity n", then n lines "class tr P Q m v1 .. vm": the subspaces of dimension 2
//       and more that lie inside the representative and are not all of it, each with its class and a group
//       element (stage R4 proves the capacity from them, for distinct first factors)
//   rowcls mono CLASS_TABLE OUT
//       for each raised class c: a class c2 of larger dimension whose bound in the table is at least that of c,
//       and g with g(K_c) inside K_c2 (the least dimension, then the least number); OUT gets "c c2 tr P Q".
//       A class that Tomar raised by monotonicity has such a line; a class raised by its IP may have one too.
// OUT gets one line a row: "class tr P Q": g is a -> P a Q (tr 0) or a -> P a^T Q (tr 1); P and Q are 9-bit
// numbers, bit 3 i + j for the entry (i, j).  The summary on standard output compares the capacities with the
// bounds of the class table.
//
// The search for g: take an element u of U of the rank r that gives the fewest candidates.  g sends u to an
// element k of K_c of rank r, so g = h_k s h_u^-1 with h_x a fixed group element that sends the base matrix of
// rank r to x, and s in the stabilizer of the base matrix (1,152, 192 or 336 elements for r = 1, 2, 3).  The
// program tries each class with the dimension and the rank counts of U, each k and each s.
//
// build: rustc --edition 2021 -O -C target-cpu=native rowcls.rs -o rowcls_bin
use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::io::Write;
use std::time::Instant;

type Mask = [u64; 8];

#[inline]
fn m_set(m: &mut Mask, i: usize) {
    m[i >> 6] |= 1u64 << (i & 63);
}
#[inline]
fn m_get(m: &Mask, i: usize) -> bool {
    (m[i >> 6] >> (i & 63)) & 1 == 1
}

fn mget(m: u16, i: usize, j: usize) -> bool {
    (m >> (3 * i + j)) & 1 == 1
}
fn mmul_slow(a: u16, b: u16) -> u16 {
    let mut c = 0u16;
    for i in 0..3 {
        for j in 0..3 {
            let mut s = false;
            for k in 0..3 {
                s ^= mget(a, i, k) && mget(b, k, j);
            }
            if s {
                c |= 1 << (3 * i + j);
            }
        }
    }
    c
}
fn mtr(a: u16) -> u16 {
    let mut c = 0u16;
    for i in 0..3 {
        for j in 0..3 {
            if mget(a, i, j) {
                c |= 1 << (3 * j + i);
            }
        }
    }
    c
}
fn rank3(x: u16) -> usize {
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
    bas.len()
}

// a group element: a -> P a Q, or a -> P a^T Q with tr
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct G {
    tr: bool,
    p: u16,
    q: u16,
}

struct Cls {
    dim: usize,
    lb: i32,
    rr: i32,
    raised: bool,
    mask: Mask,
    // for each rank r: the distinct sets h_k^-1(K_c) over the elements k of K_c of rank r, and a k for each
    pulled: [Vec<Mask>; 4],
    pulled_k: [Vec<u16>; 4],
}

struct Ctx {
    mul: Vec<u16>,          // mul[a * 512 + b] = a b
    tr: Vec<u16>,           // the transpose
    inv: Vec<u16>,          // the inverse of an invertible matrix, else 0
    rank: Vec<u8>,
    stab: [Vec<G>; 4],      // the stabilizer of the base matrix of rank r
    stab_tab: [Vec<Vec<u16>>; 4],
    to_g: Vec<G>,           // to_g[x]: sends the base matrix of rank(x) to x
    from_g: Vec<G>,         // its inverse
    from_tab: Vec<Vec<u16>>,
    cls: Vec<Cls>,
    elems: Vec<Vec<u16>>,   // the nonzero elements of each representative
    all_g: Vec<G>,          // the 56,448 group elements
    by_key: HashMap<(usize, usize, usize, usize), Vec<usize>>,
}

impl Ctx {
    fn mm(&self, a: u16, b: u16) -> u16 {
        self.mul[(a as usize) * 512 + b as usize]
    }
    fn act(&self, g: G, v: u16) -> u16 {
        let x = if g.tr { self.tr[v as usize] } else { v };
        self.mm(self.mm(g.p, x), g.q)
    }
    fn table(&self, g: G) -> Vec<u16> {
        (0..512u16).map(|v| self.act(g, v)).collect()
    }
    // g1 after g2
    fn compose(&self, g1: G, g2: G) -> G {
        if !g1.tr {
            G { tr: g2.tr, p: self.mm(g1.p, g2.p), q: self.mm(g2.q, g1.q) }
        } else {
            G { tr: !g2.tr, p: self.mm(g1.p, self.tr[g2.q as usize]), q: self.mm(self.tr[g2.p as usize], g1.q) }
        }
    }
    fn inverse(&self, g: G) -> G {
        let pi = self.inv[g.p as usize];
        let qi = self.inv[g.q as usize];
        if !g.tr {
            G { tr: false, p: pi, q: qi }
        } else {
            G { tr: true, p: self.tr[qi as usize], q: self.tr[pi as usize] }
        }
    }
}

fn parse_ints<T: std::str::FromStr>(s: &str) -> Vec<T> {
    s.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<T>().ok()).collect()
}

fn build_ctx(class_table: &str) -> Ctx {
    let mut mul = vec![0u16; 512 * 512];
    for a in 0..512u16 {
        for b in 0..512u16 {
            mul[(a as usize) * 512 + b as usize] = mmul_slow(a, b);
        }
    }
    let tr: Vec<u16> = (0..512u16).map(mtr).collect();
    let rank: Vec<u8> = (0..512u16).map(|v| rank3(v) as u8).collect();
    let id = 0b100_010_001u16;
    let mut inv = vec![0u16; 512];
    let mut gl: Vec<u16> = Vec::new();
    for a in 0..512u16 {
        if rank[a as usize] == 3 {
            gl.push(a);
            for b in 0..512u16 {
                if mul[(a as usize) * 512 + b as usize] == id {
                    inv[a as usize] = b;
                    break;
                }
            }
        }
    }
    assert_eq!(gl.len(), 168);
    let mut ctx = Ctx {
        mul,
        tr,
        inv,
        rank,
        stab: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
        stab_tab: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
        to_g: vec![G { tr: false, p: 0, q: 0 }; 512],
        from_g: vec![G { tr: false, p: 0, q: 0 }; 512],
        from_tab: vec![Vec::new(); 512],
        cls: Vec::new(),
        elems: Vec::new(),
        all_g: Vec::new(),
        by_key: HashMap::new(),
    };
    // the base matrices: the least matrix of each rank
    let mut base = [0u16; 4];
    for r in 1..=3 {
        base[r] = (1..512u16).find(|&v| ctx.rank[v as usize] as usize == r).unwrap();
    }
    let mut seen = vec![false; 512];
    for t in [false, true] {
        for &p in gl.iter() {
            for &q in gl.iter() {
                let g = G { tr: t, p, q };
                ctx.all_g.push(g);
                for r in 1..=3 {
                    let x = ctx.act(g, base[r]);
                    if x == base[r] {
                        ctx.stab[r].push(g);
                    }
                    if !seen[x as usize] {
                        seen[x as usize] = true;
                        ctx.to_g[x as usize] = g;
                    }
                }
            }
        }
    }
    assert!((1..512).all(|v| seen[v]));
    assert_eq!((ctx.stab[1].len(), ctx.stab[2].len(), ctx.stab[3].len()), (1152, 192, 336));
    for r in 1..=3 {
        ctx.stab_tab[r] = ctx.stab[r].iter().map(|&g| ctx.table(g)).collect();
    }
    for x in 1..512usize {
        let gi = ctx.inverse(ctx.to_g[x]);
        ctx.from_g[x] = gi;
        ctx.from_tab[x] = ctx.table(gi);
        assert_eq!(ctx.from_tab[x][x], base[ctx.rank[x] as usize]);
    }
    // the classes
    let txt = fs::read_to_string(class_table).expect("cannot read the class table");
    for line in txt.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let a: Vec<&str> = line.split('\t').collect();
        let c: usize = a[0].parse().unwrap();
        assert_eq!(c, ctx.cls.len());
        let dim: usize = a[1].parse().unwrap();
        let fs_: Vec<u16> = parse_ints(a[6]);
        let elems: Vec<u16> = (1..512u16).filter(|&w| fs_.iter().all(|&f| (w & f).count_ones() % 2 == 0)).collect();
        assert_eq!(elems.len() + 1, 1usize << dim);
        let mut mask: Mask = [0; 8];
        m_set(&mut mask, 0);
        let mut nr = [0usize; 4];
        for &v in elems.iter() {
            m_set(&mut mask, v as usize);
            nr[ctx.rank[v as usize] as usize] += 1;
        }
        let mut pulled: [Vec<Mask>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        let mut pulled_k: [Vec<u16>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        let mut have: HashSet<(usize, Mask)> = HashSet::new();
        for &k in elems.iter() {
            let r = ctx.rank[k as usize] as usize;
            let ft = &ctx.from_tab[k as usize];
            let mut m: Mask = [0; 8];
            m_set(&mut m, 0);
            for &v in elems.iter() {
                m_set(&mut m, ft[v as usize] as usize);
            }
            if have.insert((r, m)) {
                pulled[r].push(m);
                pulled_k[r].push(k);
            }
        }
        ctx.by_key.entry((dim, nr[1], nr[2], nr[3])).or_default().push(c);
        ctx.elems.push(elems.clone());
        ctx.cls.push(Cls { dim, lb: a[3].parse().unwrap(), rr: a[4].parse().unwrap(), raised: a[5] == "raised", mask, pulled, pulled_k });
    }
    assert_eq!(ctx.cls.len(), 496);
    ctx
}

// the class of the subspace with the nonzero elements u, and g with g(u) = the representative
fn find(ctx: &Ctx, u: &[u16]) -> Option<(usize, G)> {
    let dim = (u.len() + 1).trailing_zeros() as usize;
    if u.len() + 1 != 1usize << dim {
        return None;
    }
    let mut nr = [0usize; 4];
    for &v in u.iter() {
        nr[ctx.rank[v as usize] as usize] += 1;
    }
    let cands = ctx.by_key.get(&(dim, nr[1], nr[2], nr[3]))?;
    let mut r = 0;
    let mut best = usize::MAX;
    for rr in 1..=3 {
        if nr[rr] > 0 && nr[rr] * ctx.stab[rr].len() < best {
            best = nr[rr] * ctx.stab[rr].len();
            r = rr;
        }
    }
    if r == 0 {
        // the zero subspace
        return if cands.len() == 1 { Some((cands[0], G { tr: false, p: 0b100_010_001, q: 0b100_010_001 })) } else { None };
    }
    let u1 = *u.iter().find(|&&v| ctx.rank[v as usize] as usize == r).unwrap();
    let ft = &ctx.from_tab[u1 as usize];
    let w: Vec<u16> = u.iter().map(|&v| ft[v as usize]).collect();
    for &c in cands.iter() {
        let cl = &ctx.cls[c];
        for (mi, m) in cl.pulled[r].iter().enumerate() {
            for (si, st) in ctx.stab_tab[r].iter().enumerate() {
                if w.iter().all(|&x| m_get(m, st[x as usize] as usize)) {
                    let k = cl.pulled_k[r][mi];
                    let g = ctx.compose(ctx.to_g[k as usize], ctx.compose(ctx.stab[r][si], ctx.from_g[u1 as usize]));
                    // check it from the definition
                    assert!(u.iter().all(|&v| m_get(&cl.mask, ctx.act(g, v) as usize)), "a wrong group element");
                    return Some((c, g));
                }
            }
        }
    }
    None
}

fn par_find(ctx: &Ctx, rows: &[Vec<u16>], threads: usize) -> Vec<Option<(usize, G)>> {
    let n = rows.len();
    let mut out: Vec<Option<(usize, G)>> = vec![None; n];
    let chunk = (n + threads - 1) / threads.max(1);
    if chunk == 0 {
        return out;
    }
    std::thread::scope(|sc| {
        for (oc, rc) in out.chunks_mut(chunk).zip(rows.chunks(chunk)) {
            sc.spawn(move || {
                for (o, r) in oc.iter_mut().zip(rc.iter()) {
                    *o = find(ctx, r);
                }
            });
        }
    });
    out
}

fn write_out(path: &str, res: &[Option<(usize, G)>]) {
    let mut s = String::with_capacity(res.len() * 16);
    for r in res.iter() {
        match r {
            Some((c, g)) => s.push_str(&format!("{} {} {} {}\n", c, g.tr as u8, g.p, g.q)),
            None => s.push_str("-1 0 0 0\n"),
        }
    }
    fs::File::create(path).expect("cannot write the output").write_all(s.as_bytes()).unwrap();
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut threads = 1usize;
    let mut pos: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--threads" {
            i += 1;
            threads = args[i].parse().expect("bad --threads");
        } else {
            pos.push(args[i].clone());
        }
        i += 1;
    }
    if pos.len() < 3 || (pos[0] != "mono" && pos[0] != "points" && pos.len() < 4) {
        eprintln!("usage: rowcls kept CLASS_TABLE KEPT OUT [--threads N] | rowcls ip CLASS_TABLE IP E OUT [--threads N] | rowcls points CLASS_TABLE OUT | rowcls closure CLASS_TABLE KEPT KEPT_WIT OUT | rowcls mono CLASS_TABLE OUT");
        std::process::exit(2);
    }
    let t0 = Instant::now();
    let ctx = build_ctx(&pos[1]);
    eprintln!("tables: {:.2} s", t0.elapsed().as_secs_f64());
    match pos[0].as_str() {
        "kept" => {
            let data = fs::read_to_string(&pos[2]).expect("cannot read the kept file");
            let mut rows: Vec<Vec<u16>> = Vec::new();
            let mut caps: Vec<i32> = Vec::new();
            for line in data.lines() {
                let v: Vec<u32> = parse_ints(line);
                if v.len() < 3 {
                    continue;
                }
                assert_eq!(v.len(), 2 + (1usize << v[0]) - 1, "a row whose length does not match its dimension");
                caps.push(v[1] as i32);
                rows.push(v[2..].iter().map(|&x| x as u16).collect());
            }
            eprintln!("kept: {} rows read, {:.1} s", rows.len(), t0.elapsed().as_secs_f64());
            let t1 = Instant::now();
            let res = par_find(&ctx, &rows, threads);
            let secs = t1.elapsed().as_secs_f64();
            write_out(&pos[3], &res);
            let missing = res.iter().filter(|r| r.is_none()).count();
            // by class: the rows and their capacities
            let mut by: HashMap<usize, HashMap<i32, usize>> = HashMap::new();
            for (r, &cap) in res.iter().zip(caps.iter()) {
                if let Some((c, _)) = r {
                    *by.entry(*c).or_default().entry(cap).or_insert(0) += 1;
                }
            }
            let mut cl: Vec<usize> = by.keys().cloned().collect();
            cl.sort_unstable();
            let (mut n_rr, mut n_raised, mut n_low, mut n_high) = (0usize, 0usize, 0usize, 0usize);
            let mut odd: Vec<String> = Vec::new();
            for &c in cl.iter() {
                for (&cap, &n) in by[&c].iter() {
                    let need = 22 - cap;
                    let k = &ctx.cls[c];
                    if need <= k.rr {
                        n_rr += n;
                    } else if need <= k.lb {
                        n_raised += n;
                    } else {
                        n_high += n;
                        odd.push(format!("class {} (dim {}, RR {}, table {}): {} rows with capacity {} need the bound {}", c, k.dim, k.rr, k.lb, n, cap, need));
                    }
                    if need < k.lb {
                        n_low += n;
                    }
                }
            }
            println!(
                "kept: {} rows, {} classes, {} without a class; search {:.1} s on {} threads",
                rows.len(), cl.len(), missing, secs, threads
            );
            println!(
                "bound 22 - capacity: at most RR's bound for {} rows; above RR's and at most the table's (a raise) for {}; above the table's bound for {}; below the table's bound for {}",
                n_rr, n_raised, n_high, n_low
            );
            odd.sort();
            for o in odd.iter() {
                println!("  {}", o);
            }
        }
        "ip" => {
            if pos.len() < 5 {
                eprintln!("usage: rowcls ip CLASS_TABLE IP E OUT [--threads N]");
                std::process::exit(2);
            }
            let txt = fs::read_to_string(&pos[2]).expect("cannot read the IP file");
            let mut it = txt.lines();
            let head: Vec<&str> = it.next().unwrap().split_whitespace().collect();
            assert!(head.len() == 4 && head[0] == "R" && head[2] == "N");
            let r: i32 = head[1].parse().unwrap();
            let nl: usize = head[3].parse().unwrap();
            let vecs: Vec<u16> = parse_ints(it.next().unwrap());
            assert_eq!(vecs.len(), nl);
            let e: Vec<u16> = parse_ints(&pos[3]);
            let mut espan: Vec<u16> = vec![0];
            for &b in e.iter() {
                if !espan.contains(&b) {
                    let cur = espan.clone();
                    for v in cur {
                        espan.push(v ^ b);
                    }
                }
            }
            let mut rows: Vec<Vec<u16>> = Vec::new();
            let mut caps: Vec<i32> = Vec::new();
            let mut dims: Vec<usize> = Vec::new();
            for line in it {
                if line.starts_with("C ") {
                    let v: Vec<i64> = parse_ints(&line[2..]);
                    let n = v[2] as usize;
                    assert_eq!(v.len(), 3 + n);
                    let mut m: Mask = [0; 8];
                    for &x in espan.iter() {
                        m_set(&mut m, x as usize);
                    }
                    for &l in v[3..].iter() {
                        for &x in espan.iter() {
                            m_set(&mut m, (vecs[l as usize] ^ x) as usize);
                        }
                    }
                    rows.push((1..512u16).filter(|&x| m_get(&m, x as usize)).collect());
                    caps.push(v[1] as i32);
                    dims.push(v[0] as usize);
                } else if line.starts_with("G ") {
                    break;
                }
            }
            let t1 = Instant::now();
            let res = par_find(&ctx, &rows, threads);
            let secs = t1.elapsed().as_secs_f64();
            write_out(&pos[4], &res);
            let missing = res.iter().filter(|x| x.is_none()).count();
            let (mut n_triv, mut n_rr, mut n_raised, mut n_high, mut n_dim) = (0usize, 0usize, 0usize, 0usize, 0usize);
            let mut deps: HashMap<usize, usize> = HashMap::new();
            let mut odd: Vec<String> = Vec::new();
            for (j, x) in res.iter().enumerate() {
                if let Some((c, _)) = x {
                    let k = &ctx.cls[*c];
                    if k.dim != dims[j] {
                        n_dim += 1;
                    }
                    let need = r - caps[j];
                    if need <= 0 {
                        n_triv += 1;
                    } else if need <= k.rr {
                        n_rr += 1;
                    } else if need <= k.lb {
                        n_raised += 1;
                        *deps.entry(*c).or_insert(0) += 1;
                    } else {
                        n_high += 1;
                        if odd.len() < 10 {
                            odd.push(format!("row {}: class {} (RR {}, table {}), capacity {}, needs the bound {}", j, c, k.rr, k.lb, caps[j], need));
                        }
                    }
                }
            }
            let mut dl: Vec<String> = deps.iter().map(|(c, n)| format!("{}:{}({})", c, ctx.cls[*c].lb, n)).collect();
            dl.sort();
            println!(
                "ip: R {} labels {} E dim {} rows {}; {} without a class, {} with another dimension than the file gives; search {:.2} s on {} threads",
                r, nl, espan.len().trailing_zeros(), rows.len(), missing, n_dim, secs, threads
            );
            println!(
                "bound R - capacity: at most 0 for {} rows; at most RR's bound for {}; above RR's and at most the table's for {} (classes raised:bound(rows) {}); above the table's bound for {}",
                n_triv, n_rr, n_raised, dl.join(" "), n_high
            );
            for o in odd.iter() {
                println!("  {}", o);
            }
            let _ = ctx.cls.iter().filter(|k| k.raised).count();
        }
        "points" => {
            let res: Vec<Option<(usize, G)>> = (1..512u16).map(|v| find(&ctx, &[v])).collect();
            write_out(&pos[2], &res);
            let mut by: HashMap<usize, usize> = HashMap::new();
            for r in res.iter() {
                if let Some((c, _)) = r {
                    *by.entry(*c).or_insert(0) += 1;
                }
            }
            let mut bl: Vec<(usize, usize)> = by.into_iter().collect();
            bl.sort();
            println!("points: 511 points; (class, points) {:?}; without a class {}", bl, res.iter().filter(|r| r.is_none()).count());
        }
        "closure" => {
            if pos.len() < 5 {
                eprintln!("usage: rowcls closure CLASS_TABLE KEPT KEPT_WIT OUT");
                std::process::exit(2);
            }
            // the classes of the kept rows whose capacity is below 22 - the table's bound
            let mut ck: HashMap<usize, i32> = HashMap::new();
            let kept = fs::read_to_string(&pos[2]).expect("cannot read the kept file");
            let wit = fs::read_to_string(&pos[3]).expect("cannot read the witness file of the kept table");
            for (line, wl) in kept.lines().zip(wit.lines()) {
                let mut it = line.split_whitespace();
                let _d = it.next();
                let cap: i32 = it.next().unwrap().parse().unwrap();
                let c: i64 = wl.split_whitespace().next().unwrap().parse().unwrap();
                if c >= 0 && 22 - cap > ctx.cls[c as usize].lb {
                    let e = ck.entry(c as usize).or_insert(cap);
                    assert_eq!(*e, cap, "two capacities in one closure class");
                }
            }
            let mut cl: Vec<usize> = ck.keys().cloned().collect();
            cl.sort_unstable();
            let mut out = String::new();
            for &c in cl.iter() {
                let el = &ctx.elems[c];
                // the subspaces inside: grow from the lines
                let mut seen: HashSet<Mask> = HashSet::new();
                let mut level: Vec<Vec<u16>> = Vec::new();
                for (i, &x) in el.iter().enumerate() {
                    for &y in el[i + 1..].iter() {
                        let mut l = vec![x, y, x ^ y];
                        l.sort_unstable();
                        let mut m: Mask = [0; 8];
                        for &v in l.iter() {
                            m_set(&mut m, v as usize);
                        }
                        if seen.insert(m) {
                            level.push(l);
                        }
                    }
                }
                let mut subs: Vec<Vec<u16>> = Vec::new();
                while !level.is_empty() && level[0].len() < el.len() {
                    subs.extend(level.iter().cloned());
                    let mut next: Vec<Vec<u16>> = Vec::new();
                    for u in level.iter() {
                        for &x in el.iter() {
                            if !u.contains(&x) {
                                let mut l: Vec<u16> = u.clone();
                                l.push(x);
                                l.extend(u.iter().map(|&v| v ^ x));
                                l.sort_unstable();
                                let mut m: Mask = [0; 8];
                                for &v in l.iter() {
                                    m_set(&mut m, v as usize);
                                }
                                if seen.insert(m) {
                                    next.push(l);
                                }
                            }
                        }
                    }
                    level = next;
                }
                out.push_str(&format!("K {} {} {}\n", c, ck[&c], subs.len()));
                for u in subs.iter() {
                    let (c2, g) = find(&ctx, u).expect("a subspace without a class");
                    let vs: Vec<String> = u.iter().map(|v| v.to_string()).collect();
                    out.push_str(&format!("{} {} {} {} {} {}\n", c2, g.tr as u8, g.p, g.q, u.len(), vs.join(" ")));
                }
                println!("closure class {} (dimension {}, table bound {}): capacity {}, {} subspaces inside", c, ctx.cls[c].dim, ctx.cls[c].lb, ck[&c], subs.len());
            }
            fs::write(&pos[4], out).expect("cannot write the output");
        }
        "mono" => {
            let mut order: Vec<usize> = (0..ctx.cls.len()).collect();
            order.sort_by_key(|&c| (ctx.cls[c].dim, c));
            let mut out = String::new();
            let mut n = 0usize;
            for c in 0..ctx.cls.len() {
                if !ctx.cls[c].raised {
                    continue;
                }
                let u = &ctx.elems[c];
                'search: for &c2 in order.iter() {
                    let k2 = &ctx.cls[c2];
                    if k2.dim <= ctx.cls[c].dim || k2.lb < ctx.cls[c].lb {
                        continue;
                    }
                    for &g in ctx.all_g.iter() {
                        if u.iter().all(|&v| m_get(&k2.mask, ctx.act(g, v) as usize)) {
                            out.push_str(&format!("{} {} {} {} {}\n", c, c2, g.tr as u8, g.p, g.q));
                            n += 1;
                            break 'search;
                        }
                    }
                }
            }
            fs::write(&pos[2], out).expect("cannot write the output");
            println!("mono: {} of the {} raised classes lie in a class of larger dimension with at least their bound", n, ctx.cls.iter().filter(|k| k.raised).count());
        }
        _ => {
            eprintln!("unknown mode");
            std::process::exit(2);
        }
    }
}
