// prefix_root: an experiment on the leaves of a plane raise.  For each leaf (its first factors in the order of the
// search) it finds the smallest depth d at which the first d factors alone already refute every leaf below them by the
// rules of the root step (leafroot.rs): a functional X whose kernel row has slack 0 after d factors is tight at every
// leaf below, one with slack 1 is tight or has slack 1 there, so their rules of Lemma 6.1 of Tomar's <3,3,4> paper hold
// for the placed terms at every leaf below; a placed term with no candidate pair (b, c) under them refutes the node.
// (With u_X replaced by its upper bound R - #(placed terms in the kernel of X), the test at d = R is the root test on
// every term.)  Prints the histogram of this depth, by the verdict of the root step.
// usage: prefix_root SEEDED_TSV CLASS TARGET LEAVES THREADS
// build: rustc --edition 2021 -O -C target-cpu=native exp/prefix_root.rs -o exp/prefix_root
#![allow(dead_code)]

const NB: usize = 12; // second factors: 3 x 4 matrices, bit y = 4j + k
const NC: usize = 12; // third factors: 4 x 3 matrices, bit z = 3k + i

#[derive(Clone, Copy, Default)]
struct Info { rk: u32, cb: [u16; 16], cc: [u16; 16], ncb: usize, rker: [u16; 16], nrk: usize, lker: [u16; 16], nlk: usize }

fn rank_rows(m: &[u16]) -> u32 {
    let mut bas = [0u16; 16]; let mut rk = 0;
    for &r in m { let mut v = r; while v != 0 { let h = 15 - v.leading_zeros() as usize; if bas[h] == 0 { bas[h] = v; rk += 1; break; } v ^= bas[h]; } }
    rk
}

// tsolve334 computeInfo for the residual T(X) (rows y, bits z) and its transpose (rows z, bits y)
fn info(res: &[u16; NB], rest: &[u16; NC]) -> Info {
    let mut i = Info::default();
    let (mut bv, mut bc) = ([0u16; 16], [0u16; 16]);
    let mut rk = 0;
    for z in 0..NC {
        let (mut a, mut k) = (rest[z], 1u16 << z);
        loop {
            if a == 0 { i.rker[i.nrk] = k; i.nrk += 1; break; }
            let h = 15 - a.leading_zeros() as usize;
            if bv[h] == 0 { bv[h] = a; bc[h] = k; rk += 1; break; }
            a ^= bv[h]; k ^= bc[h];
        }
    }
    i.rk = rk;
    for h in (0..16).rev() { if bv[h] != 0 { i.cb[i.ncb] = bv[h]; i.cc[i.ncb] = bc[h]; i.ncb += 1; } }
    let (mut lv, mut lc) = ([0u16; 16], [0u16; 16]);
    for y in 0..NB {
        let (mut a, mut k) = (res[y], 1u16 << y);
        loop {
            if a == 0 { i.lker[i.nlk] = k; i.nlk += 1; break; }
            let h = 15 - a.leading_zeros() as usize;
            if lv[h] == 0 { lv[h] = a; lc[h] = k; break; }
            a ^= lv[h]; k ^= lc[h];
        }
    }
    i
}

fn in_col(i: &Info, b: u16) -> Option<u16> {
    let (mut a, mut x) = (b, 0u16);
    for k in 0..i.ncb { let h = 15 - i.cb[k].leading_zeros(); if (a >> h) & 1 == 1 { a ^= i.cb[k]; x ^= i.cc[k]; } }
    if a == 0 { Some(x) } else { None }
}

#[derive(Clone, Copy)]
struct Sys { m: [u16; 16], r: [u8; 16], bad: bool, n: usize }
impl Sys {
    fn new(n: usize) -> Sys { Sys { m: [0; 16], r: [0; 16], bad: false, n } }
    fn add(&mut self, mask: u16, rhs: u8) {
        if self.bad { return; }
        let (mut mask, mut rhs) = (mask, rhs);
        while mask != 0 { let h = 15 - mask.leading_zeros() as usize; if self.m[h] == 0 { self.m[h] = mask; self.r[h] = rhs; return; } mask ^= self.m[h]; rhs ^= self.r[h]; }
        if rhs != 0 { self.bad = true; }
    }
    fn rank(&self) -> usize { (0..self.n).filter(|&h| self.m[h] != 0).count() }
    // the solutions, in tsolve334's order
    fn solutions(&self, out: &mut Vec<u16>) {
        out.clear(); if self.bad { return; }
        let fr: Vec<usize> = (0..self.n).filter(|&h| self.m[h] == 0).collect();
        for s in 0u32..(1 << fr.len()) {
            let mut c = 0u16; for (i, &f) in fr.iter().enumerate() { if (s >> i) & 1 == 1 { c |= 1 << f; } }
            for h in 0..self.n { if self.m[h] != 0 { let v = self.r[h] ^ ((self.m[h] & c & ((1u16 << h).wrapping_sub(1))).count_ones() & 1) as u8; if v != 0 { c |= 1 << h; } } }
            out.push(c);
        }
    }
}

struct Class { tx: Vec<[u16; NB]>, txt: Vec<[u16; NC]>, rank: Vec<u32>, inf: Vec<Info>, xlt: usize, orbit_min: Vec<bool>, usesym: bool }

fn mul_b(b: u16, s: &[u16; 4]) -> u16 {
    let mut r = 0u16;
    for j in 0..3 { let row = (b >> (4 * j)) & 15; let mut o = 0u16; for k in 0..4 { if (row >> k) & 1 == 1 { o ^= s[k]; } } r |= o << (4 * j); }
    r
}

fn setup(target: &str) -> Class {
    let mut tt = vec![[[0u8; 16]; 16]; 16];
    let mut mx = 0;
    for ln in target.lines() {
        let v: Vec<usize> = ln.split_whitespace().map(|x| x.parse().unwrap()).collect();
        if v.len() == 3 { tt[v[0]][v[1]][v[2]] ^= 1; mx = mx.max(v[0]); }
    }
    let xlt = 1usize << (mx + 1);
    let na = 9;
    let mut tx = vec![[0u16; NB]; 1 << na]; let mut txt = vec![[0u16; NC]; 1 << na];
    for x in 1..(1usize << na) {
        for y in 0..NB { let mut row = 0u16; for z in 0..NC { let mut v = 0; for xx in 0..na { if (x >> xx) & 1 == 1 { v ^= tt[xx][y][z]; } } row |= (v as u16) << z; } tx[x][y] = row; }
        for z in 0..NC { let mut row = 0u16; for y in 0..NB { if (tx[x][y] >> z) & 1 == 1 { row |= 1 << y; } } txt[x][z] = row; }
    }
    let rank: Vec<u32> = tx.iter().map(|m| rank_rows(m)).collect();
    let inf: Vec<Info> = (0..(1usize << na)).map(|x| info(&tx[x], &txt[x])).collect();
    // GL4 (rows of 4 bits) and the orbit minima of b under b -> b S
    let mut gl4: Vec<[u16; 4]> = vec![];
    for a in 1u16..16 { for b in 1u16..16 { for c in 1u16..16 { for d in 1u16..16 {
        if rank_rows(&[a, b, c, d]) == 4 { gl4.push([a, b, c, d]); } } } } }
    assert_eq!(gl4.len(), 20160);
    let orbit_min: Vec<bool> = (0u16..4096).map(|b| gl4.iter().all(|s| mul_b(b, s) >= b)).collect();
    // the target must be invariant under (y, z) -> (y S, S^-1 z) (tsolve334's check, here on the slices)
    let mut inv = true;
    'outer: for s in gl4.iter() {
        // S^-1 by Gauss-Jordan in the row convention of mul_b
        let (mut a, mut e) = (*s, [1u16, 2, 4, 8]);
        for col in 0..4 {
            let pv = (col..4).find(|&r| (a[r] >> col) & 1 == 1).unwrap();
            a.swap(col, pv); e.swap(col, pv);
            for r in 0..4 { if r != col && (a[r] >> col) & 1 == 1 { a[r] ^= a[col]; e[r] ^= e[col]; } }
        }
        let mul_c = |c: u16| -> u16 { let mut r = 0u16; for rr in 0..4 { let mut o = 0u16; for k in 0..4 { if (e[rr] >> k) & 1 == 1 { o ^= (c >> (3 * k)) & 7; } } r |= o << (3 * rr); } r };
        for x in 0..na {
            let mut img = [[0u8; 16]; 16];
            for y in 0..NB { for z in 0..NC { if tt[x][y][z] == 1 { let by = mul_b(1 << y, s); let cz = mul_c(1 << z);
                for y2 in 0..NB { if (by >> y2) & 1 == 1 { for z2 in 0..NC { if (cz >> z2) & 1 == 1 { img[y2][z2] ^= 1; } } } } } } }
            for y in 0..NB { for z in 0..NC { if img[y][z] != tt[x][y][z] { inv = false; break 'outer; } } }
        }
    }
    Class { tx, txt, rank, inf, xlt, orbit_min, usesym: inv }
}

// the number of candidate pairs of term l at the root (tsolve334 candidates(l, nullptr, cap, sym)), up to cap
fn candidates(cl: &Class, xs: &[usize], u: &[u32], sym: bool, cap: u64, bl: &mut Vec<u16>) -> u64 {
    let mut tight: Vec<usize> = vec![]; let mut s1: Vec<usize> = vec![];
    for &x in xs { let s = u[x] as i64 - cl.rank[x] as i64; if s == 0 { tight.push(x); } else if s == 1 { s1.push(x); } }
    let mut bs = Sys::new(NB);
    for &x in tight.iter() { let i = &cl.inf[x]; for k in 0..i.nlk { bs.add(i.lker[k], 0); } }
    let mut base = Sys::new(NC);
    for &x in tight.iter() { let i = &cl.inf[x]; for k in 0..i.nrk { base.add(i.rker[k], 0); } }
    bs.solutions(bl);
    let mut tot = 0u64;
    for &b in bl.iter() {
        if b == 0 { continue; }
        if sym && !cl.orbit_min[b as usize] { continue; }
        let mut s = base; let mut ok = true;
        for &x in tight.iter() { match in_col(&cl.inf[x], b) { Some(xx) => { s.add(xx, 1); if s.bad { ok = false; break; } } None => { ok = false; break; } } }
        if !ok { continue; }
        for &x in s1.iter() { if in_col(&cl.inf[x], b).is_none() { let i = &cl.inf[x]; for k in 0..i.nrk { s.add(i.rker[k], 0); } if s.bad { break; } } }
        if s.bad { continue; }
        tot += 1u64 << (NC - s.rank());
        if tot > cap { return tot; }
    }
    tot
}

// does term l have a candidate pair at the root? (the same rules as candidates(), stopping at the first one)
fn has_candidate(cl: &Class, xs: &[usize], u: &[u32], sym: bool) -> bool {
    let mut tight = [0usize; 512]; let mut nt = 0; let mut s1 = [0usize; 512]; let mut ns = 0;
    for &x in xs { let s = u[x] as i64 - cl.rank[x] as i64; if s == 0 { tight[nt] = x; nt += 1; } else if s == 1 { s1[ns] = x; ns += 1; } }
    let (tight, s1) = (&tight[..nt], &s1[..ns]);
    let mut bs = Sys::new(NB);
    for &x in tight { let i = &cl.inf[x]; for k in 0..i.nlk { bs.add(i.lker[k], 0); } }
    let mut base = Sys::new(NC);
    for &x in tight { let i = &cl.inf[x]; for k in 0..i.nrk { base.add(i.rker[k], 0); } }
    if base.bad { return false; }
    // a basis of the solutions of bs (rhs 0): one vector per free bit, by tsolve334's back substitution
    let mut basis = [0u16; 16]; let mut nf = 0;
    for f in 0..NB { if bs.m[f] == 0 {
        let mut c = 1u16 << f;
        for h in 0..NB { if bs.m[h] != 0 { if (bs.m[h] & c & ((1u16 << h).wrapping_sub(1))).count_ones() & 1 == 1 { c |= 1 << h; } } }
        basis[nf] = c; nf += 1; } }
    let mut b = 0u16;
    for g in 1u32..(1u32 << nf) {
        b ^= basis[g.trailing_zeros() as usize];       // Gray code: every nonzero solution once
        if sym && !cl.orbit_min[b as usize] { continue; }
        let mut s = base; let mut ok = true;
        for &x in tight { match in_col(&cl.inf[x], b) { Some(xx) => { s.add(xx, 1); if s.bad { ok = false; break; } } None => { ok = false; break; } } }
        if !ok { continue; }
        for &x in s1 { if in_col(&cl.inf[x], b).is_none() { let i = &cl.inf[x]; for k in 0..i.nrk { s.add(i.rker[k], 0); } if s.bad { break; } } }
        if !s.bad { return true; }
    }
    false
}

// the root decision with early exits: the same verdict as root(), faster
fn root_fast(cl: &Class, a: &[usize], xs_of: &[Vec<usize>]) -> u8 {
    let r = a.len();
    let mut u = [0u32; 512];
    for l in 0..r { for &x in xs_of[a[l]].iter() { u[x] += 1; } }
    let or_a = a.iter().fold(0usize, |s, &x| s | x);
    let mut xl = cl.xlt; while xl < 512 && (or_a >> xl.trailing_zeros()) != 0 { xl <<= 1; }
    for x in 1..xl { if cl.rank[x] > u[x] { return 0; } }
    let mut cnt = [0u8; 512];
    for &v in a { cnt[v] += 1; }
    let singles: Vec<usize> = (0..r).filter(|&l| cnt[a[l]] == 1).collect();
    // terms with more tight functionals first: they are the likely ones without candidates
    let tight_n = |l: usize| xs_of[a[l]].iter().filter(|&&x| u[x] == cl.rank[x]).count();
    if cl.usesym && !singles.is_empty() {
        let mut ord = singles.clone(); ord.sort_by_key(|&l| std::cmp::Reverse(tight_n(l)));
        for &l in ord.iter() { if !has_candidate(cl, &xs_of[a[l]], &u, true) { return 1; } }
        return 2;
    }
    let mut ord: Vec<usize> = (0..r).collect(); ord.sort_by_key(|&l| std::cmp::Reverse(tight_n(l)));
    for &l in ord.iter() { if !has_candidate(cl, &xs_of[a[l]], &u, false) { return 1; } }
    2
}

// 0: refuted by a hyperplane fail, 1: refuted at the root (a term without candidates), 2: passed on
fn root(cl: &Class, a: &[usize]) -> u8 {
    let r = a.len();
    let or_a = a.iter().fold(0usize, |s, &x| s | x);
    let mut xl = cl.xlt; while xl < 512 && (or_a >> xl.trailing_zeros()) != 0 { xl <<= 1; }
    let mut grp = vec![0usize; r]; for l in 0..r { grp[l] = l; for l2 in 0..l { if a[l2] == a[l] { grp[l] = grp[l2]; break; } } }
    let mut gsz = vec![0usize; r]; for l in 0..r { gsz[grp[l]] += 1; }
    let xs: Vec<Vec<usize>> = (0..r).map(|l| (1..xl).filter(|&x| (a[l] & x).count_ones() & 1 == 1).collect()).collect();
    let mut u = vec![0u32; 512];
    for l in 0..r { for &x in xs[l].iter() { u[x] += 1; } }
    for x in 1..xl { if cl.rank[x] > u[x] { return 0; } }
    let mut bl: Vec<u16> = Vec::with_capacity(4096);
    let mut bc = u64::MAX; let mut best: i64 = -1; let mut sym_now = false;
    if cl.usesym {
        for l in 0..r { if gsz[grp[l]] == 1 { let c = candidates(cl, &xs[l], &u, true, bc, &mut bl); if c < bc { bc = c; best = l as i64; sym_now = true; if c == 0 { break; } } } }
    }
    if !sym_now {
        bc = u64::MAX; best = -1;
        for l in 0..r { let c = candidates(cl, &xs[l], &u, false, bc, &mut bl); if c < bc { bc = c; best = l as i64; if c == 0 { break; } } }
    }
    if best < 0 || bc == 0 { 1 } else { 2 }
}

// the quotient map of leafq.py for a class of seeded334.tsv: reduce by the class's reduced echelon basis, then keep
// the non-pivot bits in order
fn quotient_map(seeded: &str, class: usize) -> Vec<usize> {
    let txt = std::fs::read_to_string(seeded).unwrap();
    let mut lines = txt.lines();
    let hdr: Vec<&str> = lines.next().unwrap().split('\t').collect();
    let (ci, cb) = (hdr.iter().position(|h| *h == "idx").unwrap(), hdr.iter().position(|h| *h == "basis").unwrap());
    let row = lines.map(|l| l.split('\t').collect::<Vec<&str>>()).find(|f| f[ci].parse::<usize>().unwrap() == class).expect("no such class");
    let sb: Vec<usize> = row[cb].split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
    let mut basis: Vec<(usize, usize)> = vec![];
    for &v0 in sb.iter() {
        let mut v = v0;
        for &(p, b) in basis.iter() { if (v >> p) & 1 == 1 { v ^= b; } }
        if v != 0 {
            let p = (usize::BITS - 1 - v.leading_zeros()) as usize;
            basis = basis.iter().map(|&(pp, bb)| (pp, if (bb >> p) & 1 == 1 { bb ^ v } else { bb })).collect();
            basis.push((p, v));
        }
    }
    let comp: Vec<usize> = (0..9).filter(|x| !basis.iter().any(|&(p, _)| p == *x)).collect();
    (0..512usize).map(|mut a| {
        for &(p, b) in basis.iter() { if (a >> p) & 1 == 1 { a ^= b; } }
        comp.iter().enumerate().fold(0usize, |s, (i, &x)| if (a >> x) & 1 == 1 { s | (1 << i) } else { s })
    }).collect()
}


// the smallest depth at which the placed terms refute the node (0: none up to R), and the first depth with a
// functional of slack <= 1 through a placed term
fn prefix_depth(cl: &Class, a: &[usize], xs_of: &[Vec<usize>], xl: usize) -> (usize, usize) {
    let r = a.len();
    let mut cnt1 = [0u32; 512];
    let mut first_info = 0usize;
    for d in 1..=r {
        for &x in xs_of[a[d - 1]].iter() { cnt1[x] += 1; }
        let mut ub = [0u32; 512];
        let mut any = false;
        for x in 1..xl { ub[x] = (r - d) as u32 + cnt1[x]; if ub[x] <= cl.rank[x] + 1 && cnt1[x] > 0 { any = true; } }
        if !any { continue; }
        if first_info == 0 { first_info = d; }
        for l in 0..d {
            if l > 0 && a[l] == a[l - 1] { continue; }
            if !has_candidate(cl, &xs_of[a[l]], &ub, cl.usesym) { return (d, first_info); }
        }
    }
    (0, first_info)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 6 { eprintln!("usage: prefix_root SEEDED_TSV CLASS TARGET LEAVES THREADS"); std::process::exit(2); }
    let cl = setup(&std::fs::read_to_string(&a[3]).unwrap());
    let q = quotient_map(&a[1], a[2].parse().unwrap());
    let th: usize = a[5].parse().unwrap();
    eprintln!("target: XLT {}, GL4 symmetry {}", cl.xlt, if cl.usesym { "on" } else { "off" });
    let xs_cache: Vec<Vec<Vec<usize>>> = (0..10).map(|k| { let xl = 1usize << k;
        (0..512usize).map(|v| (1..xl).filter(|&x| (v & x).count_ones() & 1 == 1).collect()).collect() }).collect();
    let txt = std::fs::read_to_string(&a[4]).unwrap();
    let leaves: Vec<Vec<usize>> = txt.lines().filter(|s| !s.trim().is_empty()).map(|s| {
        let mut v: Vec<usize> = s.split(|c: char| c == ' ' || c == ',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
        v.sort_unstable(); v.iter().map(|&x| q[x]).collect() }).collect();
    let t1 = std::time::Instant::now();
    let chunk = (leaves.len() + th - 1) / th.max(1);
    let res: Vec<(u8, usize, usize)> = std::thread::scope(|sc| {
        let hs: Vec<_> = leaves.chunks(chunk.max(1)).map(|part| { let cl = &cl; let xs_cache = &xs_cache; sc.spawn(move || {
            part.iter().map(|v| {
                let or_a = v.iter().fold(0usize, |s, &x| s | x);
                let mut xl = cl.xlt; while xl < 512 && (or_a >> xl.trailing_zeros()) != 0 { xl <<= 1; }
                let xs_of = &xs_cache[xl.trailing_zeros() as usize];
                let f = root_fast(cl, v, xs_of);
                let (d, fi) = prefix_depth(cl, v, xs_of, xl);
                (f, d, fi)
            }).collect::<Vec<_>>() }) }).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let r = leaves.first().map(|v| v.len()).unwrap_or(0);
    let mut hist = vec![[0usize; 3]; r + 2]; let mut fih = vec![0usize; r + 2];
    for &(f, d, fi) in res.iter() { hist[d][f as usize] += 1; fih[fi] += 1; }
    let n = res.len();
    println!("leaves {}, R {}; {:.1}s on {} threads", n, r, t1.elapsed().as_secs_f64(), th);
    println!("root step: hyperplane fail {}, refuted at the root {}, passed on {}", res.iter().filter(|x| x.0 == 0).count(), res.iter().filter(|x| x.0 == 1).count(), res.iter().filter(|x| x.0 == 2).count());
    println!("smallest refuting depth d: leaves (of these: refuted at the root, passed on by the root step), cumulative share");
    let mut cum = 0usize;
    for d in 1..=r { let t = hist[d][0] + hist[d][1] + hist[d][2]; cum += t; if t > 0 { println!("  d {:2}: {:8} ({:8}, {:8})  {:6.2}%", d, t, hist[d][1], hist[d][2], 100.0 * cum as f64 / n as f64); } }
    let t = hist[0][0] + hist[0][1] + hist[0][2];
    println!("  none: {:8} ({:8}, {:8})", t, hist[0][1], hist[0][2]);
    println!("first depth with a functional of slack <= 1 through a placed term:");
    for d in 0..=r { if fih[d] > 0 { println!("  d {:2}: {:8}", d, fih[d]); } }
}
