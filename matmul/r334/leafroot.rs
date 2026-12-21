// leafroot: the root step of Tomar's completion search tsolve334 (B334 archive, search/leaves/tsolve334.cc), for many
// leaves at once, on threads.  A leaf asks for a decomposition of T mod S whose first factors are the given cosets; the
// root step refutes it when
//   (a) some functional X has rank T(X) > u_X, the number of leaf terms with X(a) = 1 ("hyperplane fail"), or
//   (b) some term has no candidate pair (b, c) under the rules of Lemma 6.1 of Tomar's <3,3,4> paper: for the
//       functionals X with X(a) = 1 that are tight (rank T(X) = u_X) or have slack 1; at the root a term whose coset
//       occurs once takes only the b that are smallest in their orbit under b -> b S, S in GL4 (when T is invariant).
// These are the tests that tsolve334 makes at its root node, in the same order of terms, so a leaf that tsolve334
// refutes with "nodes 1" (or with a hyperplane fail) is refuted here, and the others are passed on to it.
//
// usage: leafroot TARGET INSTANCES THREADS OUT_SURVIVORS
//   TARGET: lines "x y z" (T mod S, x < D); INSTANCES: lines "tag: v1 .. vR" (coset coordinates, as leafq.py writes);
//   OUT_SURVIVORS: the instance lines that the root step does not refute.  Prints the counts.
// build: rustc --edition 2021 -O -C target-cpu=native leafroot.rs -o leafroot
use std::io::Write;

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

fn main() {
    let mut a: Vec<String> = std::env::args().collect();
    // --raw SEEDED CLASS: the leaves are lines of 9-bit labels, as Tomar's search writes them (converted as leafq.py does)
    let mut raw: Option<(String, usize)> = None;
    if let Some(i) = a.iter().position(|x| x == "--raw") { raw = Some((a[i + 1].clone(), a[i + 2].parse().unwrap())); a.drain(i..i + 3); }
    if a.len() != 5 { eprintln!("usage: leafroot [--raw SEEDED_TSV CLASS] TARGET LEAVES THREADS OUT_SURVIVORS"); std::process::exit(2); }
    let t0 = std::time::Instant::now();
    let cl = setup(&std::fs::read_to_string(&a[1]).unwrap());
    eprintln!("target: XLT {}, GL4 symmetry {}; setup {:.2}s", cl.xlt, if cl.usesym { "on" } else { "off" }, t0.elapsed().as_secs_f64());
    let lq: Option<Vec<usize>> = raw.as_ref().map(|(s, c)| quotient_map(s, *c));
    let th: usize = a[3].parse().unwrap();
    let check = std::env::var("LEAFROOT_CHECK").is_ok();
    // the functionals X < XL with X(v) = 1, for every coset v and every XL
    let xs_cache: Vec<Vec<Vec<usize>>> = (0..10).map(|k| { let xl = 1usize << k;
        (0..512usize).map(|v| (1..xl).filter(|&x| (v & x).count_ones() & 1 == 1).collect()).collect() }).collect();
    let xs_cache = &xs_cache;
    let t1 = std::time::Instant::now();
    // the leaves are read and judged in batches, so that a file of any size streams through
    use std::io::BufRead;
    let mut rd = std::io::BufReader::with_capacity(1 << 22, std::fs::File::open(&a[2]).unwrap());
    let mut out = std::io::BufWriter::with_capacity(1 << 22, std::fs::File::create(&a[4]).unwrap());
    let mut n = [0usize; 3]; let mut total = 0usize;
    let batch = 1usize << 20;
    loop {
        // a batch: (instance line, coset coordinates)
        let mut items: Vec<(String, Vec<usize>)> = Vec::with_capacity(batch);
        let mut ln = String::new();
        while items.len() < batch {
            ln.clear();
            if rd.read_line(&mut ln).unwrap() == 0 { break; }
            let s = ln.trim();
            if s.is_empty() { continue; }
            match &lq {
                Some(q) => {
                    let mut v: Vec<usize> = s.split(|c: char| c == ' ' || c == ',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
                    v.sort_unstable();
                    let cs: Vec<usize> = v.iter().map(|&x| q[x]).collect();
                    let k = total + items.len() + 1;
                    let line = format!("leaf{}: {}", k, cs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "));
                    items.push((line, cs));
                }
                None => {
                    let body = match s.find(':') { Some(p) => &s[p + 1..], None => s };
                    let v: Vec<usize> = body.split_whitespace().map(|x| x.parse().unwrap()).collect();
                    items.push((s.to_string(), v));
                }
            }
        }
        if items.is_empty() { break; }
        let chunk = (items.len() + th - 1) / th.max(1);
        let res: Vec<u8> = std::thread::scope(|sc| {
            let hs: Vec<_> = items.chunks(chunk.max(1)).map(|part| { let cl = &cl; sc.spawn(move || {
                part.iter().map(|(ln, v)| {
                    let or_a = v.iter().fold(0usize, |s, &x| s | x);
                    let mut xl = cl.xlt; while xl < 512 && (or_a >> xl.trailing_zeros()) != 0 { xl <<= 1; }
                    let xs_of = &xs_cache[xl.trailing_zeros() as usize];
                    let f = root_fast(cl, v, xs_of);
                    if check { let s = root(cl, v); assert_eq!(f, s, "root_fast and root differ on {}", ln); }
                    f
                }).collect::<Vec<u8>>() }) }).collect();
            hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        for ((ln, _), &r) in items.iter().zip(res.iter()) { n[r as usize] += 1; if r == 2 { writeln!(out, "{}", ln).unwrap(); } }
        total += items.len();
    }
    out.flush().unwrap();
    let dt = t1.elapsed().as_secs_f64();
    println!("leaves {}: hyperplane fail {}, refuted at the root {}, passed on {}; {:.2}s on {} threads ({:.1} us a leaf per thread)",
             total, n[0], n[1], n[2], dt, th, dt * th as f64 / total.max(1) as f64 * 1e6);
}
