// flipub: upper bounds for the rank of T mod S over F2, T = <3,3,4>, S a class of Tomar's table (seeded334.tsv), by a
// random walk in the flip graph (Kauers and Moosbauer, "Flip graphs for matrix multiplication", 2023).
//
// Start: the schoolbook decomposition sum E_ij (x) F_jk (x) G_ki with its first factors taken mod S (the quotient map of
// leafq.py: reduce by the reduced echelon basis of S, keep the non-pivot bits).  Moves:
//   flip:   a (x) b1 (x) c1 + a (x) b2 (x) c2 = a (x) (b1+b2) (x) c1 + a (x) b2 (x) (c1+c2)   (and with b or c shared)
//   reduce: two terms that agree in two factors are merged; a term with a zero factor is dropped
//   group:  the terms that share a factor are replaced by fewer terms when the matrix they sum to has a lower rank
//   plus:   t1 + t2 = (a1+a2) (x) b1 (x) c1 + a2 (x) (b1+b2) (x) c1 + a2 (x) b2 (x) (c1+c2)     (one term more)
// Every new best decomposition is multiplied out and compared with the target before it is reported, so a reported
// length is a proved upper bound.  A class whose upper bound equals its lower bound cannot be raised.
//
// usage: flipub SEEDED_TSV CLASS SECONDS THREADS OUTDIR [SEED]
// build: rustc --edition 2021 -O -C target-cpu=native exp/flipub.rs -o exp/flipub
use std::io::Write;
use std::sync::{Arc, Mutex};

type Term = (u16, u16, u16);

fn quotient_map(seeded: &str, class: usize) -> (Vec<u16>, usize, i64) {
    let txt = std::fs::read_to_string(seeded).unwrap();
    let mut lines = txt.lines();
    let hdr: Vec<&str> = lines.next().unwrap().split('\t').collect();
    let (ci, cb, cs) = (hdr.iter().position(|h| *h == "idx").unwrap(), hdr.iter().position(|h| *h == "basis").unwrap(), hdr.iter().position(|h| *h == "seeded").unwrap());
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
    let q = (0..512usize).map(|mut a| {
        for &(p, b) in basis.iter() { if (a >> p) & 1 == 1 { a ^= b; } }
        comp.iter().enumerate().fold(0u16, |s, (i, &x)| if (a >> x) & 1 == 1 { s | (1 << i) } else { s })
    }).collect();
    (q, comp.len(), row[cs].parse().unwrap())
}

// the tensor of a list of terms: for each bit x of a and bit y of b, the row c
fn expand(terms: &[Term], na: usize) -> Vec<u16> {
    let mut t = vec![0u16; na * 12];
    for &(a, b, c) in terms { for x in 0..na { if (a >> x) & 1 == 1 { for y in 0..12 { if (b >> y) & 1 == 1 { t[x * 12 + y] ^= c; } } } } }
    t
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
}

// merge terms that agree in two factors, drop terms with a zero factor; returns true if something changed
fn reduce(t: &mut Vec<Term>) -> bool {
    let mut any = false;
    loop {
        let n0 = t.len();
        t.retain(|x| x.0 != 0 && x.1 != 0 && x.2 != 0);
        let mut hit = None;
        'o: for i in 0..t.len() { for j in 0..i {
            let (p, q) = (t[i], t[j]);
            if p.0 == q.0 && p.1 == q.1 { hit = Some((i, j, 2)); break 'o; }
            if p.0 == q.0 && p.2 == q.2 { hit = Some((i, j, 1)); break 'o; }
            if p.1 == q.1 && p.2 == q.2 { hit = Some((i, j, 0)); break 'o; }
        } }
        if let Some((i, j, k)) = hit {
            let p = t[i];
            match k { 2 => t[j].2 ^= p.2, 1 => t[j].1 ^= p.1, _ => t[j].0 ^= p.0 }
            t.swap_remove(i);
        }
        if t.len() == n0 && hit.is_none() { break; }
        any = true;
    }
    any
}

// group reduction: the terms that share one factor sum to a matrix in the other two factors; when its rank is below
// the number of these terms, they are replaced by a rank decomposition of the matrix (from its reduced row echelon
// basis v_k with pivots p_k: M = sum_k u_k (x) v_k, u_k = the rows of M that have bit p_k).  Returns true if a group shrank.
fn group_reduce(t: &mut Vec<Term>, na: usize) -> bool {
    let mut any = false;
    for pos in 0..3 {
        let mut again = true;
        while again {
            again = false;
            let key = |x: &Term| match pos { 0 => x.0, 1 => x.1, _ => x.2 };
            let mut keys: Vec<u16> = t.iter().map(|x| key(x)).collect(); keys.sort_unstable(); keys.dedup();
            for &kv in keys.iter() {
                let idx: Vec<usize> = (0..t.len()).filter(|&i| key(&t[i]) == kv).collect();
                if idx.len() < 2 { continue; }
                let nrow = if pos == 0 { 12 } else { na };
                let mut rows = [0u16; 12];
                for &i in idx.iter() {
                    let (rsel, val) = match pos { 0 => (t[i].1, t[i].2), 1 => (t[i].0, t[i].2), _ => (t[i].0, t[i].1) };
                    for y in 0..nrow { if (rsel >> y) & 1 == 1 { rows[y] ^= val; } }
                }
                // reduced row echelon basis
                let mut bas: Vec<u16> = vec![];
                for y in 0..nrow {
                    let mut v = rows[y];
                    for &b in bas.iter() { let h = 15 - b.leading_zeros(); if (v >> h) & 1 == 1 { v ^= b; } }
                    if v != 0 {
                        let h = 15 - v.leading_zeros();
                        for b in bas.iter_mut() { if (*b >> h) & 1 == 1 { *b ^= v; } }
                        bas.push(v);
                    }
                }
                if bas.len() < idx.len() {
                    let mut nt: Vec<Term> = vec![];
                    for &v in bas.iter() {
                        let h = 15 - v.leading_zeros();
                        let mut u = 0u16; for y in 0..nrow { if (rows[y] >> h) & 1 == 1 { u |= 1 << y; } }
                        nt.push(match pos { 0 => (kv, u, v), 1 => (u, kv, v), _ => (u, v, kv) });
                    }
                    let mut keep: Vec<Term> = (0..t.len()).filter(|i| !idx.contains(i)).map(|i| t[i]).collect();
                    keep.extend(nt); *t = keep; any = true; again = true; break;
                }
            }
        }
    }
    any
}

fn walk(start: &[Term], target: &[u16], na: usize, secs: f64, seed: u64, best: Arc<Mutex<(usize, Vec<Term>)>>, floor: usize) {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let t0 = std::time::Instant::now();
    let mut cur: Vec<Term> = start.to_vec(); reduce(&mut cur);
    let mut local_best = cur.len(); let mut since = 0u64; let mut flips = 0u64;
    let plus_after = 200_000u64;
    loop {
        if flips & 0xFFFF == 0 {
            if t0.elapsed().as_secs_f64() > secs { break; }
            let g = best.lock().unwrap();
            if g.0 <= floor { break; }
            // adopt the global best now and then
            if g.0 + 2 < cur.len() || (g.0 < local_best && rng.below(4) == 0) { cur = g.1.clone(); local_best = g.0; since = 0; }
        }
        flips += 1; since += 1;
        if flips & 31 == 0 && group_reduce(&mut cur, na) { reduce(&mut cur); }
        let n = cur.len();
        let i = rng.below(n); let pos = rng.below(3);
        // a partner with the same factor at pos
        let key = |x: &Term| match pos { 0 => x.0, 1 => x.1, _ => x.2 };
        let ki = key(&cur[i]);
        let mut cnt = 0; let mut j = usize::MAX;
        for (k, x) in cur.iter().enumerate() { if k != i && key(x) == ki { cnt += 1; if rng.below(cnt) == 0 { j = k; } } }
        if j != usize::MAX {
            let (p, q) = (cur[i], cur[j]);
            let sw = rng.below(2) == 0;
            match pos {
                0 => if sw { cur[i] = (p.0, p.1 ^ q.1, p.2); cur[j] = (q.0, q.1, p.2 ^ q.2); } else { cur[i] = (p.0, p.1, p.2 ^ q.2); cur[j] = (q.0, p.1 ^ q.1, q.2); },
                1 => if sw { cur[i] = (p.0 ^ q.0, p.1, p.2); cur[j] = (q.0, q.1, p.2 ^ q.2); } else { cur[i] = (p.0, p.1, p.2 ^ q.2); cur[j] = (p.0 ^ q.0, q.1, q.2); },
                _ => if sw { cur[i] = (p.0 ^ q.0, p.1, p.2); cur[j] = (q.0, p.1 ^ q.1, q.2); } else { cur[i] = (p.0, p.1 ^ q.1, p.2); cur[j] = (p.0 ^ q.0, q.1, q.2); },
            }
            // a reduction can only involve the two changed terms; test cheaply first
            let (ni, nj) = (cur[i], cur[j]);
            let mut need = ni.0 == 0 || ni.1 == 0 || ni.2 == 0 || nj.0 == 0 || nj.1 == 0 || nj.2 == 0;
            if !need { for (k, x) in cur.iter().enumerate() {
                if k != i { let e = (x.0 == ni.0) as u8 + (x.1 == ni.1) as u8 + (x.2 == ni.2) as u8; if e >= 2 { need = true; break; } }
                if k != j { let e = (x.0 == nj.0) as u8 + (x.1 == nj.1) as u8 + (x.2 == nj.2) as u8; if e >= 2 { need = true; break; } }
            } }
            if need { reduce(&mut cur); }
        }
        if cur.len() < local_best {
            local_best = cur.len(); since = 0;
            let mut g = best.lock().unwrap();
            if cur.len() < g.0 {
                assert!(expand(&cur, na) == target, "a walk left the target");
                g.0 = cur.len(); g.1 = cur.clone();
                eprintln!("  t={:.1}s length {}", t0.elapsed().as_secs_f64(), g.0);
            }
        }
        if since > plus_after {
            since = 0;
            if cur.len() > local_best + 1 {
                // back to the best known decomposition
                let g = best.lock().unwrap(); cur = g.1.clone(); local_best = g.0;
            } else {
                // a plus move on two terms without a common factor
                for _ in 0..50 {
                    let (i, j) = (rng.below(cur.len()), rng.below(cur.len()));
                    if i == j { continue; }
                    let (p, q) = (cur[i], cur[j]);
                    if p.0 == q.0 || p.1 == q.1 || p.2 == q.2 { continue; }
                    cur[i] = (p.0 ^ q.0, p.1, p.2); cur[j] = (q.0, q.1, p.2 ^ q.2); cur.push((q.0, p.1 ^ q.1, p.2));
                    reduce(&mut cur);
                    break;
                }
            }
        }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 6 { eprintln!("usage: flipub SEEDED_TSV CLASS SECONDS THREADS OUTDIR [SEED]"); std::process::exit(2); }
    let class: usize = a[2].parse().unwrap(); let secs: f64 = a[3].parse().unwrap(); let th: usize = a[4].parse().unwrap();
    let seed: u64 = if a.len() > 6 { a[6].parse().unwrap() } else { 1 };
    let (q, na, lb) = quotient_map(&a[1], class);
    // schoolbook: a = E_ij (bit 3i+j), b = F_jk (bit 4j+k), c = G_ki (bit 3k+i)
    let mut start: Vec<Term> = vec![];
    for i in 0..3 { for j in 0..3 { for k in 0..4 { let x = q[1 << (3 * i + j)]; if x != 0 { start.push((x, 1 << (4 * j + k), 1 << (3 * k + i))); } } } }
    let target = expand(&start, na);
    let floor: usize = std::env::var("FLOOR").ok().map(|x| x.parse().unwrap()).unwrap_or(lb.max(0) as usize);
    let mut s0 = start.clone(); reduce(&mut s0);
    let best = Arc::new(Mutex::new((s0.len(), s0.clone())));
    eprintln!("class {}: quotient of dimension {}, seeded bound {}, start length {} (stop at {})", class, na, lb, s0.len(), floor);
    let hs: Vec<_> = (0..th).map(|t| { let (st, tg, b) = (start.clone(), target.clone(), best.clone()); std::thread::spawn(move || walk(&st, &tg, na, secs, seed * 1000 + t as u64 + 1, b, floor)) }).collect();
    for h in hs { h.join().unwrap(); }
    let g = best.lock().unwrap();
    assert!(expand(&g.1, na) == target);
    println!("class {} dim {} seeded {} upper bound {}", class, 9 - na, lb, g.0);
    let mut f = std::fs::File::create(format!("{}/ub_c{}_r{}.txt", a[5], class, g.0)).unwrap();
    writeln!(f, "# T mod S, class {}: {} terms a b c (a: coset coordinates as leafq.py, b: bit 4j+k, c: bit 3k+i); checked against the target", class, g.0).unwrap();
    for &(x, y, z) in g.1.iter() { writeln!(f, "{} {} {}", x, y, z).unwrap(); }
}
