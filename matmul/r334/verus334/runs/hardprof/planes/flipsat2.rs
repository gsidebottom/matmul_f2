// flipsat2: leaves WITH a known completion at the exact rank R of a plane class, for the gates of the group rule.
// Start: a decomposition of T mod S with R terms (runs/ub of the main session; a in coset coordinates as leafq.py, b bit
// 4j+k, c bit 3k+i), R the rank of the class (its proved lower bound).  A walk in the flip graph (as exp/flipub.rs,
// whose reduce and group_reduce are copied here): random flips; at R terms, now and then a plus move (R + 1 terms), and
// flips and reductions until the walk is back at R terms (a walk that stays above R for 20,000 flips goes back to the
// last decomposition with R terms).  Fewer than R terms cannot occur at the rank (the program stops with an error).
// Every K flips at R terms the decomposition is written when its leaf (the sorted first factors) is new, after it is
// multiplied out and compared with the target.  Output lines: "f<k> | a b c | a b c | ...".
// usage: flipsat2 UB_FILE TARGET_FILE N K SEED > OUT        (TARGET_FILE: qS_c<C>.t of leafq.py, lines "x y z")
type Term = (u16, u16, u16);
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

fn expand(t: &[Term]) -> Vec<(u16, u16, u16)> {
    let mut m = std::collections::BTreeMap::new();
    for &(p, q, r) in t { for x in 0..16 { if (p >> x) & 1 == 1 { for y in 0..12 { if (q >> y) & 1 == 1 { for z in 0..12 { if (r >> z) & 1 == 1 {
        *m.entry((x as u16, y as u16, z as u16)).or_insert(0u8) ^= 1; } } } } } } }
    m.into_iter().filter(|e| e.1 == 1).map(|e| e.0).collect()
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 6 { eprintln!("usage: flipsat2 UB_FILE TARGET_FILE N K SEED"); std::process::exit(2); }
    let mut cur: Vec<Term> = std::fs::read_to_string(&a[1]).unwrap().lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| { let v: Vec<u16> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); (v[0], v[1], v[2]) }).collect();
    let tgt: Vec<(u16, u16, u16)> = std::fs::read_to_string(&a[2]).unwrap().lines().filter(|l| !l.trim().is_empty())
        .map(|l| { let v: Vec<u16> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); (v[0], v[1], v[2]) }).collect();
    let (n, k, seed): (usize, u64, u64) = (a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap());
    assert!(expand(&cur) == tgt, "the start is not a decomposition of the target");
    let r = cur.len();
    let na = 16usize - cur.iter().map(|t| t.0.leading_zeros() as usize).min().unwrap();
    let na = na.max(1);
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut seen = std::collections::HashSet::new();
    let (mut out, mut flips, mut at_r, mut above, mut plus) = (0usize, 0u64, 0u64, 0u64, 0u64);
    let mut last_r = cur.clone();
    while out < n {
        if cur.len() == r && at_r > 0 && rng.below(200) == 0 { 
            // a plus move on two terms without a common factor: R + 1 terms
            for _ in 0..50 {
                let (i, j) = (rng.below(cur.len()), rng.below(cur.len()));
                if i == j { continue; }
                let (p, q) = (cur[i], cur[j]);
                if p.0 == q.0 || p.1 == q.1 || p.2 == q.2 { continue; }
                cur[i] = (p.0 ^ q.0, p.1, p.2); cur[j] = (q.0, q.1, p.2 ^ q.2); cur.push((q.0, p.1 ^ q.1, p.2));
                reduce(&mut cur); plus += 1; above = 0;
                break;
            }
        }
        let m = cur.len();
        let i = rng.below(m); let pos = rng.below(3);
        let key = |x: &Term| match pos { 0 => x.0, 1 => x.1, _ => x.2 };
        let ki = key(&cur[i]);
        let mut cnt = 0; let mut j = usize::MAX;
        for (q, x) in cur.iter().enumerate() { if q != i && key(x) == ki { cnt += 1; if rng.below(cnt) == 0 { j = q; } } }
        if j != usize::MAX {
            let (p, q) = (cur[i], cur[j]);
            let sw = rng.below(2) == 0;
            match pos {
                0 => if sw { cur[i] = (p.0, p.1 ^ q.1, p.2); cur[j] = (q.0, q.1, p.2 ^ q.2); } else { cur[i] = (p.0, p.1, p.2 ^ q.2); cur[j] = (q.0, p.1 ^ q.1, q.2); },
                1 => if sw { cur[i] = (p.0 ^ q.0, p.1, p.2); cur[j] = (q.0, q.1, p.2 ^ q.2); } else { cur[i] = (p.0, p.1, p.2 ^ q.2); cur[j] = (p.0 ^ q.0, q.1, q.2); },
                _ => if sw { cur[i] = (p.0 ^ q.0, p.1, p.2); cur[j] = (q.0, p.1 ^ q.1, q.2); } else { cur[i] = (p.0, p.1 ^ q.1, p.2); cur[j] = (p.0 ^ q.0, q.1, q.2); },
            }
            reduce(&mut cur);
            flips += 1;
        }
        if cur.len() > r && flips & 31 == 0 && group_reduce(&mut cur, na) { reduce(&mut cur); }
        assert!(cur.len() >= r, "fewer terms than the rank: the class is not at its rank");
        if cur.len() == r {
            at_r += 1; last_r = cur.clone();
            if at_r % k == 0 {
                let mut leaf: Vec<u16> = cur.iter().map(|t| t.0).collect(); leaf.sort();
                if seen.insert(leaf) {
                    assert!(expand(&cur) == tgt, "the walk left the target");
                    out += 1;
                    let mut s = cur.clone(); s.sort();
                    println!("f{} | {}", out, s.iter().map(|t| format!("{} {} {}", t.0, t.1, t.2)).collect::<Vec<_>>().join(" | "));
                }
            }
        } else {
            above += 1;
            if above > 20_000 { cur = last_r.clone(); above = 0; }
        }
        if flips > 50_000_000 { eprintln!("only {} new leaves after {} flips", out, flips); break; }
    }
    eprintln!("{} leaves of {} terms after {} flips ({} plus moves)", out, r, flips, plus);
}
