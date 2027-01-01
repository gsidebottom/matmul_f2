// flipsat: leaves WITH a known completion at the exact rank of a plane class, for the gates of the group rule.
// Start: a decomposition of T mod S with R terms (runs/ub of the main session: ub_c<C>_r<R>.txt, a in coset coordinates
// as leafq.py, b bit 4j+k, c bit 3k+i), where R is the rank of the class (its proved lower bound).  Random flips
//   a (x) b1 (x) c1 + a (x) b2 (x) c2 = a (x) (b1+b2) (x) c1 + a (x) b2 (x) (c1+c2)   (and with b or c shared)
// keep T mod S and, at the rank, the length (a flip that gives a zero factor or two terms that agree in two factors
// would give fewer than R terms: the program stops with an error).  Every K flips the decomposition is written when
// its leaf (the sorted first factors) is new, after it is multiplied out and compared with the target.
// Output lines: "f<k> | a b c | a b c | ..." (the decomposition; its leaf is its first factors).
// usage: flipsat UB_FILE TARGET_FILE N K SEED > OUT        (TARGET_FILE: qS_c<C>.t of leafq.py, lines "x y z")
type Term = (u16, u16, u16);
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 6 { eprintln!("usage: flipsat UB_FILE TARGET_FILE N K SEED"); std::process::exit(2); }
    let mut cur: Vec<Term> = std::fs::read_to_string(&a[1]).unwrap().lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| { let v: Vec<u16> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); (v[0], v[1], v[2]) }).collect();
    let tgt: Vec<(u16, u16, u16)> = std::fs::read_to_string(&a[2]).unwrap().lines().filter(|l| !l.trim().is_empty())
        .map(|l| { let v: Vec<u16> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); (v[0], v[1], v[2]) }).collect();
    let (n, k, seed): (usize, u64, u64) = (a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap());
    // the tensor as the set of its entries (x, y, z): bit x of a, bit y of b, bit z of c
    let expand = |t: &[Term]| -> Vec<(u16, u16, u16)> {
        let mut m = std::collections::BTreeMap::new();
        for &(p, q, r) in t { for x in 0..16 { if (p >> x) & 1 == 1 { for y in 0..12 { if (q >> y) & 1 == 1 { for z in 0..12 { if (r >> z) & 1 == 1 {
            *m.entry((x as u16, y as u16, z as u16)).or_insert(0u8) ^= 1; } } } } } } }
        m.into_iter().filter(|e| e.1 == 1).map(|e| e.0).collect()
    };
    assert!(expand(&cur) == tgt, "the start is not a decomposition of the target");
    let r = cur.len();
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut seen = std::collections::HashSet::new();
    let (mut out, mut flips) = (0usize, 0u64);
    while out < n {
        // one flip: term i and a partner j with the same factor at pos
        let i = rng.below(r); let pos = rng.below(3);
        let key = |x: &Term| match pos { 0 => x.0, 1 => x.1, _ => x.2 };
        let ki = key(&cur[i]);
        let mut cnt = 0; let mut j = usize::MAX;
        for (q, x) in cur.iter().enumerate() { if q != i && key(x) == ki { cnt += 1; if rng.below(cnt) == 0 { j = q; } } }
        if j == usize::MAX { continue; }
        let (p, q) = (cur[i], cur[j]);
        let sw = rng.below(2) == 0;
        match pos {
            0 => if sw { cur[i] = (p.0, p.1 ^ q.1, p.2); cur[j] = (q.0, q.1, p.2 ^ q.2); } else { cur[i] = (p.0, p.1, p.2 ^ q.2); cur[j] = (q.0, p.1 ^ q.1, q.2); },
            1 => if sw { cur[i] = (p.0 ^ q.0, p.1, p.2); cur[j] = (q.0, q.1, p.2 ^ q.2); } else { cur[i] = (p.0, p.1, p.2 ^ q.2); cur[j] = (p.0 ^ q.0, q.1, q.2); },
            _ => if sw { cur[i] = (p.0 ^ q.0, p.1, p.2); cur[j] = (q.0, p.1 ^ q.1, q.2); } else { cur[i] = (p.0, p.1 ^ q.1, p.2); cur[j] = (p.0 ^ q.0, q.1, q.2); },
        }
        for &t in [cur[i], cur[j]].iter() { assert!(t.0 != 0 && t.1 != 0 && t.2 != 0, "a zero factor: fewer terms than the rank"); }
        for x in 0..r { for y in 0..x {
            let (s, t) = (cur[x], cur[y]);
            let e = (s.0 == t.0) as u8 + (s.1 == t.1) as u8 + (s.2 == t.2) as u8;
            assert!(e < 2, "two terms agree in two factors: fewer terms than the rank");
        } }
        flips += 1;
        if flips % k == 0 {
            let mut leaf: Vec<u16> = cur.iter().map(|t| t.0).collect(); leaf.sort();
            if seen.insert(leaf) {
                assert!(expand(&cur) == tgt, "a flip left the target");
                out += 1;
                let mut s = cur.clone(); s.sort();
                println!("f{} | {}", out, s.iter().map(|t| format!("{} {} {}", t.0, t.1, t.2)).collect::<Vec<_>>().join(" | "));
            }
        }
        if flips > k * (n as u64) * 1000 { eprintln!("only {} new leaves after {} flips", out, flips); break; }
    }
    eprintln!("{} leaves of {} terms after {} flips", out, r, flips);
}
