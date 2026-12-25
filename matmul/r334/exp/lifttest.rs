// lifttest: the lift test of exp/lift.rs (affine_test) against the least rank over every lift by a Gray code
// (min_rank_affine), on random affine spaces M_0 + span{b_l c_l^T} with n terms: a planted matrix X of rank 0 to 3
// plus a random sum of the b_l c_l^T, or a random M_0; the b_l from all of F2^12 or from a random subspace of
// dimension 3 or 4 (more low ranks).  Every case: the class of the test (0, 1, 2, >= 3) equals that of the Gray code.
// usage: lifttest CASES N SEED
#[path = "lift.rs"]
mod lift;
use lift::*;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cases: usize = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(1000);
    let n: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(16);
    let mut seed: u64 = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(1) * 0x9e3779b97f4a7c15 | 1;
    let mut rnd = move || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
    let mut hist = [[0usize; 4]; 4]; let mut bad = 0usize;
    for case in 0..cases {
        let kind = case % 6;
        let sub: Vec<u16> = (0..(3 + (case / 6) % 2)).map(|_| (rnd() & 0xfff) as u16).collect();
        let pick_b = |r: u64| -> u16 { if (case / 12) % 2 == 0 { (r & 0xfff) as u16 } else { let mut x = 0u16; for (i, &s) in sub.iter().enumerate() { if (r >> i) & 1 == 1 { x ^= s; } } x } };
        let mut b = vec![0u16; n]; let mut c = vec![0u16; n];
        for l in 0..n { loop { b[l] = pick_b(rnd()); c[l] = (rnd() & 0xfff) as u16; if b[l] != 0 && c[l] != 0 { break; } } }
        let mut m0 = [0u16; 12];
        if kind < 4 {
            for _ in 0..kind { let o = outer_rows((rnd() & 0xfff) as u16, (rnd() & 0xfff) as u16); for y in 0..12 { m0[y] ^= o[y]; } }
            let e = rnd();
            for l in 0..n { if (e >> l) & 1 == 1 { let o = outer_rows(b[l], c[l]); for y in 0..12 { m0[y] ^= o[y]; } } }
        } else if kind == 4 {
            for y in 0..12 { m0[y] = (rnd() & 0xfff) as u16; }
        } else {
            // a planted rank 2 from the b of the terms, so that it is close to the span
            let o1 = outer_rows(b[0] ^ b[1], (rnd() & 0xfff) as u16); let o2 = outer_rows((rnd() & 0xfff) as u16, c[2]);
            for y in 0..12 { m0[y] ^= o1[y] ^ o2[y]; }
            let e = rnd(); for l in 0..n { if (e >> l) & 1 == 1 { let o = outer_rows(b[l], c[l]); for y in 0..12 { m0[y] ^= o[y]; } } }
        }
        let brute = min_rank_affine(&m0, &b, &c).min(3) as usize;
        let r = match affine_test(&m0, &b, &c, true) { Ok(r) => r, Err(e) => { println!("case {}: ERROR {}", case, e); bad += 1; continue; } };
        let t = if r.zero.is_some() { 0 } else if r.le1.is_some() { 1 } else if r.le2.is_some() { 2 } else { 3 };
        hist[brute][t] += 1;
        if brute != t { bad += 1; println!("case {} (kind {}): Gray code {}, test {}", case, kind, brute, t); }
    }
    println!("lifttest: {} cases, n {}: rows = least rank by the Gray code (0, 1, 2, >=3), columns = the test", cases, n);
    for i in 0..4 { println!("  {:?}", hist[i]); }
    println!("{}", if bad == 0 { "ALL AGREE" } else { "MISMATCHES" });
}
