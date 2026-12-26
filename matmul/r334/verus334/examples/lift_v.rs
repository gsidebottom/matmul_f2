//! lift_v: the verified lift test (`check_no_lift`, src/lift.rs) on the completions of the point search of class 708
//! and on planted and random cases (stage S9a of PLAN_334.md).
//!
//!   lift_v comps COMPLETIONS COMPLINES V    every COMP line of ../exp/allcomp (B and C of a completion), with the
//!                                           first factors of its leaf from the SAT lines of COMPLETIONS (leaf k is
//!                                           the k-th SAT line); the target is <3,3,4>
//!   lift_v planted COMPLETIONS V SEED       for each SAT line a target in which the completion has a lift with a
//!                                           remainder of rank 0, 1 or 2 (planted), the least rank over all 2^26 lifts
//!                                           by a Gray code, and the verified test
//!   lift_v random N R SEED V                N random cases with R terms (a planted remainder of rank 0 to 3 or a
//!                                           random one; the second factors from all of F2^12 or from a subspace of
//!                                           dimension 3 or 4), the least rank by a Gray code, and the verified test
//!
//! Every line says what the verified test answered ("nolift 1": no lift with a remainder of rank <= 1) and, where
//! known, the least rank.  The verified test must answer 1 exactly when the least rank is 2 or more.
#![forbid(unsafe_code)]

use mm334_verified::lift::check_no_lift;
use mm334_verified::top::mm334_rows;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn rank12(m: &[u16; 12]) -> u32 {
    let mut bas = [0u16; 16];
    let mut rk = 0;
    for &row in m.iter() {
        let mut x = row & 0xfff;
        while x != 0 {
            let h = 15 - x.leading_zeros() as usize;
            if bas[h] == 0 {
                bas[h] = x;
                rk += 1;
                break;
            }
            x ^= bas[h];
        }
    }
    rk
}

fn outer(b: u16, c: u16) -> [u16; 12] {
    let mut m = [0u16; 12];
    for y in 0..12 {
        if (b >> y) & 1 == 1 {
            m[y] = c & 0xfff;
        }
    }
    m
}

/// The target of the terms (a, b, c) plus v (x) M: 108 rows, row 12 x + y.
fn target_of(a: &[u16], b: &[u16], c: &[u16], v: u16, m: &[u16; 12]) -> Vec<u16> {
    let mut ts = vec![0u16; 108];
    for t in 0..a.len() {
        let o = outer(b[t], c[t]);
        for x in 0..9 {
            if (a[t] >> x) & 1 == 1 {
                for y in 0..12 {
                    ts[12 * x + y] ^= o[y];
                }
            }
        }
    }
    for x in 0..9 {
        if (v >> x) & 1 == 1 {
            for y in 0..12 {
                ts[12 * x + y] ^= m[y];
            }
        }
    }
    ts
}

/// The remainder M_0 (the lift with the given first factors) when T minus the terms is v (x) M_0; None otherwise.
fn remainder(ts: &[u16], a: &[u16], b: &[u16], c: &[u16], v: u16) -> Option<[u16; 12]> {
    let mut r: Vec<u16> = ts.to_vec();
    for t in 0..a.len() {
        let o = outer(b[t], c[t]);
        for x in 0..9 {
            if (a[t] >> x) & 1 == 1 {
                for y in 0..12 {
                    r[12 * x + y] ^= o[y];
                }
            }
        }
    }
    let p = (0..9).find(|&x| (v >> x) & 1 == 1)?;
    let mut m = [0u16; 12];
    m.copy_from_slice(&r[12 * p..12 * p + 12]);
    for x in 0..9 {
        for y in 0..12 {
            let want = if (v >> x) & 1 == 1 { m[y] } else { 0 };
            if r[12 * x + y] != want {
                return None;
            }
        }
    }
    Some(m)
}

/// The least rank of M_0 + sum of e_t b_t c_t^T over all e, by a Gray code.
fn least_rank(m0: &[u16; 12], b: &[u16], c: &[u16]) -> u32 {
    let n = b.len();
    let mut m = *m0;
    let mut best = rank12(&m);
    let outs: Vec<[u16; 12]> = (0..n).map(|t| outer(b[t], c[t])).collect();
    for g in 1u64..(1u64 << n) {
        let l = g.trailing_zeros() as usize;
        for y in 0..12 {
            m[y] ^= outs[l][y];
        }
        let r = rank12(&m);
        if r < best {
            best = r;
            if best == 0 {
                break;
            }
        }
    }
    best
}

fn field_list(line: &str, key: &str, stop: &str) -> Vec<u16> {
    let toks: Vec<&str> = line.split_whitespace().collect();
    let mut out = vec![];
    let mut on = false;
    for t in toks {
        if on {
            if t == stop || t == "|" {
                break;
            }
            out.push(t.parse().unwrap());
        } else if t == key {
            on = true;
        }
    }
    out
}

fn sat_lines(path: &str) -> Vec<(Vec<u16>, Vec<u16>, Vec<u16>)> {
    std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .filter(|l| l.starts_with("SAT"))
        .map(|l| (field_list(l, "SAT", "|"), field_list(l, "B", "C"), field_list(l, "C", "|")))
        .collect()
}

fn run_check(ts: &Vec<u16>, v: u16, a: &[u16], b: &[u16], c: &[u16]) -> (bool, f64) {
    let t0 = Instant::now();
    let ok = check_no_lift(ts, v, &a.to_vec(), &b.to_vec(), &c.to_vec(), a.len());
    (ok, t0.elapsed().as_secs_f64())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: lift_v comps COMPLETIONS COMPLINES V | planted COMPLETIONS V SEED | random N R SEED V");
        std::process::exit(2);
    }
    let t334 = mm334_rows();
    match args[1].as_str() {
        "comps" => {
            let sats = sat_lines(&args[2]);
            let v: u16 = args[4].parse().unwrap();
            let (mut n, mut pass, mut bad) = (0, 0, 0);
            for line in std::fs::read_to_string(&args[3]).unwrap().lines().filter(|l| l.starts_with("COMP")) {
                let toks: Vec<&str> = line.split_whitespace().collect();
                let leaf: usize = toks[1].trim_start_matches("leaf").parse().unwrap();
                let a = &sats[leaf - 1].0;
                let b = field_list(line, "B", "C");
                let c = field_list(line, "C", "|");
                if b.len() != a.len() || c.len() != a.len() || remainder(&t334, a, &b, &c, v).is_none() {
                    println!("{} {} | NOT A COMPLETION", toks[0], toks[1]);
                    bad += 1;
                    continue;
                }
                let (ok, dt) = run_check(&t334, v, a, &b, &c);
                n += 1;
                if ok {
                    pass += 1;
                }
                println!("COMP {} {} | nolift {} | {:.4}s", toks[1], toks[2], ok as u8, dt);
            }
            println!("TOTAL comps {} nolift {} not-completions {}", n, pass, bad);
        },
        "planted" => {
            let sats = sat_lines(&args[2]);
            let v: u16 = args[3].parse().unwrap();
            let mut rng = Rng(args[4].parse::<u64>().unwrap() | 1);
            let (mut n, mut agree) = (0, 0);
            for (k, (a, b, c)) in sats.iter().enumerate() {
                for rank in 0..3u32 {
                    // a random lift of the completion and a planted remainder of the given rank
                    let lam = rng.next() & ((1u64 << a.len()) - 1);
                    let a2: Vec<u16> = (0..a.len()).map(|t| if (lam >> t) & 1 == 1 { a[t] ^ v } else { a[t] }).collect();
                    let mut m = [0u16; 12];
                    for _ in 0..rank {
                        let x = 1 + rng.below(4095) as u16;
                        let y = 1 + rng.below(4095) as u16;
                        let o = outer(x, y);
                        for i in 0..12 {
                            m[i] ^= o[i];
                        }
                    }
                    let ts = target_of(&a2, b, c, v, &m);
                    let m0 = remainder(&ts, a, b, c, v).expect("a planted target");
                    let least = least_rank(&m0, b, c);
                    let (ok, dt) = run_check(&ts, v, a, b, c);
                    n += 1;
                    let want = least >= 2;
                    if ok == want {
                        agree += 1;
                    }
                    println!("PLANTED leaf{} rank {} | planted rank {} least {} | nolift {} | {} | {:.4}s", k + 1, rank, rank12(&m), least, ok as u8, if ok == want { "ok" } else { "DIFFER" }, dt);
                }
            }
            println!("TOTAL planted {} agree {}", n, agree);
        },
        "random" => {
            let ncases: usize = args[2].parse().unwrap();
            let r: usize = args[3].parse().unwrap();
            let mut rng = Rng(args[4].parse::<u64>().unwrap() | 1);
            let v: u16 = args[5].parse().unwrap();
            let (mut n, mut agree) = (0, 0);
            let mut by = [[0usize; 2]; 4];
            for case in 0..ncases {
                // second factors from all of F2^12 or from a subspace of dimension 3 or 4
                let sub = rng.below(3);
                let gens: Vec<u16> = (0..(if sub == 0 { 0 } else { 2 + sub as usize })).map(|_| 1 + rng.below(4095) as u16).collect();
                let mut a = vec![];
                let mut b = vec![];
                let mut c = vec![];
                for _ in 0..r {
                    let mut at = 0u16;
                    while at == 0 || at == v {
                        at = 1 + rng.below(511) as u16;
                    }
                    let mut bt = 0u16;
                    while bt == 0 {
                        bt = if gens.is_empty() {
                            1 + rng.below(4095) as u16
                        } else {
                            let mut s = 0u16;
                            for g in gens.iter() {
                                if rng.next() & 1 == 1 {
                                    s ^= g;
                                }
                            }
                            s
                        };
                    }
                    a.push(at);
                    b.push(bt);
                    c.push(1 + rng.below(4095) as u16);
                }
                let kind = rng.below(5);
                let mut m = [0u16; 12];
                if kind == 4 {
                    for i in 0..12 {
                        m[i] = rng.below(4096) as u16;
                    }
                } else {
                    for _ in 0..kind {
                        let o = outer(1 + rng.below(4095) as u16, 1 + rng.below(4095) as u16);
                        for i in 0..12 {
                            m[i] ^= o[i];
                        }
                    }
                }
                let lam = rng.next() & ((1u64 << r) - 1);
                let a2: Vec<u16> = (0..r).map(|t| if (lam >> t) & 1 == 1 { a[t] ^ v } else { a[t] }).collect();
                let ts = target_of(&a2, &b, &c, v, &m);
                let m0 = remainder(&ts, &a, &b, &c, v).expect("a random target");
                let least = least_rank(&m0, &b, &c);
                let (ok, _dt) = run_check(&ts, v, &a, &b, &c);
                n += 1;
                let want = least >= 2;
                if ok == want {
                    agree += 1;
                } else {
                    println!("DIFFER case {} least {} nolift {}", case, least, ok as u8);
                }
                by[least.min(3) as usize][ok as usize] += 1;
            }
            println!(
                "TOTAL random {} agree {} | least 0: {} | least 1: {} | least 2: {} | least >= 3: {} (each: [nolift 0, nolift 1])",
                n,
                agree,
                format!("{:?}", by[0]),
                format!("{:?}", by[1]),
                format!("{:?}", by[2]),
                format!("{:?}", by[3])
            );
        },
        _ => {
            eprintln!("unknown mode");
            std::process::exit(2);
        },
    }
}
