//! The gate of stage S1 (PLAN_334.md): the verified base on <3,3,4>, compared with facts that do not come from it.
//!
//!   s1_gate SEEDED_TSV [CLASS QS_FILE LQ_FILE]...
//!
//! 1. `check_sym` (ip_sym.rs, verified: true only for a symmetry of the target) on <3,3,4>:
//!    - accepts a -> P a Q with b -> Q^-1 b, c -> c P^-1 for 40 pairs (P, Q) of invertible 3x3 matrices;
//!    - accepts b -> b R, c -> R^-1 c for 20 invertible 4x4 matrices R (the symmetry of the completion search);
//!    - accepts the transposition (a, b, c) -> (a^T, c^T, b^T) with the swap, alone and after a pair (P, Q);
//!    - rejects the maps of the transposition without the swap, a pair (P, Q) with Q in place of Q^-1, and a
//!      singular P.
//!    A wrong port of the dimensions or of the coordinates (x = 3 i + j, y = 4 j + k, z = 3 k + i) fails here.
//! 2. For each CLASS: the functionals of the map modulo S (`quot_functionals`), the rows of the quotient of
//!    <3,3,4> (`quot_rows`) and the image of every nonzero 3x3 matrix (`qval_exec`) against the files of
//!    ../leafq.py: QS_FILE, the target T mod S as lines "x y z", and LQ_FILE, its instance file for the 511
//!    "leaves" of one label each (line a: the coset coordinates of the matrix a).
//!
//! Every line starts with "ok" or "FAIL"; the last line is "S1 GATE PASSED" or "S1 GATE FAILED".
#![forbid(unsafe_code)]

use mm334_verified::ip_sym::check_sym;
use mm334_verified::quo::{quot_functionals, quot_rows, qval_exec};
use mm334_verified::top::mm334_rows;

/// A small generator of test matrices (not a part of any proof).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

type Mat = Vec<Vec<u8>>;

fn mat_mul(a: &Mat, b: &Mat) -> Mat {
    let n = a.len();
    let m = b[0].len();
    let mut r = vec![vec![0u8; m]; n];
    for i in 0..n {
        for j in 0..m {
            let mut v = 0u8;
            for k in 0..b.len() {
                v ^= a[i][k] & b[k][j];
            }
            r[i][j] = v;
        }
    }
    r
}

fn identity(n: usize) -> Mat {
    (0..n).map(|i| (0..n).map(|j| (i == j) as u8).collect()).collect()
}

/// The inverse over F2 by Gauss-Jordan, or None.
fn inverse(a: &Mat) -> Option<Mat> {
    let n = a.len();
    let mut m = a.clone();
    let mut e = identity(n);
    for col in 0..n {
        let pv = (col..n).find(|&r| m[r][col] == 1)?;
        m.swap(col, pv);
        e.swap(col, pv);
        for r in 0..n {
            if r != col && m[r][col] == 1 {
                for c in 0..n {
                    m[r][c] ^= m[col][c];
                    e[r][c] ^= e[col][c];
                }
            }
        }
    }
    Some(e)
}

fn random_mat(rng: &mut Rng, n: usize) -> Mat {
    (0..n).map(|_| (0..n).map(|_| (rng.next() >> 20) as u8 & 1).collect()).collect()
}

fn random_invertible(rng: &mut Rng, n: usize) -> (Mat, Mat) {
    loop {
        let m = random_mat(rng, n);
        if let Some(inv) = inverse(&m) {
            return (m, inv);
        }
    }
}

/// The nine functionals of a -> P a Q: entry (i, j) of P a Q is the sum of a_uv over the u, v with P_iu Q_vj = 1.
fn prow_pq(p: &Mat, q: &Mat) -> Vec<u16> {
    let mut prow = vec![0u16; 9];
    for i in 0..3 {
        for j in 0..3 {
            for u in 0..3 {
                for v in 0..3 {
                    if p[i][u] & q[v][j] == 1 {
                        prow[3 * i + j] |= 1 << (3 * u + v);
                    }
                }
            }
        }
    }
    prow
}

/// The images of the twelve unit vectors under b -> L b R, for b a 3x4 matrix (bit 4 j + k is entry (j, k)).
fn bs_lr(l: &Mat, r: &Mat) -> Vec<u16> {
    let mut bs = vec![0u16; 12];
    for j in 0..3 {
        for k in 0..4 {
            for u in 0..3 {
                for v in 0..4 {
                    if l[u][j] & r[k][v] == 1 {
                        bs[4 * j + k] |= 1 << (4 * u + v);
                    }
                }
            }
        }
    }
    bs
}

/// The images of the twelve unit vectors under c -> L c R, for c a 4x3 matrix (bit 3 k + i is entry (k, i)).
fn cs_lr(l: &Mat, r: &Mat) -> Vec<u16> {
    let mut cs = vec![0u16; 12];
    for k in 0..4 {
        for i in 0..3 {
            for u in 0..4 {
                for v in 0..3 {
                    if l[u][k] & r[i][v] == 1 {
                        cs[3 * k + i] |= 1 << (3 * u + v);
                    }
                }
            }
        }
    }
    cs
}

fn transpose(a: &Mat) -> Mat {
    (0..a[0].len()).map(|j| (0..a.len()).map(|i| a[i][j]).collect()).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut fail = false;
    let mut say = |ok: bool, what: String| {
        println!("{} {}", if ok { "ok  " } else { "FAIL" }, what);
        if !ok {
            fail = true;
        }
    };
    let ts = mm334_rows();
    let ones: u32 = ts.iter().map(|r| r.count_ones()).sum();
    say(ts.len() == 108 && ones == 36, format!("the target <3,3,4>: {} rows, {} entries", ts.len(), ones));
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let i3 = identity(3);
    let i4 = identity(4);

    // 1a. a -> P a Q, b -> Q^-1 b, c -> c P^-1
    let mut n_ok = 0;
    for _ in 0..40 {
        let (p, pi) = random_invertible(&mut rng, 3);
        let (q, qi) = random_invertible(&mut rng, 3);
        if check_sym(&ts, 9, &prow_pq(&p, &q), &bs_lr(&qi, &i4), &cs_lr(&i4, &pi), false) {
            n_ok += 1;
        }
    }
    say(n_ok == 40, format!("check_sym accepts a -> P a Q for {n_ok} of 40 pairs (P, Q)"));

    // 1b. b -> b R, c -> R^-1 c
    let mut n_ok = 0;
    for _ in 0..20 {
        let (r, ri) = random_invertible(&mut rng, 4);
        if check_sym(&ts, 9, &prow_pq(&i3, &i3), &bs_lr(&i3, &r), &cs_lr(&ri, &i3), false) {
            n_ok += 1;
        }
    }
    say(n_ok == 20, format!("check_sym accepts b -> b R, c -> R^-1 c for {n_ok} of 20 matrices R"));

    // 1c. the transposition: a -> a^T; the new second factor is c^T, the new third factor is b^T
    let tr_prow: Vec<u16> = (0..9).map(|x| 1u16 << (3 * (x % 3) + x / 3)).collect();
    // the image of the unit third factor e_z, z = 3 k + i (entry (k, i)), is the second factor with entry (i, k)
    let tr_bs: Vec<u16> = (0..12).map(|z| 1u16 << (4 * (z % 3) + z / 3)).collect();
    // the image of the unit second factor e_y, y = 4 j + k (entry (j, k)), is the third factor with entry (k, j)
    let tr_cs: Vec<u16> = (0..12).map(|y| 1u16 << (3 * (y % 4) + y / 4)).collect();
    say(check_sym(&ts, 9, &tr_prow, &tr_bs, &tr_cs, true), "check_sym accepts the transposition with the swap".to_string());
    say(!check_sym(&ts, 9, &tr_prow, &tr_bs, &tr_cs, false), "check_sym rejects the maps of the transposition without the swap".to_string());
    say(!check_sym(&ts, 9, &tr_prow, &bs_lr(&i3, &i4), &cs_lr(&i4, &i3), false), "check_sym rejects a -> a^T with b and c kept".to_string());

    // 1d. the transposition after a pair (P, Q): a -> (P a Q)^T = Q^T a^T P^T.  The pair gives (b, c) ->
    // (Q^-1 b, c P^-1); the transposition then gives the second factor (c P^-1)^T = P^-T c^T and the third
    // factor (Q^-1 b)^T = b^T Q^-T.
    let mut n_ok = 0;
    for _ in 0..20 {
        let (p, pi) = random_invertible(&mut rng, 3);
        let (q, qi) = random_invertible(&mut rng, 3);
        let prow = prow_pq(&p, &q);
        let prow_t: Vec<u16> = (0..9).map(|x| prow[3 * (x % 3) + x / 3]).collect();
        // images of the unit third factors: e_z = E_ki -> P^-T (E_ki)^T = P^-T E_ik, a 3x4 matrix
        let pit = transpose(&pi);
        let qit = transpose(&qi);
        let bs: Vec<u16> = (0..12)
            .map(|z| {
                let (k, i) = (z / 3, z % 3);
                let mut v = 0u16;
                for u in 0..3 {
                    if pit[u][i] == 1 {
                        v |= 1 << (4 * u + k);
                    }
                }
                v
            })
            .collect();
        // images of the unit second factors: e_y = E_jk -> (E_jk)^T Q^-T = E_kj Q^-T, a 4x3 matrix
        let cs: Vec<u16> = (0..12)
            .map(|y| {
                let (j, k) = (y / 4, y % 4);
                let mut v = 0u16;
                for w in 0..3 {
                    if qit[j][w] == 1 {
                        v |= 1 << (3 * k + w);
                    }
                }
                v
            })
            .collect();
        if check_sym(&ts, 9, &prow_t, &bs, &cs, true) {
            n_ok += 1;
        }
    }
    say(n_ok == 20, format!("check_sym accepts the transposition after a -> P a Q for {n_ok} of 20 pairs"));

    // 1e. wrong maps
    let mut n_rej = 0;
    let mut n_try = 0;
    while n_try < 20 {
        let (p, pi) = random_invertible(&mut rng, 3);
        let (q, qi) = random_invertible(&mut rng, 3);
        if q == qi {
            continue;
        }
        n_try += 1;
        if !check_sym(&ts, 9, &prow_pq(&p, &q), &bs_lr(&q, &i4), &cs_lr(&i4, &pi), false) {
            n_rej += 1;
        }
    }
    say(n_rej == 20, format!("check_sym rejects b -> Q b in place of b -> Q^-1 b for {n_rej} of 20 pairs"));
    let sing: Mat = vec![vec![1, 0, 0], vec![0, 1, 0], vec![1, 1, 0]];
    say(!check_sym(&ts, 9, &prow_pq(&sing, &i3), &bs_lr(&i3, &i4), &cs_lr(&i4, &i3), false), "check_sym rejects a singular P".to_string());

    // 2. the quotients against the files of leafq.py
    let mut basis_of = std::collections::HashMap::new();
    if args.len() > 1 {
        let text = std::fs::read_to_string(&args[1]).expect("the seeded table");
        for ln in text.lines().skip(1) {
            let f: Vec<&str> = ln.split('\t').collect();
            let c: usize = f[0].parse().unwrap();
            let b: Vec<u16> = f[2].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect();
            basis_of.insert(c, b);
        }
    }
    let mut i = 2;
    while i + 2 < args.len() {
        let c: usize = args[i].parse().unwrap();
        let e = basis_of.get(&c).expect("a class of the table").clone();
        let (fx, k) = quot_functionals(&e);
        let rows = quot_rows(&fx, k);
        let mut mine: Vec<(usize, usize, usize)> = Vec::new();
        for x in 0..9 {
            for y in 0..12 {
                for z in 0..12 {
                    if (rows[12 * x + y] >> z) & 1 == 1 {
                        mine.push((x, y, z));
                    }
                }
            }
        }
        let mut his: Vec<(usize, usize, usize)> = std::fs::read_to_string(&args[i + 1])
            .expect("the target file")
            .lines()
            .map(|ln| {
                let v: Vec<usize> = ln.split_whitespace().map(|s| s.parse().unwrap()).collect();
                (v[0], v[1], v[2])
            })
            .collect();
        his.sort();
        say(k == 9 - e.len() && mine == his, format!("class {c}: {k} functionals, the quotient of <3,3,4> has the {} entries of leafq.py", mine.len()));
        let lq: Vec<u16> = std::fs::read_to_string(&args[i + 2])
            .expect("the instance file")
            .lines()
            .map(|ln| ln.split(':').nth(1).unwrap().trim().parse().unwrap())
            .collect();
        let mut same = lq.len() == 511;
        let mut zero = 0;
        for a in 1..512u16 {
            let v = qval_exec(&fx, k, a);
            if v == 0 {
                zero += 1;
            }
            if same && v != lq[a as usize - 1] {
                same = false;
            }
        }
        say(same && zero + 1 == 1 << e.len(), format!("class {c}: the images of the 511 nonzero matrices are those of leafq.py ({zero} of them 0)"));
        i += 3;
    }
    println!("{}", if fail { "S1 GATE FAILED" } else { "S1 GATE PASSED" });
    if fail {
        std::process::exit(1);
    }
}
