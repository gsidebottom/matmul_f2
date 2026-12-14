// Prototype (stage 7, not verified): does each permutation of an IP file's group keep the rows with their
// capacities, and is it the action on the labels (the nonzero cosets of E) of a symmetry of <3,3,3> that fixes E?
// The symmetries tried: X -> A X B^-1 and X -> A X^T B^-1 for A, B in GL3(F2), on the first factor; the second and
// third factors follow (B Y, Z A^-1; with the transpose, B Z^T from the third and Y^T A^-1 from the second).  For
// each permutation found, the symmetry is checked on <3,3,3> and on its quotient by E.
//   ipgroup IPFILE --E e1,e2,...
use ckern_verified::ip_build::IpFile;
use std::collections::HashMap;
use std::env;
use std::fs;
use std::time::Instant;

fn parse_ints<T: std::str::FromStr>(s: &str) -> Vec<T> {
    s.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<T>().ok()).collect()
}

// The file as ipenum reads it (Tomar's format): "R r N nl", the vectors of the labels, rows "C id cap n l1 .. ln",
// then "G ng" and ng permutations of the labels.  Every row is kept, one-label rows included.  Returns the vectors
// of the labels too.
fn read_ip(path: &str) -> (IpFile, Vec<u32>) {
    let txt = fs::read_to_string(path).expect("cannot read the IP file");
    let mut it = txt.lines();
    let head: Vec<&str> = it.next().unwrap().split_whitespace().collect();
    assert!(head.len() == 4 && head[0] == "R" && head[2] == "N", "first line must be: R <size> N <labels>");
    let r: usize = head[1].parse().unwrap();
    let nl: usize = head[3].parse().unwrap();
    let vecs: Vec<u32> = parse_ints(it.next().unwrap());
    assert_eq!(vecs.len(), nl);
    let mut rows: Vec<Vec<u16>> = Vec::new();
    let mut caps: Vec<i64> = Vec::new();
    let mut perms: Vec<Vec<u16>> = Vec::new();
    while let Some(line) = it.next() {
        if line.starts_with("C ") {
            let v: Vec<i64> = parse_ints(&line[2..]);
            let (cap, n) = (v[1], v[2] as usize);
            assert_eq!(v.len(), 3 + n);
            let ls: Vec<u16> = v[3..]
                .iter()
                .map(|&x| {
                    assert!((0..=u16::MAX as i64).contains(&x), "a label out of range");
                    x as u16
                })
                .collect();
            rows.push(ls);
            caps.push(cap);
        } else if line.starts_with("G ") {
            let ng_file: usize = line[2..].trim().parse().unwrap();
            for _ in 0..ng_file {
                let p: Vec<u16> = parse_ints(it.next().unwrap());
                assert_eq!(p.len(), nl);
                perms.push(p);
            }
            break;
        } else if !line.trim().is_empty() {
            panic!("unknown line in the IP file");
        }
    }
    (IpFile { r, nl, rows, caps, perms }, vecs)
}

// ipenum's table lt with --E (classes/ipenum.rs, main): a reduced basis of E, the coordinates outside its pivots,
// and lt[a] = those coordinates of a reduced by the basis.  Only to check the values of the verified setup.
fn ipenum_lt(e: &[u16]) -> Vec<u16> {
    let mut lt: Vec<u16> = (0..512u16).collect();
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
    lt
}

// ipenum's order of the labels: the order file, or the orbits in the order given (ipenum's --orbit-order: the
// orbit of a label is the set of its images under the listed group elements), or 0 .. nl - 1.

fn mget(m: u16, i: usize, j: usize) -> bool {
    (m >> (3 * i + j)) & 1 == 1
}
fn mmul(a: u16, b: u16) -> u16 {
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
const ID: u16 = 0b100_010_001;
// row y of slice x of <3,3,3> (top.rs mm3_row): x = 3i + j, y = 3j + k, bit z = 3k + i
fn mm3_row(x: usize, y: usize) -> u16 {
    if x % 3 == y / 3 { 1 << (3 * (y % 3) + x / 3) } else { 0 }
}
// the tensor as a set of 729 bits: bit (x, y, z) at 81 x + 9 y + z
fn tensor_of_rows(rows: &[u16], nx: usize) -> Vec<bool> {
    let mut t = vec![false; 729];
    for x in 0..nx {
        for y in 0..9 {
            for z in 0..9 {
                if (rows[9 * x + y] >> z) & 1 == 1 {
                    t[81 * x + 9 * y + z] = true;
                }
            }
        }
    }
    t
}
// (m1 (x) m2 (x) m3) applied to a tensor given by its bits, each map by the images of the unit vectors; with swap,
// the second factor of the image comes from the third of the tensor and the third from the second
fn transform(t: &[bool], m1: &[u16], m2: &[u16], m3: &[u16], swap: bool) -> Vec<bool> {
    let mut o = vec![false; 729];
    for x in 0..9 {
        for y in 0..9 {
            for z in 0..9 {
                if !t[81 * x + 9 * y + z] {
                    continue;
                }
                let (u1, u2, u3) = if swap { (m1[x], m2[z], m3[y]) } else { (m1[x], m2[y], m3[z]) };
                for a in 0..9 {
                    if (u1 >> a) & 1 == 0 { continue; }
                    for b in 0..9 {
                        if (u2 >> b) & 1 == 0 { continue; }
                        for c in 0..9 {
                            if (u3 >> c) & 1 == 1 {
                                o[81 * a + 9 * b + c] ^= true;
                            }
                        }
                    }
                }
            }
        }
    }
    o
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let path = &args[1];
    let mut e: Vec<u16> = Vec::new();
    let mut i = 2;
    while i < args.len() {
        if args[i] == "--E" {
            i += 1;
            e = args[i].split(',').map(|t| t.trim().parse::<u16>().unwrap()).collect();
        }
        i += 1;
    }
    let t0 = Instant::now();
    let (ip, vecs) = read_ip(path);
    // E's span, the cosets of the labels
    let mut ine = vec![false; 512];
    ine[0] = true;
    for &b in e.iter() {
        let cur: Vec<usize> = (0..512).filter(|&v| ine[v]).collect();
        for v in cur {
            ine[v ^ b as usize] = true;
        }
    }
    let mut coset = vec![u16::MAX; 512];
    for (l, &v) in vecs.iter().enumerate() {
        for w in 0..512usize {
            if ine[w] {
                let u = (v as usize) ^ w;
                assert!(coset[u] == u16::MAX || coset[u] == l as u16, "two labels in one coset");
                coset[u] = l as u16;
            }
        }
    }
    // GL3 and the inverses
    let mut inv = vec![0u16; 512];
    let mut gl: Vec<u16> = Vec::new();
    for a in 0..512u16 {
        for b in 0..512u16 {
            if mmul(a, b) == ID {
                inv[a as usize] = b;
                gl.push(a);
                break;
            }
        }
    }
    assert_eq!(gl.len(), 168);
    // every symmetry that fixes E and maps the labels onto the labels: its permutation of the labels
    let mut found: HashMap<Vec<u16>, (u16, u16, bool)> = HashMap::new();
    let ebasis: Vec<u16> = e.clone();
    for &a in gl.iter() {
        for &b in gl.iter() {
            let bi = inv[b as usize];
            for tr in [false, true] {
                let p = |x: u16| -> u16 { mmul(mmul(a, if tr { mtr(x) } else { x }), bi) };
                if !ebasis.iter().all(|&v| ine[p(v) as usize]) {
                    continue;
                }
                let mut sigma: Vec<u16> = Vec::with_capacity(ip.nl);
                let mut ok = true;
                for &v in vecs.iter() {
                    let c = coset[p(v as u16) as usize];
                    if c == u16::MAX {
                        ok = false;
                        break;
                    }
                    sigma.push(c);
                }
                if ok {
                    found.entry(sigma).or_insert((a, b, tr));
                }
            }
        }
    }
    let t_search = t0.elapsed().as_secs_f64();
    // the rows: label sets (sorted) -> the least capacity
    let mut rowmap: HashMap<Vec<u16>, i64> = HashMap::new();
    for (j, row) in ip.rows.iter().enumerate() {
        let mut s = row.clone();
        s.sort_unstable();
        let c = ip.caps[j];
        rowmap.entry(s).and_modify(|m| if c < *m { *m = c }).or_insert(c);
    }
    let lt = ipenum_lt(&e);
    let k = (0..512).map(|v| lt[v]).max().unwrap().max(1);
    let kbits = 16 - k.leading_zeros() as usize;
    // the quotient target: slice i (i < k) is the sum of the slices x with bit i of lt[1 << x]
    let mut tq = vec![0u16; 81];
    for i in 0..kbits {
        for x in 0..9 {
            if (lt[1 << x] >> i) & 1 == 1 {
                for y in 0..9 {
                    tq[9 * i + y] ^= mm3_row(x, y);
                }
            }
        }
    }
    let tq_bits = tensor_of_rows(&tq, 9);
    let mut t_rows = vec![0u16; 81];
    for x in 0..9 {
        for y in 0..9 {
            t_rows[9 * x + y] = mm3_row(x, y);
        }
    }
    let t_bits = tensor_of_rows(&t_rows, 9);
    // lifts of the unit vectors of the quotient
    let mut lift = vec![u16::MAX; kbits];
    for v in 0..512usize {
        let q = lt[v];
        if q.count_ones() == 1 {
            let i = q.trailing_zeros() as usize;
            if lift[i] == u16::MAX {
                lift[i] = v as u16;
            }
        }
    }
    let (mut n_sym, mut n_t, mut n_rows, mut n_full, mut n_quot, mut n_vals) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let mut bad_rows_example: Option<(usize, usize)> = None;
    for (pi, perm) in ip.perms.iter().enumerate() {
        // rows: for each row j, the preimage of its labels is a row with at most its capacity
        let mut pinv = vec![0u16; ip.nl];
        for (l, &m) in perm.iter().enumerate() {
            pinv[m as usize] = l as u16;
        }
        let mut rows_ok = true;
        for (j, row) in ip.rows.iter().enumerate() {
            let mut s: Vec<u16> = row.iter().map(|&m| pinv[m as usize]).collect();
            s.sort_unstable();
            match rowmap.get(&s) {
                Some(&c) if c <= ip.caps[j] => {}
                _ => {
                    rows_ok = false;
                    if bad_rows_example.is_none() {
                        bad_rows_example = Some((pi, j));
                    }
                    break;
                }
            }
        }
        if rows_ok {
            n_rows += 1;
        }
        if let Some(&(a, b, tr)) = found.get(perm) {
            n_sym += 1;
            if tr {
                n_t += 1;
            }
            let bi = inv[b as usize];
            let ai = inv[a as usize];
            let m1: Vec<u16> = (0..9).map(|x| mmul(mmul(a, if tr { mtr(1 << x) } else { 1 << x }), bi)).collect();
            let (m2, m3): (Vec<u16>, Vec<u16>) = if tr {
                ((0..9).map(|z| mmul(b, mtr(1 << z))).collect(), (0..9).map(|y| mmul(mtr(1 << y), ai)).collect())
            } else {
                ((0..9).map(|y| mmul(b, 1 << y)).collect(), (0..9).map(|z| mmul(1 << z, ai)).collect())
            };
            if transform(&t_bits, &m1, &m2, &m3, tr) == t_bits {
                n_full += 1;
            }
            // the map on the quotient: unit vector i -> the value of the image of its lift
            let pq: Vec<u16> = (0..9).map(|i| if i < kbits { lt[(m1_apply(&m1, lift[i])) as usize] } else { 0 }).collect();
            if transform(&tq_bits, &pq, &m2, &m3, tr) == tq_bits {
                n_quot += 1;
            }
            // the values: the image of the value of each label is the value of its image
            if (0..ip.nl).all(|l| m1_apply(&pq, lt[vecs[l] as usize]) == lt[vecs[perm[l] as usize] as usize]) {
                n_vals += 1;
            }
        }
    }
    println!(
        "{}: labels {}, rows {}, perms {}; symmetries fixing E that map labels to labels: {} distinct permutations ({:.2} s); perms keeping the rows: {}; perms with a symmetry: {} ({} with the transpose); symmetry of <3,3,3>: {}; of the quotient: {}; values mapped: {}; {:.2} s{}",
        path, ip.nl, ip.rows.len(), ip.perms.len(), found.len(), t_search, n_rows, n_sym, n_t, n_full, n_quot, n_vals,
        t0.elapsed().as_secs_f64(),
        match bad_rows_example { Some((p, j)) => format!("; first row not kept: perm {} row {}", p, j), None => String::new() }
    );
}

fn m1_apply(img: &[u16], v: u16) -> u16 {
    let mut s = 0u16;
    for i in 0..img.len() {
        if (v >> i) & 1 == 1 {
            s ^= img[i];
        }
    }
    s
}
