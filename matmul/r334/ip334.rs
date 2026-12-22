// ip334: the coset-profile IP of a point search for <3,3,4> over F2, in the format of Tomar's enumerator lineenum9vr.
//
// The same file that his pipeline writes (search/ip/expand334.py, mkip334.py and mkcand.py raise of the B334 archive,
// doi:10.5281/zenodo.23761132), computed here in Rust from the seeded table alone:
//   'R <L> N 255', the 255 labels (the smallest 9-bit representative of each nonzero coset of span(P)),
//   one row 'C <dim S> <cap> <size> <labels>' for every strict superspace S of span(P) (cap = L - lb(S)),
//   'G <|Stab(P)|>' and one line per element of the stabilizer of P in G0 = {a -> P a Q} (its permutation of the labels).
// The rows are in the order of expand334.py (sorted by the packed reduced echelon basis), the labels of a row in the
// order of its build_cosets, and lb(S) is the seeded bound plus 1 for the raised lines and planes (mkcand.py raise).
//
// Gates: 417,199 subspaces contain P, each in one class; the rows per class and the lb of each class equal the columns
// rows<P> and lb<P> of table_v2.tsv (for L = 25).
//
// usage: ip334 SEEDED_TSV TABLE_V2_TSV POINT_CLASS(707|708) L OUT
// build: rustc --edition 2021 -O -C target-cpu=native ip334.rs -o ip334
use std::collections::HashMap;
use std::io::Write;

const RL: [usize; 10] = [702, 696, 693, 694, 691, 697, 695, 705, 692, 690];
const PL: [usize; 38] = [610, 613, 615, 618, 619, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667,
    668, 669, 670, 671, 672, 673, 674, 675, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687];

fn rank9(v: u32) -> u32 {
    let mut rows: Vec<u32> = (0..3).map(|i| (v >> (3 * i)) & 7).filter(|&r| r != 0).collect();
    let mut rk = 0;
    while let Some(piv) = rows.pop() {
        rk += 1;
        let hb = 31 - piv.leading_zeros();
        rows = rows.into_iter().map(|r| if (r >> hb) & 1 == 1 { r ^ piv } else { r }).filter(|&r| r != 0).collect();
    }
    rk
}

fn mat(v: u32) -> [[u32; 3]; 3] {
    let mut m = [[0; 3]; 3];
    for i in 0..3 { for j in 0..3 { m[i][j] = (v >> (3 * i + j)) & 1; } }
    m
}

fn mask(m: &[[u32; 3]; 3]) -> u16 {
    let mut v = 0u16;
    for i in 0..3 { for j in 0..3 { v |= ((m[i][j] & 1) as u16) << (3 * i + j); } }
    v
}

fn mul(a: &[[u32; 3]; 3], b: &[[u32; 3]; 3]) -> [[u32; 3]; 3] {
    let mut c = [[0; 3]; 3];
    for i in 0..3 { for j in 0..3 { let mut s = 0; for k in 0..3 { s ^= a[i][k] & b[k][j]; } c[i][j] = s; } }
    c
}

fn hb(v: u32) -> u32 { 31 - v.leading_zeros() }

// expand334.py rref: pivots from bit 8 down, full reduction; returns the rank
fn rref(rows: &mut [u32]) -> usize {
    let d = rows.len();
    let mut r = 0;
    for bit in (0..9).rev() {
        let mut piv = None;
        for i in r..d { if (rows[i] >> bit) & 1 == 1 { piv = Some(i); break; } }
        let Some(p) = piv else { continue };
        rows.swap(r, p);
        for i in 0..d { if i != r && (rows[i] >> bit) & 1 == 1 { rows[i] ^= rows[r]; } }
        r += 1;
    }
    r
}

fn in_span(rows: &[u32], mut v: u32) -> bool {
    for &row in rows { if (v >> hb(row)) & 1 == 1 { v ^= row; } }
    v == 0
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    // --assume DIMS (comma-separated): a what-if IP, with the bound of every class of these dimensions one higher
    let mut a = a; let mut assume: Vec<usize> = vec![];
    if let Some(i) = a.iter().position(|x| x == "--assume") { assume = a[i + 1].split(',').map(|x| x.parse().unwrap()).collect(); a.drain(i..i + 2); }
    // --assume-classes c1,c2=B,...: a what-if IP with the bound of a listed class one higher (c) or equal to B (c=B, not
    // below the table's)
    let mut assume_cls: std::collections::HashMap<usize, i64> = Default::default();   // class -> bound, or 0 for one higher
    if let Some(i) = a.iter().position(|x| x == "--assume-classes") {
        assume_cls = a[i + 1].split(',').map(|x| { let mut it = x.split('='); let c: usize = it.next().unwrap().parse().unwrap();
            let b: i64 = it.next().map(|y| y.parse().unwrap()).unwrap_or(0); (c, b) }).collect();
        a.drain(i..i + 2); }
    if a.len() != 6 { eprintln!("usage: ip334 SEEDED_TSV TABLE_V2_TSV POINT_CLASS L OUT [--assume DIMS] [--assume-classes C1,C2=B,..]"); std::process::exit(2); }
    let (seeded_p, table_p, pc, l_len, out_p) = (&a[1], &a[2], a[3].parse::<usize>().unwrap(), a[4].parse::<i64>().unwrap(), &a[5]);
    let pvec: u32 = match pc { 706 => 1, 707 => 10, 708 => 84, _ => panic!("point class 706, 707 or 708") };
    let t0 = std::time::Instant::now();
    // the seeded table
    let txt = std::fs::read_to_string(seeded_p).unwrap();
    let mut lines = txt.lines();
    let hdr: Vec<&str> = lines.next().unwrap().split('\t').collect();
    let col = |n: &str| hdr.iter().position(|h| *h == n).unwrap_or_else(|| panic!("no column {n}"));
    let (ci, cd, cb, cs, c1, c2, c3) = (col("idx"), col("dim"), col("basis"), col("seeded"), col("n1"), col("n2"), col("n3"));
    let mut bases: Vec<Vec<u32>> = vec![]; let mut dims = vec![]; let mut seeded = vec![]; let mut n123 = vec![];
    for (k, ln) in lines.enumerate() {
        let f: Vec<&str> = ln.split('\t').collect();
        assert_eq!(f[ci].parse::<usize>().unwrap(), k);
        let d: usize = f[cd].parse().unwrap();
        let b: Vec<u32> = if d == 0 { vec![] } else { f[cb].split(',').map(|x| x.parse().unwrap()).collect() };
        assert_eq!(b.len(), d);
        bases.push(b); dims.push(d); seeded.push(f[cs].parse::<i64>().unwrap());
        n123.push([f[c1].parse::<i64>().unwrap(), f[c2].parse::<i64>().unwrap(), f[c3].parse::<i64>().unwrap()]);
    }
    let ncls = bases.len();
    assert_eq!(ncls, 710);
    // the class table (gates)
    let ttxt = std::fs::read_to_string(table_p).unwrap();
    let mut tl = ttxt.lines();
    let th: Vec<&str> = tl.next().unwrap().split('\t').collect();
    let tcol = |n: &str| th.iter().position(|h| *h == n).unwrap_or_else(|| panic!("no column {n}"));
    let (trows, tlb) = (tcol(&format!("rows{pc}")), tcol(&format!("lb{pc}")));
    let mut want_rows = vec![0i64; ncls]; let mut want_lb: Vec<Option<i64>> = vec![None; ncls];
    for (k, ln) in tl.enumerate() {
        let f: Vec<&str> = ln.split('\t').collect();
        want_rows[k] = if f[trows] == "-" { 0 } else { f[trows].parse().unwrap() };
        if f[tlb] != "-" && !f[tlb].contains('/') { want_lb[k] = Some(f[tlb].parse().unwrap()); }
    }
    // G0 = GL3 x GL3 acting by a -> P a Q, g = p*168 + q (gl3_mats order: masks 0..511 with det 1)
    let gl: Vec<[[u32; 3]; 3]> = (0u32..512).map(mat).filter(|m| {
        (m[0][0] & (m[1][1] & m[2][2] ^ m[1][2] & m[2][1]) ^ m[0][1] & (m[1][0] & m[2][2] ^ m[1][2] & m[2][0])
            ^ m[0][2] & (m[1][0] & m[2][1] ^ m[1][1] & m[2][0])) == 1
    }).collect();
    assert_eq!(gl.len(), 168);
    let ng = 168 * 168;
    let mut img = vec![0u16; ng * 512];
    for p in 0..168 { for q in 0..168 { let g = p * 168 + q;
        for v in 0..512u32 { img[g * 512 + v as usize] = mask(&mul(&mul(&gl[p], &mat(v)), &gl[q])); } } }
    for g in 0..ng { let mut s: Vec<u16> = img[g * 512..(g + 1) * 512].to_vec(); s.sort(); assert!(s.iter().enumerate().all(|(i, &x)| x as usize == i)); }
    let rk: Vec<u32> = (0u32..512).map(rank9).collect();
    let r = rk[pvec as usize] as usize;
    let nr = (0..512).filter(|&v| rk[v] as usize == r).count() as i64;
    let nout: i64 = (0..ncls).filter(|&c| dims[c] > 0).map(|c| ng as i64 * n123[c][r - 1] / nr).sum();
    // every image g(S) of a class representative that contains P, keyed by its packed reduced echelon basis
    let mut keys: Vec<(u128, u16)> = Vec::with_capacity(nout as usize);
    let mut rows = [0u32; 9];
    for c in 0..ncls { let d = dims[c]; if d == 0 { continue; }
        for g in 0..ng {
            for i in 0..d { rows[i] = img[g * 512 + bases[c][i] as usize] as u32; }
            let rr = rref(&mut rows[..d]); assert_eq!(rr, d);
            if in_span(&rows[..d], pvec) {
                let mut key = 0u128; for i in 0..d { key |= (rows[i] as u128) << (9 * i); }
                keys.push((key, c as u16));
            }
        }
    }
    assert_eq!(keys.len() as i64, nout, "images containing P");
    keys.sort_by_key(|k| k.0);
    let mut subs: Vec<(u128, u16)> = vec![]; let mut incons = 0;
    for (k, c) in keys.iter() {
        if let Some(last) = subs.last() { if last.0 == *k { if last.1 != *c { incons += 1; } continue; } }
        subs.push((*k, *c));
    }
    assert_eq!(incons, 0, "a subspace in two classes");
    assert_eq!(subs.len(), 417199, "subspaces containing P");
    // the quotient map L_P of quotient_map([P]): reduce by P at its top bit, then compress the other bits
    let ptop = hb(pvec);
    let comp: Vec<u32> = (0..9).filter(|&x| x != ptop).collect();
    let lp: Vec<u32> = (0u32..512).map(|mut v| {
        if (v >> ptop) & 1 == 1 { v ^= pvec; }
        let mut out = 0; for (i, &c) in comp.iter().enumerate() { if (v >> c) & 1 == 1 { out |= 1 << i; } } out
    }).collect();
    let mut rep = [0u32; 256];
    for v in (1u32..512).rev() { if lp[v as usize] != 0 { rep[lp[v as usize] as usize] = v; } }
    assert!((1..256).all(|c| rep[c] > 0) && lp[pvec as usize] == 0);
    // the strict superspaces: their nonzero cosets in the order of build_cosets
    let raised: std::collections::HashSet<usize> = RL.iter().chain(PL.iter()).cloned().collect();
    let mut out = std::io::BufWriter::new(std::fs::File::create(out_p).unwrap());
    writeln!(out, "R {l_len} N 255").unwrap();
    writeln!(out, "{}", (1..256).map(|c| rep[c].to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    let mut got_rows = vec![0i64; ncls]; let mut got_lb: HashMap<usize, std::collections::BTreeSet<i64>> = HashMap::new();
    let mut nrows = 0usize; let mut capdist = [0usize; 8]; let mut nlow = 0; let mut nneg = 0;
    let mut inc_count = vec![0usize; 256];
    for &(key, c) in subs.iter() {
        let c = c as usize; let d = dims[c]; if d < 2 { continue; }
        let mut bas = [0u32; 9]; let mut nb = 0;
        for i in 0..d {
            let mut v = lp[((key >> (9 * i)) & 511) as usize];
            for j in 0..nb { if (v >> hb(bas[j])) & 1 == 1 { v ^= bas[j]; } }
            if v != 0 { let p = hb(v); for j in 0..nb { if (bas[j] >> p) & 1 == 1 { bas[j] ^= v; } } bas[nb] = v; nb += 1; }
        }
        assert_eq!(nb, d - 1);
        let mut mem = Vec::with_capacity((1 << nb) - 1);
        for m in 1u32..(1 << nb) { let mut v = 0; for j in 0..nb { if (m >> j) & 1 == 1 { v ^= bas[j]; } } mem.push(v); }
        let cap0 = l_len - seeded[c];
        assert!(cap0 >= 0, "class {c}: seeded bound above L");
        let mut cap = if raised.contains(&c) { nlow += 1; if cap0 - 1 < 0 { nneg += 1; } (cap0 - 1).max(0) } else { cap0 };
        if assume.contains(&d) || assume_cls.get(&c) == Some(&0) { cap = (cap - 1).max(0); }
        if let Some(&b) = assume_cls.get(&c) { if b != 0 { let nc = ((l_len - b) as i64).max(0);
            assert!(nc as i64 <= cap as i64, "class {c}: the bound {b} is below the bound of the table"); cap = nc as _; } }
        got_rows[c] += 1; got_lb.entry(c).or_default().insert(l_len - cap);
        if d == 2 { capdist[(cap as usize).min(7)] += 1; }
        for &m in &mem { inc_count[m as usize] += 1; }
        write!(out, "C {d} {cap} {}", mem.len()).unwrap();
        for &m in &mem { write!(out, " {}", m - 1).unwrap(); }
        writeln!(out).unwrap();
        nrows += 1;
    }
    assert!((2..256).all(|c| inc_count[c] == inc_count[1]), "every coset in the same number of superspaces");
    // the stabilizer of P and its permutations of the labels
    let stab: Vec<usize> = (0..ng).filter(|&g| img[g * 512 + pvec as usize] as u32 == pvec).collect();
    writeln!(out, "G {}", stab.len()).unwrap();
    for &g in &stab {
        let perm: Vec<String> = (1..256).map(|c| (lp[img[g * 512 + rep[c] as usize] as usize] - 1).to_string()).collect();
        writeln!(out, "{}", perm.join(" ")).unwrap();
    }
    out.flush().unwrap();
    // gates against table_v2.tsv
    let mut bad_rows = 0; let mut bad_lb = 0;
    for c in 0..ncls {
        if got_rows[c] != want_rows[c] { bad_rows += 1; if bad_rows <= 5 { eprintln!("class {c}: rows {} want {}", got_rows[c], want_rows[c]); } }
        if let (Some(w), Some(g)) = (want_lb[c], got_lb.get(&c)) {
            if l_len == 25 && (g.len() != 1 || *g.iter().next().unwrap() != w) { bad_lb += 1; if bad_lb <= 5 { eprintln!("class {c}: lb {:?} want {w}", g); } }
        }
    }
    println!("P {pc} (vector {pvec}, rank {r}) L {l_len}: images {} subspaces {} rows {nrows}, group {}, label caps 0..3 {:?}, \
              {nlow} caps lowered ({nneg} at 0), coset incidences {}; rows per class vs table_v2: {} differ; lb vs table_v2: {} \
              differ{}; wrote {out_p} ({:.1}s)",
             keys.len(), subs.len(), stab.len(), &capdist[..4], inc_count[1], bad_rows, bad_lb,
             if l_len == 25 { "" } else { " (lb gate only at L = 25)" }, t0.elapsed().as_secs_f64());
    if !assume.is_empty() || !assume_cls.is_empty() { println!("WHAT-IF: the bounds of the classes of dimensions {:?} one higher and of {} listed classes one higher or as given (not proved by this program)", assume, assume_cls.len()); return; }
    if bad_rows > 0 || bad_lb > 0 { std::process::exit(1); }
}
