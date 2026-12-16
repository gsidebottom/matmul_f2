// Parts of the drivers that read the IP files and find the witnesses of a group: shared by ipenum_v.rs and
// ladder_v.rs.  Not verified.
use ckern_verified::ip_build::{IpFile, IpLayout};
use ckern_verified::ip_entry::GroupWit;
use ckern_verified::ip_spec::IpModel;
use std::collections::HashMap;
use std::fs;

pub fn parse_ints<T: std::str::FromStr>(s: &str) -> Vec<T> {
    s.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<T>().ok()).collect()
}

// The file as ipenum reads it (Tomar's format): "R r N nl", the vectors of the labels, rows "C id cap n l1 .. ln",
// then "G ng" and ng permutations of the labels.  Every row is kept, one-label rows included.  Returns the vectors
// of the labels too.
pub fn read_ip(path: &str) -> (IpFile, Vec<u32>) {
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
pub fn ipenum_lt(e: &[u16]) -> Vec<u16> {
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
pub fn label_order(ip: &IpFile, order_file: &Option<String>, orbit_order: &Option<Vec<usize>>) -> Vec<usize> {
    let nl = ip.nl;
    if let Some(f) = order_file {
        let o: Vec<usize> = parse_ints(&fs::read_to_string(f).expect("cannot read the order file"));
        assert_eq!(o.len(), nl, "the order file must list every label");
        return o;
    }
    if let Some(oo) = orbit_order {
        let mut orbit_of = vec![usize::MAX; nl];
        let mut orbits: Vec<Vec<usize>> = Vec::new();
        for l in 0..nl {
            if orbit_of[l] == usize::MAX {
                let mut orb: Vec<usize> = ip.perms.iter().map(|p| p[l] as usize).collect();
                orb.push(l);
                orb.sort_unstable();
                orb.dedup();
                for &x in orb.iter() {
                    orbit_of[x] = orbits.len();
                }
                orbits.push(orb);
            }
        }
        let mut o = Vec::new();
        let mut used = vec![false; orbits.len()];
        for &i in oo.iter() {
            assert!(i < orbits.len() && !used[i], "bad --orbit-order");
            used[i] = true;
            o.extend(orbits[i].iter().cloned());
        }
        for i in 0..orbits.len() {
            if !used[i] {
                o.extend(orbits[i].iter().cloned());
            }
        }
        return o;
    }
    (0..nl).collect()
}

// ---------------------------------------------------------------- the witnesses of the group (stage 7, not verified)

// GroupWit (src/ip_entry.rs): p, pinv, wit, k, prow, bs, cs, sw

// 3x3 matrices over F2 as 9-bit numbers, bit 3 i + j for entry (i, j)
pub fn mget(m: u16, i: usize, j: usize) -> bool {
    (m >> (3 * i + j)) & 1 == 1
}
pub fn mmul(a: u16, b: u16) -> u16 {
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
pub fn mtr(a: u16) -> u16 {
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
pub fn lin_img(img: &[u16], v: u16) -> u16 {
    let mut s = 0u16;
    for i in 0..img.len() {
        if (v >> i) & 1 == 1 {
            s ^= img[i];
        }
    }
    s
}

// For each group element of the model: the permutation p of the file whose lift it is, its inverse, for each row of
// the file a row of its preimage with the least capacity, and a symmetry of <3,3,3> fixing E that induces p:
// X -> A X B^-1, Y -> B Y, Z -> Z A^-1, or with the transpose X -> A X^T B^-1, with the second factor B Z^T from the
// third and the third Y^T A^-1 from the second (sw).  The maps go to the verified check as ip_sym.rs takes them: the
// functionals prow of the map on the quotient (coordinates of ipenum's lt), and the images bs, cs of the unit vectors.
pub fn group_witnesses(ip: &IpFile, vecs: &[u32], e: &[u16], md: &IpModel, lay: &IpLayout) -> Vec<Option<GroupWit>> {
    let nx = md.nx;
    let nl = ip.nl;
    // the lift of each permutation of the file
    let mut lifts: HashMap<Vec<u16>, usize> = HashMap::new();
    for (p, perm) in ip.perms.iter().enumerate() {
        let lift: Vec<u16> = (0..nx)
            .map(|x| {
                let l = lay.elab[x] as usize;
                (lay.fst[perm[l] as usize] + (x - lay.fst[l])) as u16
            })
            .collect();
        lifts.entry(lift).or_insert(p);
    }
    // the rows: label set -> a row with the least capacity
    let mut rowmap: HashMap<Vec<u16>, (i64, usize)> = HashMap::new();
    for (j, row) in ip.rows.iter().enumerate() {
        let mut s = row.clone();
        s.sort_unstable();
        let c = ip.caps[j];
        rowmap.entry(s).and_modify(|m| if c < m.0 { *m = (c, j) }).or_insert((c, j));
    }
    // E, the labels' cosets, the quotient coordinates (ipenum's lt) and lifts of its unit vectors
    let mut ine = vec![false; 512];
    ine[0] = true;
    for &bv in e.iter() {
        let cur: Vec<usize> = (0..512).filter(|&v| ine[v]).collect();
        for v in cur {
            ine[v ^ bv as usize] = true;
        }
    }
    let mut coset = vec![u16::MAX; 512];
    for (l, &v) in vecs.iter().enumerate() {
        for w in 0..512usize {
            if ine[w] {
                coset[(v as usize) ^ w] = l as u16;
            }
        }
    }
    let lt = ipenum_lt(e);
    let k = (16 - (0..512).map(|v| lt[v]).max().unwrap().leading_zeros()) as usize;
    let mut lift = vec![u16::MAX; k];
    for v in 0..512usize {
        let q = lt[v];
        if q.count_ones() == 1 {
            let i = q.trailing_zeros() as usize;
            if lift[i] == u16::MAX {
                lift[i] = v as u16;
            }
        }
    }
    // GL3 and the symmetries fixing E, by the permutation of the labels they induce
    let id = 0b100_010_001u16;
    let mut inv = vec![0u16; 512];
    let mut gl: Vec<u16> = Vec::new();
    for a in 0..512u16 {
        for b in 0..512u16 {
            if mmul(a, b) == id {
                inv[a as usize] = b;
                gl.push(a);
                break;
            }
        }
    }
    let mut syms: HashMap<Vec<u16>, (u16, u16, bool)> = HashMap::new();
    for &a in gl.iter() {
        for &b in gl.iter() {
            let bi = inv[b as usize];
            for tr in [false, true] {
                let pmap = |x: u16| -> u16 { mmul(mmul(a, if tr { mtr(x) } else { x }), bi) };
                if !e.iter().all(|&v| ine[pmap(v) as usize]) {
                    continue;
                }
                let sigma: Option<Vec<u16>> = vecs.iter().map(|&v| {
                    let c = coset[pmap(v as u16) as usize];
                    if c == u16::MAX { None } else { Some(c) }
                }).collect();
                if let Some(sigma) = sigma {
                    syms.entry(sigma).or_insert((a, b, tr));
                }
            }
        }
    }
    let mut out: Vec<Option<GroupWit>> = Vec::new();
    for g in 0..md.ng {
        let row: Vec<u16> = md.gperm[g * nx..(g + 1) * nx].to_vec();
        let Some(&p) = lifts.get(&row) else {
            out.push(None);
            continue;
        };
        let perm = &ip.perms[p];
        let mut pinv = vec![0u16; nl];
        for (l, &m) in perm.iter().enumerate() {
            pinv[m as usize] = l as u16;
        }
        let mut wit: Vec<usize> = Vec::with_capacity(ip.rows.len());
        let mut ok = true;
        for row in ip.rows.iter() {
            let mut s: Vec<u16> = row.iter().map(|&m| pinv[m as usize]).collect();
            s.sort_unstable();
            match rowmap.get(&s) {
                Some(&(_, i)) => wit.push(i),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        let Some(&(a, b, tr)) = (if ok { syms.get(perm) } else { None }) else {
            out.push(None);
            continue;
        };
        let bi = inv[b as usize];
        let ai = inv[a as usize];
        let m1: Vec<u16> = (0..9).map(|x| mmul(mmul(a, if tr { mtr(1 << x) } else { 1 << x }), bi)).collect();
        let (bs, cs): (Vec<u16>, Vec<u16>) = if tr {
            ((0..9).map(|z| mmul(b, mtr(1 << z))).collect(), (0..9).map(|y| mmul(mtr(1 << y), ai)).collect())
        } else {
            ((0..9).map(|y| mmul(b, 1 << y)).collect(), (0..9).map(|z| mmul(1 << z, ai)).collect())
        };
        // the map on the quotient: column i is the value of the image of the lift of unit vector i; the functional
        // prow[i2] has bit i when column i has bit i2
        let pq: Vec<u16> = (0..k).map(|i| lt[lin_img(&m1, lift[i]) as usize]).collect();
        let prow: Vec<u16> = (0..9)
            .map(|i2| if i2 < k { (0..k).filter(|&i| (pq[i] >> i2) & 1 == 1).fold(0u16, |acc, i| acc | (1 << i)) } else { 0 })
            .collect();
        out.push(Some(GroupWit { p, pinv, wit, k, prow, bs, cs, sw: tr }));
    }
    out
}
