//! The IP files of Tomar's `mkipS9` (and of `ip334`), and the model of the verified search built from one.
//!
//! The file: "R r N n", the n vectors of the labels, rows "C k cap m l1 .. lm" (k: the dimension of the subspace
//! of the row), and "G g" with g permutations of the labels.  The elements of the model are the copies of the
//! labels, in the order of the labels: label l has ub[l] copies, where ub[l] is the least of r and of the
//! capacities of the rows that hold l.

use mm334_verified::ip_bits::{i_set, MSet, INB, IW};
use mm334_verified::ip_spec::{IpModel, NONE};

/// A set of labels (at most 256).
pub type LMask = [u64; 4];

pub struct Ip {
    pub r: usize,
    /// The vector of each label.
    pub vecs: Vec<u32>,
    /// The number of copies of each label, and its first element.
    pub ub: Vec<usize>,
    pub first_el: Vec<usize>,
    /// The rows of more than one label, in the order of the file: the labels, the capacity, the dimension k.
    pub rows_lab: Vec<(Vec<usize>, i64, usize)>,
    /// The permutations of the labels.
    pub perms: Vec<Vec<usize>>,
    /// The label of each element.
    pub elab: Vec<usize>,
}

pub fn read_ip(path: &str) -> Ip {
    let txt = std::fs::read_to_string(path).expect("the IP file");
    let mut lines = txt.lines();
    let head: Vec<&str> = lines.next().unwrap().split_whitespace().collect();
    let (r, n): (usize, usize) = (head[1].parse().unwrap(), head[3].parse().unwrap());
    let vecs: Vec<u32> = lines.next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
    assert_eq!(vecs.len(), n);
    assert!(n <= 256, "more than 256 labels");
    let mut rows_lab: Vec<(Vec<usize>, i64, usize)> = Vec::new();
    let mut ub = vec![r; n];
    let mut perms: Vec<Vec<usize>> = Vec::new();
    while let Some(ln) = lines.next() {
        let f: Vec<&str> = ln.split_whitespace().collect();
        if f.is_empty() {
            continue;
        }
        if f[0] == "C" {
            let k: usize = f[1].parse().unwrap();
            let cap: i64 = f[2].parse().unwrap();
            let m: usize = f[3].parse().unwrap();
            let ls: Vec<usize> = f[4..4 + m].iter().map(|x| x.parse().unwrap()).collect();
            if m == 1 {
                ub[ls[0]] = ub[ls[0]].min(cap.max(0) as usize);
            } else {
                rows_lab.push((ls, cap, k));
            }
        } else if f[0] == "G" {
            let g: usize = f[1].parse().unwrap();
            for _ in 0..g {
                let p: Vec<usize> = lines.next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
                assert_eq!(p.len(), n);
                perms.push(p);
            }
            break;
        } else {
            panic!("a line of the IP file that is not a row: {}", ln);
        }
    }
    for (ls, cap, _) in rows_lab.iter() {
        for &l in ls {
            ub[l] = ub[l].min((*cap).max(0) as usize);
        }
    }
    let mut first_el = vec![0usize; n + 1];
    for l in 0..n {
        first_el[l + 1] = first_el[l] + ub[l];
    }
    let mut elab = vec![0usize; first_el[n]];
    for l in 0..n {
        for k in 0..ub[l] {
            elab[first_el[l] + k] = l;
        }
    }
    Ip { r, vecs, ub, first_el, rows_lab, perms, elab }
}

impl Ip {
    pub fn nx(&self) -> usize {
        self.elab.len()
    }

    /// The labels of row i, as a mask.
    pub fn lmask(&self, i: usize) -> LMask {
        let mut m = [0u64; 4];
        for &l in self.rows_lab[i].0.iter() {
            m[l >> 6] |= 1u64 << (l & 63);
        }
        m
    }

    /// The model of the search.  Row i of the model is row i of `rows_lab`.
    pub fn model(&self) -> IpModel {
        let n = self.vecs.len();
        let nx = self.nx();
        assert!(nx <= INB, "{} elements: more than the sets hold", nx);
        let mut first: MSet = [0u64; IW];
        let mut next = vec![NONE; nx];
        for l in 0..n {
            for k in 0..self.ub[l] {
                let e = self.first_el[l] + k;
                if k == 0 {
                    i_set(&mut first, e);
                }
                if k + 1 < self.ub[l] {
                    next[e] = (e + 1) as u16;
                }
            }
        }
        let mut rows: Vec<MSet> = Vec::new();
        let mut cap: Vec<u8> = Vec::new();
        for (ls, c, _) in self.rows_lab.iter() {
            let mut m: MSet = [0u64; IW];
            for &l in ls {
                for k in 0..self.ub[l] {
                    i_set(&mut m, self.first_el[l] + k);
                }
            }
            // a row with a capacity below 1 has no element here (the bound of each of its labels is 0); the model
            // wants capacities of at least 1
            assert!(*c >= 1 || m.iter().all(|w| *w == 0));
            rows.push(m);
            cap.push((*c).clamp(1, 255) as u8);
        }
        // the group on the elements, without the identity and without repeats
        let mut gp: Vec<Vec<u16>> = Vec::new();
        for p in self.perms.iter() {
            let mut g = vec![0u16; nx];
            for l in 0..n {
                assert!(self.ub[p[l]] == self.ub[l], "a permutation of the group that does not keep the bounds of the labels");
                for k in 0..self.ub[l] {
                    g[self.first_el[l] + k] = (self.first_el[p[l]] + k) as u16;
                }
            }
            let id = (0..nx).all(|e| g[e] as usize == e);
            if !id && !gp.contains(&g) {
                gp.push(g);
            }
        }
        let ng = gp.len();
        let mut gperm: Vec<u16> = Vec::with_capacity(ng * nx);
        let mut gsuf: Vec<u16> = vec![NONE; ng * nx];
        for (gi, g) in gp.iter().enumerate() {
            gperm.extend_from_slice(g);
            let mut best = NONE;
            for e in (0..nx).rev() {
                gsuf[gi * nx + e] = best;
                best = best.min(g[e]);
            }
        }
        let mut above: Vec<MSet> = Vec::new();
        let mut pool0: MSet = [0u64; IW];
        for e in 0..nx {
            i_set(&mut pool0, e);
        }
        for u in 0..nx {
            let mut m: MSet = [0u64; IW];
            for x in u + 1..nx {
                i_set(&mut m, x);
            }
            above.push(m);
        }
        IpModel { r: self.r, nx, first, next, rows, cap, ng, gperm, gsuf, above, pool0 }
    }
}

/// The IP file as the verified entry takes it (`IpFile` of ip_build.rs: every row of the file with its capacity,
/// the rows of one label included, and the permutations), the vector of each label, and for each row the number k
/// of its line.
pub fn read_ipfile(path: &str) -> (mm334_verified::ip_build::IpFile, Vec<u32>, Vec<usize>) {
    let txt = std::fs::read_to_string(path).expect("the IP file");
    let mut lines = txt.lines();
    let head: Vec<&str> = lines.next().unwrap().split_whitespace().collect();
    let (r, n): (usize, usize) = (head[1].parse().unwrap(), head[3].parse().unwrap());
    let vecs: Vec<u32> = lines.next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
    assert_eq!(vecs.len(), n);
    let mut rows: Vec<Vec<u16>> = Vec::new();
    let mut caps: Vec<i64> = Vec::new();
    let mut ks: Vec<usize> = Vec::new();
    let mut perms: Vec<Vec<u16>> = Vec::new();
    while let Some(ln) = lines.next() {
        let f: Vec<&str> = ln.split_whitespace().collect();
        if f.is_empty() {
            continue;
        }
        if f[0] == "C" {
            let m: usize = f[3].parse().unwrap();
            ks.push(f[1].parse().unwrap());
            caps.push(f[2].parse().unwrap());
            rows.push(f[4..4 + m].iter().map(|x| x.parse().unwrap()).collect());
        } else if f[0] == "G" {
            let g: usize = f[1].parse().unwrap();
            for _ in 0..g {
                let p: Vec<u16> = lines.next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
                assert_eq!(p.len(), n);
                perms.push(p);
            }
            break;
        } else {
            panic!("a line of the IP file that is not a row: {}", ln);
        }
    }
    (mm334_verified::ip_build::IpFile { r, nl: n, rows, caps, perms }, vecs, ks)
}

impl Ip {
    /// The IP of the oracle from the model that the verified code built: the rows of the model, in its order, as
    /// lists of labels.  `kof` gives the number k of a row from its labels (the lookahead reads only the rows with a
    /// large k).
    pub fn from_model(md: &IpModel, lay: &mm334_verified::ip_build::IpLayout, nl: usize, kof: &dyn Fn(&[usize]) -> usize) -> Ip {
        let nx = md.nx;
        let elab: Vec<usize> = lay.elab.iter().map(|&l| l as usize).collect();
        let ub: Vec<usize> = lay.ub.iter().map(|&u| u as usize).collect();
        let mut first_el: Vec<usize> = lay.fst.clone();
        first_el.push(nx);
        let mut rows_lab: Vec<(Vec<usize>, i64, usize)> = Vec::new();
        for (i, m) in md.rows.iter().enumerate() {
            let mut ls: Vec<usize> = Vec::new();
            for x in 0..nx {
                if (m[x >> 6] >> (x & 63)) & 1 == 1 && ls.last() != Some(&elab[x]) {
                    ls.push(elab[x]);
                }
            }
            let k = kof(&ls);
            rows_lab.push((ls, md.cap[i] as i64, k));
        }
        Ip { r: md.r, vecs: vec![0; nl], ub, first_el, rows_lab, perms: Vec::new(), elab }
    }
}
