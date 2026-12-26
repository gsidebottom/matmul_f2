//! The symmetries of <3,3,4> on the first factors, and the witnesses that a raise takes (not verified: the
//! verified crate checks every witness before it uses it).
//!
//! A first factor is a 3x3 matrix over F2, bit 3 i + j for entry (i, j).  A symmetry `G` is a -> P a Q, or with the
//! transposition a -> P a^T Q.  The second and third factors go with it: b -> Q^-1 b and c -> c P^-1, or with the
//! transposition the new second factor is Q^-1 c^T and the new third factor is b^T P^-1 (the swap).
//!
//! `Classes` knows the class of every subspace of the first factors under the maps a -> P a Q (Tomar's 710
//! classes), with a map onto the representative of the class.  It is made by a search over the orbits of the
//! representatives; `Classes::new` checks the number of subspaces of each dimension that it reached.

use mm334_verified::ip_build::{IpFile, IpLayout};
use mm334_verified::ip_entry::GroupWit;
use mm334_verified::ip_spec::IpModel;
use mm334_verified::ladder::SymW;
use mm334_verified::qmap::QMap;
use mm334_verified::quo::qval_exec;
use std::collections::HashMap;

/// The identity matrix.
pub const ID3: u16 = 0b100_010_001;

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

/// The invertible 3x3 matrices, and the inverse of each (0 for a singular matrix).
pub struct Gl3 {
    pub list: Vec<u16>,
    pub inv: Vec<u16>,
}

impl Gl3 {
    pub fn new() -> Gl3 {
        let mut inv = vec![0u16; 512];
        let mut list: Vec<u16> = Vec::new();
        for a in 0..512u16 {
            for b in 0..512u16 {
                if mmul(a, b) == ID3 {
                    inv[a as usize] = b;
                    list.push(a);
                    break;
                }
            }
        }
        assert_eq!(list.len(), 168);
        Gl3 { list, inv }
    }
}

/// A symmetry on the first factors: a -> P a Q, or a -> P a^T Q.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct G {
    pub p: u16,
    pub q: u16,
    pub tr: bool,
}

impl G {
    pub fn act(&self, v: u16) -> u16 {
        mmul(mmul(self.p, if self.tr { mtr(v) } else { v }), self.q)
    }

    /// The symmetry as the verified check takes it: the nine functionals of the map on the first factors (prow[y]
    /// has bit x when the image of the unit vector x has bit y), the images of the unit second and third factors,
    /// and the swap.
    pub fn symw(&self, gl: &Gl3) -> SymW {
        let mut prow = vec![0u16; 9];
        for x in 0..9 {
            let img = self.act(1 << x);
            for y in 0..9 {
                if (img >> y) & 1 == 1 {
                    prow[y] |= 1 << x;
                }
            }
        }
        let pi = gl.inv[self.p as usize];
        let qi = gl.inv[self.q as usize];
        let mut bs = vec![0u16; 12];
        let mut cs = vec![0u16; 12];
        if !self.tr {
            // b -> Q^-1 b: the unit E_jk (bit 4 j + k) goes to column j of Q^-1 in column k
            for j in 0..3 {
                for k in 0..4 {
                    for u in 0..3 {
                        if mget(qi, u, j) {
                            bs[4 * j + k] |= 1 << (4 * u + k);
                        }
                    }
                }
            }
            // c -> c P^-1: the unit E_ki (bit 3 k + i) goes to row i of P^-1 in row k
            for k in 0..4 {
                for i in 0..3 {
                    for w in 0..3 {
                        if mget(pi, i, w) {
                            cs[3 * k + i] |= 1 << (3 * k + w);
                        }
                    }
                }
            }
        } else {
            // the new second factor is Q^-1 c^T: the unit third factor E_ki goes to Q^-1 E_ik
            for k in 0..4 {
                for i in 0..3 {
                    for u in 0..3 {
                        if mget(qi, u, i) {
                            bs[3 * k + i] |= 1 << (4 * u + k);
                        }
                    }
                }
            }
            // the new third factor is b^T P^-1: the unit second factor E_jk goes to E_kj P^-1
            for j in 0..3 {
                for k in 0..4 {
                    for w in 0..3 {
                        if mget(pi, j, w) {
                            cs[4 * j + k] |= 1 << (3 * k + w);
                        }
                    }
                }
            }
        }
        SymW { prow, bs, cs, sw: self.tr }
    }
}

// ---------------------------------------------------------------- subspaces and their classes

/// The reduced echelon basis of the span, the vector with the highest leading bit first.
pub fn rref(basis: &[u16]) -> Vec<u16> {
    let mut out: Vec<u16> = Vec::new();
    for &v0 in basis {
        let mut v = v0;
        for &w in out.iter() {
            let top = 15 - w.leading_zeros();
            if (v >> top) & 1 == 1 {
                v ^= w;
            }
        }
        if v != 0 {
            let top = 15 - v.leading_zeros();
            for w in out.iter_mut() {
                if (*w >> top) & 1 == 1 {
                    *w ^= v;
                }
            }
            out.push(v);
        }
    }
    out.sort_unstable_by(|a, b| b.cmp(a));
    out
}

/// A subspace as one number: its reduced basis, nine bits a vector, and the dimension in the low four bits.
pub fn key(rb: &[u16]) -> u128 {
    let mut k: u128 = 0;
    for &v in rb {
        k = (k << 9) | v as u128;
    }
    (k << 4) | rb.len() as u128
}

pub fn unkey(k: u128) -> Vec<u16> {
    let n = (k & 15) as usize;
    let mut k = k >> 4;
    let mut out = vec![0u16; n];
    for i in (0..n).rev() {
        out[i] = (k & 511) as u16;
        k >>= 9;
    }
    out
}

/// The nonzero elements of the span.
pub fn span(basis: &[u16]) -> Vec<u16> {
    let mut seen = vec![false; 512];
    let mut out: Vec<u16> = Vec::new();
    for m in 1u32..(1u32 << basis.len()) {
        let mut v = 0u16;
        for (j, &b) in basis.iter().enumerate() {
            if (m >> j) & 1 == 1 {
                v ^= b;
            }
        }
        if v != 0 && !seen[v as usize] {
            seen[v as usize] = true;
            out.push(v);
        }
    }
    out
}

/// The number of subspaces of dimension d of F2^9.
pub fn gauss9(d: usize) -> u64 {
    let mut num: u128 = 1;
    let mut den: u128 = 1;
    for i in 0..d {
        num *= (1u128 << (9 - i)) - 1;
        den *= (1u128 << (i + 1)) - 1;
    }
    (num / den) as u64
}

/// The class of every subspace of the dimensions asked for: for a subspace W, a class c and matrices P, Q with
/// P W Q the representative of c.
pub struct Classes {
    pub map: HashMap<u128, (u16, u16, u16)>,
}

impl Classes {
    /// From the bases of the representatives.  Only the classes of the dimensions in `dims` are searched.
    pub fn new(reps: &[Vec<u16>], dims: &[bool; 10], gl: &Gl3) -> Classes {
        // generators of GL3(F2): a transvection and a cyclic permutation
        let t: u16 = ID3 | (1 << 1);
        let c: u16 = (1 << 1) | (1 << 5) | (1 << 6);
        let gens: Vec<(u16, u16)> = vec![(t, ID3), (c, ID3), (ID3, t), (ID3, c)];
        let tabs: Vec<Vec<u16>> = gens.iter().map(|&(a, b)| (0..512u16).map(|v| mmul(mmul(a, v), b)).collect()).collect();
        let mut map: HashMap<u128, (u16, u16, u16)> = HashMap::new();
        let mut count = [0u64; 10];
        for (ci, basis) in reps.iter().enumerate() {
            let rb = rref(basis);
            let d = rb.len();
            if !dims[d] {
                continue;
            }
            let k0 = key(&rb);
            assert!(!map.contains_key(&k0), "two classes of the table have one subspace (class {})", ci);
            map.insert(k0, (ci as u16, ID3, ID3));
            count[d] += 1;
            let mut front: Vec<u128> = vec![k0];
            while let Some(kw) = front.pop() {
                let (_, p, q) = map[&kw];
                let w = unkey(kw);
                for (gi, &(a, b)) in gens.iter().enumerate() {
                    let img: Vec<u16> = w.iter().map(|&v| tabs[gi][v as usize]).collect();
                    let k2 = key(&rref(&img));
                    if let Some(&(c2, _, _)) = map.get(&k2) {
                        assert!(c2 as usize == ci, "the classes {} and {} of the table are one orbit", c2, ci);
                        continue;
                    }
                    // W' = a W b, and P W Q is the representative: (P a^-1) W' (b^-1 Q) is it too
                    let p2 = mmul(p, gl.inv[a as usize]);
                    let q2 = mmul(gl.inv[b as usize], q);
                    map.insert(k2, (ci as u16, p2, q2));
                    count[d] += 1;
                    front.push(k2);
                }
            }
        }
        for d in 0..10 {
            if dims[d] {
                assert_eq!(count[d], gauss9(d), "the orbits of the classes of dimension {} do not hold every subspace", d);
            }
        }
        Classes { map }
    }

    /// The class of the span of `basis`, and a symmetry that maps the span onto the representative of the class.
    pub fn find(&self, basis: &[u16]) -> Option<(usize, G)> {
        self.map.get(&key(&rref(basis))).map(|&(c, p, q)| (c as usize, G { p, q, tr: false }))
    }
}

// ---------------------------------------------------------------- the witnesses of the group of an IP

/// For each group element of the model: the permutation p of the file whose lift it is, its inverse, and a symmetry
/// of <3,3,4> that fixes E and maps the coset of every label to the coset of its image, as the verified check takes
/// it: the functionals of the map on the quotient coordinates, and the images of the unit second and third factors.
pub fn group_wits(ip: &IpFile, vecs: &[u32], e: &[u16], md: &IpModel, lay: &IpLayout, qm: &QMap, gl: &Gl3) -> Vec<Option<GroupWit>> {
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
    // E, and the label of the coset of each vector
    let mut ine = vec![false; 512];
    ine[0] = true;
    for v in span(e) {
        ine[v as usize] = true;
    }
    let mut coset = vec![u16::MAX; 512];
    for (l, &v) in vecs.iter().enumerate().take(nl) {
        for w in 0..512usize {
            if ine[w] {
                coset[(v as usize) ^ w] = l as u16;
            }
        }
    }
    // the symmetries that fix E, by the permutation of the labels that they induce
    let mut syms: HashMap<Vec<u16>, G> = HashMap::new();
    for &a in gl.list.iter() {
        for &b in gl.list.iter() {
            for tr in [false, true] {
                let g = G { p: a, q: b, tr };
                if !e.iter().all(|&v| ine[g.act(v) as usize]) {
                    continue;
                }
                let sigma: Option<Vec<u16>> = vecs
                    .iter()
                    .take(nl)
                    .map(|&v| {
                        let c = coset[g.act(v as u16) as usize];
                        if c == u16::MAX {
                            None
                        } else {
                            Some(c)
                        }
                    })
                    .collect();
                if let Some(sigma) = sigma {
                    syms.entry(sigma).or_insert(g);
                }
            }
        }
    }
    let k = qm.k;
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
        let Some(&sym) = syms.get(perm) else {
            out.push(None);
            continue;
        };
        let w = sym.symw(gl);
        // the map on the quotient: column i is the value of the image of a preimage of the unit vector i; the
        // functional prow[i2] has bit i when column i has bit i2
        let cols: Vec<u16> = (0..k).map(|i| qval_exec(&qm.fx, k, sym.act(qm.lift[1usize << i]))).collect();
        let prow: Vec<u16> = (0..9)
            .map(|i2| if i2 < k { (0..k).filter(|&i| (cols[i] >> i2) & 1 == 1).fold(0u16, |acc, i| acc | (1 << i)) } else { 0 })
            .collect();
        out.push(Some(GroupWit { p, pinv, k, prow, bs: w.bs, cs: w.cs, sw: w.sw, fprow: w.prow }));
    }
    out
}

/// The witnesses of the rows of an IP: for each row with a capacity below R, the class of its space (E with the
/// cosets of its labels) and a symmetry onto the representative, as a number in the list of symmetries.
pub fn row_wits(ip: &IpFile, vecs: &[u32], e: &[u16], cl: &Classes, gl: &Gl3) -> Option<(Vec<SymW>, Vec<usize>, Vec<usize>)> {
    let mut syms: Vec<SymW> = Vec::new();
    let mut idx: HashMap<G, usize> = HashMap::new();
    let mut rowc = vec![0usize; ip.rows.len()];
    let mut rowg = vec![0usize; ip.rows.len()];
    for i in 0..ip.rows.len() {
        if ip.caps[i] >= ip.r as i64 {
            continue;
        }
        let mut basis: Vec<u16> = e.to_vec();
        for &l in ip.rows[i].iter() {
            basis.push(*vecs.get(l as usize)? as u16);
        }
        let (c, g) = cl.find(&basis)?;
        rowc[i] = c;
        rowg[i] = *idx.entry(g).or_insert_with(|| {
            syms.push(g.symw(gl));
            syms.len() - 1
        });
    }
    Some((syms, rowc, rowg))
}
