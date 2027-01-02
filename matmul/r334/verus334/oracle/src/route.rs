//! What the drivers prepare for the steps of the verified ladder (not verified): the table, the inputs of a raise
//! from its IP file, the symmetry of a step by the transposition or by a containment, and the witnesses of the last
//! step.

use crate::ipfile::{read_ipfile, Ip};
pub use crate::lpo::{LpOpt, LpOracle, SpillShared};
use crate::sym334::{group_wits, mtr, row_wits, rref, span, Classes, Gl3, G};
use mm334_verified::ip_build::build;
use mm334_verified::kstate::Opt;
use mm334_verified::ladder::SymW;
use mm334_verified::main_theorem::RaiseIn;
use mm334_verified::qmap::QMap;
use std::collections::HashMap;

/// The options of a run.
#[derive(Clone, Copy)]
pub struct RunOpt {
    pub nt: usize,
    pub split: usize,
    pub maxnodes: u64,
    pub hardmax: u64,
    /// The node limit of the second pass over the hard leaves (0: none).
    pub secondmax: u64,
    pub opt: Opt,
    pub lp: LpOpt,
    /// The last depth of the LP was given (else: R - 4).
    pub lpmax_set: bool,
    /// The nodes that a job must have before it may spill (u64::MAX: never).
    pub spill_min: u64,
    /// An IP of more than 64 labels (a point) gets the point settings of ../../run_plane4.sh.
    pub auto_point: bool,
}

/// The settings of ../../run_plane4.sh for a point IP (more than 64 labels): HOTX=1024, WTAU=0.1, WDEVEX=1, SEPT with
/// SEPSTOP=40, --lpadd 40, --look 8.
pub fn point_settings(lo: &mut LpOpt) {
    lo.hotx = 1024;
    lo.wtau = 0.1;
    lo.devex = true;
    lo.sepw = true;
    lo.sepstop = 40;
    lo.lpadd = 40;
    lo.look = 8;
}

/// The bases and the bounds of the classes of Tomar's table_v2.tsv (the column cert_lb; no value there: 0).
pub fn read_table(path: &str) -> (Vec<Vec<u16>>, Vec<u8>) {
    let txt = std::fs::read_to_string(path).expect("the table");
    let mut lines = txt.lines();
    let head: Vec<&str> = lines.next().unwrap().split('\t').collect();
    let col = |name: &str| head.iter().position(|h| *h == name).unwrap_or_else(|| panic!("the table has no column {}", name));
    let (cc, cb, cl) = (col("c"), col("basis"), col("cert_lb"));
    let mut bases: Vec<Vec<u16>> = Vec::new();
    let mut bounds: Vec<u8> = Vec::new();
    for ln in lines {
        let f: Vec<&str> = ln.split('\t').collect();
        if f.len() <= cl {
            continue;
        }
        assert_eq!(f[cc].parse::<usize>().unwrap(), bases.len(), "the classes of the table are not in order");
        bases.push(f[cb].split(',').filter_map(|s| s.trim().parse().ok()).collect());
        bounds.push(f[cl].trim().parse().unwrap_or(0));
    }
    (bases, bounds)
}

/// The dimensions of the spaces of the rows of an IP that need a class (the rows with a capacity below R).
pub fn row_dims(path: &str, e: &[u16], dims: &mut [bool; 10]) {
    let (ip, vecs, _) = read_ipfile(path);
    for i in 0..ip.rows.len() {
        if ip.caps[i] < ip.r as i64 {
            let mut basis = e.to_vec();
            basis.extend(ip.rows[i].iter().map(|&l| vecs[l as usize] as u16));
            dims[rref(&basis).len()] = true;
        }
    }
}

/// The inputs of the raise of a class by the IP of a file: the IP, the witnesses of its rows and of its group, and
/// one LP oracle for each thread, made for the model that the verified code builds from the IP.  The second value
/// is a line for the log.
pub fn raise_in(path: &str, class: usize, bases: &[Vec<u16>], cl: &Classes, gl: &Gl3, ro: &RunOpt) -> Result<(RaiseIn<LpOracle>, String), String> {
    let (ip, vecs, ks) = read_ipfile(path);
    let e = bases[class].clone();
    let order: Vec<usize> = (0..ip.nl).collect();
    let r = ip.r;
    // the model, as the verified raise will build it again
    let b = build(&ip, &order).ok_or("the build refuses the IP")?;
    let qm = QMap::new(&e).ok_or("the map modulo E fails a check")?;
    let (syms, rowc, rowg) = row_wits(&ip, &vecs, &e, cl, gl).ok_or("a row without a class")?;
    let wits = group_wits(&ip, &vecs, &e, &b.md, &b.lay, &qm, gl);
    let n_wit = wits.iter().filter(|w| w.is_some()).count();
    let line = format!(
        "IP {}: R {} labels {} rows {} permutations {}; model: {} elements, {} rows, {} group elements ({} with a symmetry); {} symmetries for the rows",
        path,
        r,
        ip.nl,
        ip.rows.len(),
        ip.perms.len(),
        b.md.nx,
        b.md.rows.len(),
        b.md.ng,
        n_wit,
        syms.len()
    );
    // the oracles: the rows of the model with the number k of their line in the file
    let mut kmap: HashMap<Vec<usize>, usize> = HashMap::new();
    for (i, row) in ip.rows.iter().enumerate() {
        let mut ls: Vec<usize> = row.iter().map(|&l| l as usize).collect();
        ls.sort_unstable();
        kmap.insert(ls, ks[i]);
    }
    let oip = Ip::from_model(&b.md, &b.lay, ip.nl, &|ls: &[usize]| *kmap.get(ls).unwrap_or(&0));
    let mut lo = ro.lp;
    let point = ro.auto_point && ip.nl > 64;
    if point {
        point_settings(&mut lo);
    }
    if !ro.lpmax_set {
        // the LP to depth R - 4 for a plane IP and to R - 1 for a point IP (LPBACK of ../../run_plane4.sh)
        lo.lpmax = r.saturating_sub(if point { 1 } else { 4 }).max(1);
    }
    let spsh = SpillShared::new();
    let orcs: Vec<LpOracle> = (0..ro.nt.max(1))
        .map(|_| {
            let mut o = LpOracle::new(&oip, lo);
            o.set_spill(spsh.clone(), ro.spill_min);
            o
        })
        .collect();
    Ok((
        RaiseIn { c: class, ip, order, vecs, e, syms, rowc, rowg, wits, orcs, split: ro.split, rounds: 0, opt: ro.opt, maxnodes: ro.maxnodes, hardmax: ro.hardmax, secondmax: ro.secondmax },
        line,
    ))
}

/// The symmetry of a step by the transposition: the transposes of the vectors of the basis of C span a subspace of
/// some class; with a map a -> P a Q onto the representative of that class, a -> P a^T Q maps the representative of
/// C onto it.  None when that class is not C2.
pub fn tr_sym(c: usize, c2: usize, bases: &[Vec<u16>], cl: &Classes, gl: &Gl3) -> Option<SymW> {
    let tb: Vec<u16> = bases[c].iter().map(|&v| mtr(v)).collect();
    match cl.find(&tb) {
        Some((c3, g)) if c3 == c2 => Some(G { p: g.p, q: g.q, tr: true }.symw(gl)),
        _ => None,
    }
}

/// The symmetry of a step by a containment: a map a -> P a Q that sends every vector of the basis of C into the span
/// of the basis of C2, so that the representative of C lies in a subspace of class C2.  When no map a -> P a Q does
/// it, a map a -> P a^T Q.  None when there is no such map of either kind.
pub fn mono_sym(c: usize, c2: usize, bases: &[Vec<u16>], gl: &Gl3) -> Option<SymW> {
    let mut inside = [false; 512];
    for v in span(&bases[c2]) {
        inside[v as usize] = true;
    }
    for tr in [false, true] {
        for &p in gl.list.iter() {
            for &q in gl.list.iter() {
                let g = G { p, q, tr };
                if bases[c].iter().all(|&v| inside[g.act(v) as usize]) {
                    return Some(g.symw(gl));
                }
            }
        }
    }
    None
}

/// The witnesses of the last step: for every nonzero matrix a, kind 0 with a column and a row whose product it is,
/// or kind 1 with the number of a symmetry (in the list) that maps it to the vector of its point class.
pub fn last_wits(cl: &Classes, gl: &Gl3) -> (Vec<SymW>, Vec<u8>, Vec<u16>, Vec<u16>) {
    let mut syms: Vec<SymW> = Vec::new();
    let mut idx: HashMap<G, usize> = HashMap::new();
    let (mut kind, mut wa, mut wb) = (vec![0u8; 512], vec![0u16; 512], vec![0u16; 512]);
    for a in 1..512u16 {
        let mut found = false;
        'uw: for u in 1..8u16 {
            for w in 1..8u16 {
                let mut o = 0u16;
                for i in 0..3 {
                    if (u >> i) & 1 == 1 {
                        o |= w << (3 * i);
                    }
                }
                if o == a {
                    wa[a as usize] = u;
                    wb[a as usize] = w;
                    found = true;
                    break 'uw;
                }
            }
        }
        if !found {
            kind[a as usize] = 1;
            if let Some((_, g)) = cl.find(&[a]) {
                wa[a as usize] = *idx.entry(g).or_insert_with(|| {
                    syms.push(g.symw(gl));
                    syms.len() - 1
                }) as u16;
            } else {
                wa[a as usize] = u16::MAX;
            }
        }
    }
    (syms, kind, wa, wb)
}
