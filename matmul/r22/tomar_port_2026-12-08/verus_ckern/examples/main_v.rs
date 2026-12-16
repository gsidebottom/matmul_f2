// main_v: the search at rank 22 as an IP of the zero subspace (src/main_search.rs, stage R5 of PLAN_reduction.md).
// This driver is not verified: it reads the kept table, makes the symmetries of <3,3,3> and the order of the
// labels, finds for each group element of the model its symmetry, calls the verified functions and prints.
//
//   main_v box ROOT R1 R2 R3 [--threads N] [--split D] [--split2 D2] [--maxnodes N] [--hardmax N] [--round-robin]
//       The theorem of a box (box_prove): no decomposition of <3,3,3> into 22 terms with distinct first factors
//       that respect the capacities of the kept table has at most R1, R2 and R3 first factors of rank one, two
//       and three.  The labels go in the order of the route's search: rank three, two, one, and by the number.
//   main_v cover BOXES [--no-types]
//       The verified cover_check: do the boxes "r1,r2,r3;r1,r2,r3;..." hold every type of 22 matrices?  Without
//       --no-types, a type with 14 or more matrices of rank one that Tomar's Corollary 4.6 excludes is left out.
//
// ROOT is the folder of the port (the folder above verus_ckern).  Build with the feature `wide`, which gives the
// verified search sets of 512 elements:
//   cargo build --release --features wide --example main_v
use ckern_verified::ip_build::build;
use ckern_verified::ladder::{SymTab, SymW};
use ckern_verified::main_search::{box_prove, cover_check, ip0_make};
use ckern_verified::raise::mm3_rows;
use std::collections::HashMap;
use std::env;
use std::fs;
use std::time::Instant;

#[allow(dead_code)]
mod common;
use common::{mmul, mtr, parse_ints};

fn rank3(x: u16) -> usize {
    let mut bas: Vec<u16> = Vec::new();
    for i in 0..3 {
        let mut r = (x >> (3 * i)) & 7;
        for &b in bas.iter() {
            r = r.min(r ^ b);
        }
        if r != 0 {
            bas.push(r);
        }
    }
    bas.len()
}

// the inverse of every invertible 3x3 matrix (as examples/ladder_v.rs)
fn inverses() -> Vec<u16> {
    let id = 0b100_010_001u16;
    let mut inv = vec![0u16; 512];
    for a in 0..512u16 {
        for b in 0..512u16 {
            if mmul(a, b) == id {
                inv[a as usize] = b;
                break;
            }
        }
    }
    inv
}

// The group element a -> P a Q (tr false) or a -> P a^T Q as a symmetry of <3,3,3> (as examples/ladder_v.rs):
// X -> A X B^-1, Y -> B Y, Z -> Z A^-1 with A = P and B = Q^-1, or with the transpose X -> A X^T B^-1, the second
// factor B Z^T from the third and the third Y^T A^-1 from the second.
fn sym_of(inv: &[u16], tr: bool, p: u16, q: u16) -> SymW {
    let a = p;
    let b = inv[q as usize];
    let ai = inv[p as usize];
    let m1: Vec<u16> = (0..9).map(|x| mmul(mmul(a, if tr { mtr(1 << x) } else { 1 << x }), q)).collect();
    let (bs, cs): (Vec<u16>, Vec<u16>) = if tr {
        ((0..9).map(|z| mmul(b, mtr(1 << z))).collect(), (0..9).map(|y| mmul(mtr(1 << y), ai)).collect())
    } else {
        ((0..9).map(|y| mmul(b, 1 << y)).collect(), (0..9).map(|z| mmul(1 << z, ai)).collect())
    };
    let prow: Vec<u16> =
        (0..9).map(|i2| (0..9).filter(|&i| (m1[i] >> i2) & 1 == 1).fold(0u16, |acc, i| acc | (1 << i))).collect();
    SymW { prow, bs, cs, sw: tr }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut threads = 1usize;
    let mut split = 5usize;
    let mut split2 = 0usize;
    let mut maxnodes = 1_000_000u64;
    let mut hardmax = 2_000_000_000u64;
    let mut round_robin = false;
    let mut types = true;
    let mut pos: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("bad --threads");
            }
            "--split" => {
                i += 1;
                split = args[i].parse().expect("bad --split");
            }
            "--split2" => {
                i += 1;
                split2 = args[i].parse().expect("bad --split2");
            }
            "--maxnodes" => {
                i += 1;
                maxnodes = args[i].parse().expect("bad --maxnodes");
            }
            "--hardmax" => {
                i += 1;
                hardmax = args[i].parse().expect("bad --hardmax");
            }
            "--round-robin" => round_robin = true,
            "--no-types" => types = false,
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() == 2 && pos[0] == "cover" {
        let boxes: Vec<(u8, u8, u8)> = pos[1]
            .split(';')
            .filter(|s| !s.is_empty())
            .map(|s| {
                let v: Vec<u8> = s.split(',').map(|t| t.trim().parse().expect("a box is r1,r2,r3")).collect();
                assert!(v.len() == 3, "a box is r1,r2,r3");
                (v[0], v[1], v[2])
            })
            .collect();
        let ok = cover_check(&boxes, types);
        println!(
            "cover: {} boxes {:?}{}: {}",
            boxes.len(),
            boxes,
            if types { ", without the types that Tomar's Corollary 4.6 excludes" } else { ", every type" },
            if ok { "HOLD every open type of 22 matrices" } else { "do NOT hold every open type" }
        );
        std::process::exit(if ok { 0 } else { 1 });
    }
    if pos.len() != 5 || pos[0] != "box" {
        eprintln!("usage: main_v box ROOT R1 R2 R3 [--threads N] [--split D] [--split2 D2] [--maxnodes N] [--hardmax N] [--round-robin] | main_v cover BOXES [--no-types]");
        std::process::exit(2);
    }
    let root = pos[1].clone();
    let (r1, r2, r3): (u8, u8, u8) = (pos[2].parse().expect("R1"), pos[3].parse().expect("R2"), pos[4].parse().expect("R3"));
    if split2 == 0 {
        split2 = split + 4;
    }
    let trows = mm3_rows();
    // the group: a -> P a Q and a -> P a^T Q for the 168 x 168 pairs of invertible matrices
    let t0 = Instant::now();
    let inv = inverses();
    let gl: Vec<u16> = (0..512u16).filter(|&a| inv[a as usize] != 0).collect();
    let mut syms: Vec<SymW> = Vec::with_capacity(2 * gl.len() * gl.len());
    for tr in [false, true] {
        for &p in gl.iter() {
            for &q in gl.iter() {
                syms.push(sym_of(&inv, tr, p, q));
            }
        }
    }
    let ng = syms.len();
    let Some(st) = SymTab::new(&trows, syms) else {
        println!("box: a group element failed the verified check of a symmetry of <3,3,3>");
        std::process::exit(1);
    };
    println!("group: {} elements, each a symmetry of <3,3,3> with a one-to-one map on the first factors ({:.1} s)", ng, t0.elapsed().as_secs_f64());
    // the kept table
    let t1 = Instant::now();
    let data = fs::read_to_string(format!("{}/inputs/tables/kept_C3eDc4d.txt", root)).expect("cannot read the kept table");
    let mut rows: Vec<Vec<u16>> = Vec::new();
    let mut caps: Vec<u8> = Vec::new();
    for line in data.lines() {
        let v: Vec<u32> = parse_ints(line);
        if v.len() < 3 {
            continue;
        }
        caps.push(v[1] as u8);
        rows.push(v[2..].iter().map(|&x| x as u16).collect());
    }
    drop(data);
    println!("kept table: {} rows ({:.1} s to read)", rows.len(), t1.elapsed().as_secs_f64());
    // the order of the labels: rank three, two, one, and by the number (label l is the matrix l + 1)
    let mut order: Vec<usize> = Vec::with_capacity(511);
    for r in [3usize, 2, 1] {
        for x in 1..512u16 {
            if rank3(x) == r {
                order.push(x as usize - 1);
            }
        }
    }
    // for each group element of the model: the symmetry whose lift it is (the first in the list)
    let t2 = Instant::now();
    let gp: Vec<usize> = {
        let Some((ip, _vecs, _sel)) = ip0_make(&rows, &caps, &st, r1, r2, r3) else {
            println!("box: the verified construction of the IP refused the kept table or the group");
            std::process::exit(1);
        };
        let Some(b) = build(&ip, &order) else {
            println!("box: the verified build refused the IP");
            std::process::exit(1);
        };
        let nx = b.md.nx;
        let mut lifts: HashMap<Vec<u16>, usize> = HashMap::new();
        for (p, perm) in ip.perms.iter().enumerate() {
            let lift: Vec<u16> = (0..nx)
                .map(|x| {
                    let l = b.lay.elab[x] as usize;
                    (b.lay.fst[perm[l] as usize] + (x - b.lay.fst[l])) as u16
                })
                .collect();
            lifts.entry(lift).or_insert(p);
        }
        println!(
            "model: {} elements, {} of {} rows can bind, {} group elements act (identity and repeats left out) ({:.1} s)",
            nx,
            b.md.rows.len(),
            ip.rows.len(),
            b.md.ng,
            t2.elapsed().as_secs_f64()
        );
        (0..b.md.ng).map(|g| *lifts.get(&b.md.gperm[g * nx..(g + 1) * nx]).expect("a group element of the model is no lift")).collect()
    };
    // the theorem of the box
    let heavy: Vec<bool> = Vec::new();
    let t3 = Instant::now();
    let (ok, rep) = box_prove(&trows, &st, &rows, &caps, r1, r2, r3, &order, &gp, maxnodes, split, &heavy, split2, threads.max(1), round_robin, hardmax);
    let t_all = t3.elapsed().as_secs_f64();
    if rep.stage == 0 {
        println!("box: the verified construction or build refused the IP");
        std::process::exit(2);
    }
    if rep.stage == 1 {
        println!("box: the verified leaf setup refused the IP");
        std::process::exit(2);
    }
    if rep.stage == 2 {
        println!(
            "box: the target or a value is not that of the zero subspace, or a group element failed its check: {} of {} passed",
            rep.n_ok, rep.ng
        );
        std::process::exit(2);
    }
    println!("group of the model: {} elements, {} passed the verified check with witnesses for the 514 selected rows", rep.ng, rep.n_ok);
    let s = &rep.st;
    if rep.threaded {
        println!(
            "verified search on {} threads{} (split {}, {} jobs): nodes {} leaves {} check value {:016x}; {} refuted, {} SATISFIABLE, {} over the node limit; {} kernel nodes; hard lists of {} refuted with the node limit {}",
            threads,
            if round_robin { ", round robin" } else { "" },
            split,
            rep.njobs,
            s.nodes.wrapping_sub(rep.njobs as u64),
            s.leaves,
            s.hash,
            s.unsat,
            s.sat,
            s.abort,
            s.kn_nodes,
            s.hard,
            hardmax
        );
    } else {
        println!(
            "verified search on one thread: {} refuted, {} SATISFIABLE, {} over the node limit; {} kernel nodes; hard list of {} refuted with the node limit {}",
            s.unsat, s.sat, s.abort, s.kn_nodes, s.hard, hardmax
        );
    }
    println!(
        "box ({}, {}, {}): {} ({:.1} s)",
        r1,
        r2,
        r3,
        if ok {
            "PROVED: with the capacities of the kept table, no decomposition of <3,3,3> into 22 terms with distinct first factors has at most these numbers of first factors of rank one, two and three"
        } else {
            "NOT proved"
        },
        t_all
    );
    std::process::exit(if ok { 0 } else { 1 });
}
