// vs_ckern: the verified kernel (no caches yet) against ckern (../admis/ckern_lib.rs), both with the symmetry on (as
// the drivers run ckern) or both with it off (--nosym).  On every instance the two must give the same verdict and the
// same number of nodes.
// usage: vs_ckern [--nosym] [--limit N] [--target TENSORFILE] INSTANCES   (without --target the target is <3,3,3>, as in leancal/ref)
// output: per family of instances the counts, the mismatches (at most 10 listed), and the times of the two kernels.
#![allow(dead_code)]
mod ck {
    include!("../../admis/ckern_lib.rs");
}
use ckern_verified::kern::Kern;
use ckern_verified::target::Target;
use std::env;
use std::fs;
use std::time::Instant;

fn parse_ints(line: &str) -> Vec<i64> {
    let body = match line.find(':') {
        Some(p) => &line[p + 1..],
        None => line,
    };
    body.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<i64>().ok()).collect()
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut target_file: Option<String> = None;
    let mut inst_file: Option<String> = None;
    let mut limit = usize::MAX;
    let mut want_sym = true;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--target" {
            i += 1;
            target_file = Some(args[i].clone());
        } else if args[i] == "--nosym" {
            want_sym = false;
        } else if args[i] == "--limit" {
            i += 1;
            limit = args[i].parse().unwrap();
        } else {
            inst_file = Some(args[i].clone());
        }
        i += 1;
    }
    let mut tt = vec![0u8; 729];
    let mut xl_target = 512usize;
    if let Some(tf) = &target_file {
        let mut mx = 0usize;
        for line in fs::read_to_string(tf).expect("cannot read the target").lines() {
            let v = parse_ints(line);
            if v.len() == 3 {
                tt[(v[0] as usize) * 81 + (v[1] as usize) * 9 + v[2] as usize] ^= 1;
            }
        }
        for x in 0..9 {
            if (0..81).any(|k| tt[x * 81 + k] != 0) {
                mx = x;
            }
        }
        xl_target = 1 << (mx + 1);
    } else {
        for i3 in 0..3 {
            for j in 0..3 {
                for k in 0..3 {
                    tt[(3 * i3 + j) * 81 + (3 * j + k) * 9 + 3 * k + i3] = 1;
                }
            }
        }
    }
    let text = fs::read_to_string(inst_file.expect("no instance file")).expect("cannot read the instances");
    let insts: Vec<Vec<u16>> = text
        .lines()
        .map(parse_ints)
        .filter(|v| !v.is_empty())
        .take(limit)
        .map(|v| v.iter().map(|&x| (x as u16) & 511).collect())
        .collect();
    let mut or_a = 0usize;
    for p in insts.iter() {
        for &v in p {
            or_a |= v as usize;
        }
    }
    let mut xl = xl_target;
    while xl < 512 && or_a >= xl {
        xl <<= 1;
    }
    // ckern, symmetry off
    let tb = ck::Tables::new();
    let t = ck::Target::new(tt.clone(), xl, want_sym, &tb);
    let mut s = ck::Solver::new(&t, &tb);
    // the verified kernel
    let vt = Target::new(&tt, xl, want_sym);
    println!("symmetry: asked {}, verified target {}", want_sym, vt.sym);
    let mut k = Kern::new(vt);
    let (mut n_dist, mut n_rep, mut n_skip) = (0usize, 0usize, 0usize);
    let (mut bad_v, mut bad_n) = (0usize, 0usize);
    let (mut nodes_ck_d, mut nodes_vk_d, mut nodes_ck_r, mut nodes_vk_r) = (0u64, 0u64, 0u64, 0u64);
    let (mut t_ck, mut t_vk) = (0f64, 0f64);
    let mut verdicts = [[0usize; 5]; 2];
    let mut listed = 0;
    for (ix, inst) in insts.iter().enumerate() {
        if inst.len() > 32 || inst.iter().any(|&a| a == 0 || a as usize >= xl) {
            n_skip += 1;
            continue;
        }
        let distinct = (0..inst.len()).all(|l| (0..l).all(|l2| inst[l2] != inst[l]));
        let t0 = Instant::now();
        let (vc, nc) = if !s.load(inst) {
            (0u8, 0u64)
        } else if !s.root_alive() {
            (1, 0)
        } else {
            s.dfs(0);
            (if s.found { 3 } else if s.aborted { 4 } else { 2 }, s.nodes)
        };
        t_ck += t0.elapsed().as_secs_f64();
        let iv = inst.clone();
        let t1 = Instant::now();
        let vv = k.solve(&iv);
        let nv = if vv >= 2 { k.nodes } else { 0 };
        t_vk += t1.elapsed().as_secs_f64();
        verdicts[0][vc as usize] += 1;
        verdicts[1][vv as usize] += 1;
        let same_v = (vc <= 2) == (vv <= 2) && (vc == 3) == (vv == 3);
        if distinct {
            n_dist += 1;
            nodes_ck_d += nc;
            nodes_vk_d += nv;
        } else {
            n_rep += 1;
            nodes_ck_r += nc;
            nodes_vk_r += nv;
        }
        if vc != vv || nc != nv {
            bad_n += 1;
            if listed < 10 {
                println!("instance {}: ckern {} {} nodes, verified {} {} nodes", ix, vc, nc, vv, nv);
                listed += 1;
            }
        }
        if !same_v {
            bad_v += 1;
            if listed < 10 {
                println!("instance {}: verdicts differ, ckern {} verified {}", ix, vc, vv);
                listed += 1;
            }
        }
    }
    println!("instances {} (distinct first factors {}, with repeats {}, skipped {}), xl {}", insts.len(), n_dist, n_rep, n_skip, xl);
    println!("verdicts (hyperplane, root, search, found, aborted): ckern {:?}, verified {:?}", verdicts[0], verdicts[1]);
    println!("distinct: nodes ckern {} verified {}; with repeats: nodes ckern {} verified {}", nodes_ck_d, nodes_vk_d, nodes_ck_r, nodes_vk_r);
    println!("instances with another verdict or node count: {}", bad_n);
    println!("instances with another verdict (UNSAT, SAT, abort): {}", bad_v);
    println!("time: ckern {:.3} s, verified {:.3} s", t_ck, t_vk);
}
