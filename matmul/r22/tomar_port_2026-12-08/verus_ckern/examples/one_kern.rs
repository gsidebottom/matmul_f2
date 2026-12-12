// one_kern: one kernel alone, ckern (../admis/ckern_lib.rs) or the verified kernel, on the instances of a file,
// repeated, for profiles and timed pairs.  Both kernels run with the symmetry on, as the drivers run ckern.
// usage: one_kern --kern ck|vk [--reps N] [--target TENSORFILE] INSTANCES   (without --target the target is <3,3,3>)
// output (stderr): the kernel, the node total, the verdict counts and the time of the solve loop.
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
    let mut kern = String::new();
    let mut target_file: Option<String> = None;
    let mut inst_file: Option<String> = None;
    let mut reps = 1usize;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--kern" {
            i += 1;
            kern = args[i].clone();
        } else if args[i] == "--target" {
            i += 1;
            target_file = Some(args[i].clone());
        } else if args[i] == "--reps" {
            i += 1;
            reps = args[i].parse().unwrap();
        } else {
            inst_file = Some(args[i].clone());
        }
        i += 1;
    }
    assert!(kern == "ck" || kern == "vk", "--kern ck or --kern vk");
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
    let all: Vec<Vec<u16>> = text
        .lines()
        .map(parse_ints)
        .filter(|v| !v.is_empty())
        .map(|v| v.iter().map(|&x| (x as u16) & 511).collect())
        .collect();
    let mut or_a = 0usize;
    for p in all.iter() {
        for &v in p {
            or_a |= v as usize;
        }
    }
    let mut xl = xl_target;
    while xl < 512 && or_a >= xl {
        xl <<= 1;
    }
    let insts: Vec<Vec<u16>> = all.into_iter().filter(|p| p.len() <= 32 && p.iter().all(|&a| a != 0 && (a as usize) < xl)).collect();
    let mut verdicts = [0usize; 5];
    let mut nodes = 0u64;
    let secs;
    if kern == "ck" {
        let tb = ck::Tables::new();
        let t = ck::Target::new(tt.clone(), xl, true, &tb);
        let mut s = ck::Solver::new(&t, &tb);
        let t0 = Instant::now();
        for _ in 0..reps {
            for inst in insts.iter() {
                let v = if !s.load(inst) {
                    0usize
                } else if !s.root_alive() {
                    1
                } else {
                    s.dfs(0);
                    nodes += s.nodes;
                    if s.found {
                        3
                    } else if s.aborted {
                        4
                    } else {
                        2
                    }
                };
                verdicts[v] += 1;
            }
        }
        secs = t0.elapsed().as_secs_f64();
    } else {
        let mut k = Kern::new(Target::new(&tt, xl, true));
        let t0 = Instant::now();
        for _ in 0..reps {
            for inst in insts.iter() {
                let v = k.solve(inst);
                if v >= 2 {
                    nodes += k.nodes;
                }
                verdicts[v as usize] += 1;
            }
        }
        secs = t0.elapsed().as_secs_f64();
    }
    eprintln!("{} instances {} reps {} xl {} nodes {} verdicts {:?} time {:.3} s", kern, insts.len(), reps, xl, nodes, verdicts, secs);
}
