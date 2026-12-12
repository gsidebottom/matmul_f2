// ckern_root: the reference for `leancal --root`.  It runs ../../classes/ckern_lib.rs (load, root_alive, dfs) on
// the instances of a file, on one thread and in order, as ../../admis/admis.rs calls it.
// build: rustc --edition 2021 -O -C target-cpu=native ckern_root.rs -o ckern_root
// usage: ckern_root [--target TENSORFILE] INSTANCES > NODES   (without --target the target is <3,3,3>)
// output: one line an instance, "UNSAT n", "SAT n", "UNSAT 0 hp" (hyperplane count) or "UNSAT 0 root" (root test)
#![allow(dead_code)]
mod ck {
    include!("../../classes/ckern_lib.rs");
}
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
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--target" {
            i += 1;
            target_file = Some(args[i].clone());
        } else {
            inst_file = Some(args[i].clone());
        }
        i += 1;
    }
    let tb = ck::Tables::new();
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
    let insts: Vec<Vec<u16>> = text.lines().map(parse_ints).filter(|v| !v.is_empty()).map(|v| v.iter().map(|&x| (x as u16) & 511).collect()).collect();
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
    let t = ck::Target::new(tt, xl, true, &tb);
    let mut s = ck::Solver::new(&t, &tb);
    let t0 = Instant::now();
    let mut out = String::new();
    let (mut nodes, mut nroot, mut nhp) = (0u64, 0usize, 0usize);
    for inst in insts.iter() {
        if !s.load(inst) {
            out.push_str("UNSAT 0 hp\n");
            nhp += 1;
        } else if !s.root_alive() {
            out.push_str("UNSAT 0 root\n");
            nroot += 1;
        } else {
            s.dfs(0);
            let v = if s.found { "SAT" } else if s.aborted { "ABORT" } else { "UNSAT" };
            out.push_str(&format!("{} {}\n", v, s.nodes));
            nodes += s.nodes;
        }
    }
    eprintln!("instances {}: hyperplane count {}, root test {}, nodes {}; {:.4} s", insts.len(), nhp, nroot, nodes, t0.elapsed().as_secs_f64());
    print!("{}", out);
}
