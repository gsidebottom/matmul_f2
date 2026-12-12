// vk_only: the verified kernel alone on the instances of a file, repeated (for profiling).
// usage: vk_only [--reps N] INSTANCES   (the target is <3,3,3>)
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
    let mut reps = 1usize;
    let mut file = String::new();
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--reps" {
            i += 1;
            reps = args[i].parse().unwrap();
        } else {
            file = args[i].clone();
        }
        i += 1;
    }
    let mut tt = vec![0u8; 729];
    for i3 in 0..3 {
        for j in 0..3 {
            for k in 0..3 {
                tt[(3 * i3 + j) * 81 + (3 * j + k) * 9 + 3 * k + i3] = 1;
            }
        }
    }
    let text = fs::read_to_string(file).expect("cannot read the instances");
    let insts: Vec<Vec<u16>> = text.lines().map(parse_ints).filter(|v| !v.is_empty()).map(|v| v.iter().map(|&x| (x as u16) & 511).collect()).collect();
    let mut k = Kern::new(Target::new(&tt, 512, true));
    let t0 = Instant::now();
    let mut nodes = 0u64;
    for _ in 0..reps {
        for inst in insts.iter() {
            let v = k.solve(inst);
            if v >= 2 {
                nodes += k.nodes;
            }
        }
    }
    eprintln!("nodes {} in {:.3} s", nodes, t0.elapsed().as_secs_f64());
}
