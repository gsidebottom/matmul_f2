// vs_ckern: the verified kernel against ckern (../admis/ckern_lib.rs), both with the symmetry on (as the drivers run
// ckern) or both with it off (--nosym).  On every instance the two must give the same verdict and the same number of
// nodes.  When the verified kernel finds a scheme, the scheme is checked here against all 729 entries of the target and
// compared with ckern's.
// usage: vs_ckern [--nosym] [--limit N] [--maxnodes N] [--target TENSORFILE | --E LIST] INSTANCES
//   without --target and --E the target is <3,3,3>, as in leancal/ref; --E LIST is ckern's option (the target <3,3,3>
//   mod the span E of LIST, the first factors of the instances mapped mod E), copied from ../kernel/ckern.rs.
// output: per family of instances the counts, the mismatches (at most 10 listed), the schemes, and the times.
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

// is sum_l a_l (x) b_l (x) c_l equal to the target tt in all 729 entries?
fn scheme_ok(tt: &[u8], a: &[u16], b: &[u16], c: &[u16]) -> bool {
    if a.len() != b.len() || a.len() != c.len() {
        return false;
    }
    for x in 0..9 {
        for y in 0..9 {
            for z in 0..9 {
                let mut s = 0u16;
                for l in 0..a.len() {
                    s ^= ((a[l] >> x) & 1) & ((b[l] >> y) & 1) & ((c[l] >> z) & 1);
                }
                if s as u8 != tt[x * 81 + y * 9 + z] {
                    return false;
                }
            }
        }
    }
    true
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut target_file: Option<String> = None;
    let mut e_list: Option<Vec<u16>> = None;
    let mut inst_file: Option<String> = None;
    let mut limit = usize::MAX;
    let mut maxnodes = u64::MAX;
    let mut want_sym = true;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--target" {
            i += 1;
            target_file = Some(args[i].clone());
        } else if args[i] == "--E" {
            i += 1;
            e_list = Some(args[i].split(',').map(|s| s.parse::<u16>().unwrap()).collect());
        } else if args[i] == "--nosym" {
            want_sym = false;
        } else if args[i] == "--limit" {
            i += 1;
            limit = args[i].parse().unwrap();
        } else if args[i] == "--maxnodes" {
            i += 1;
            maxnodes = args[i].parse().unwrap();
        } else {
            inst_file = Some(args[i].clone());
        }
        i += 1;
    }
    let mut tt = vec![0u8; 729];
    let mut xl_target = 512usize;
    // lt maps a first factor of an instance into the coordinates of the target (mod E for --E)
    let mut lt: Vec<u16> = (0..512u16).collect();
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
    } else if let Some(e) = &e_list {
        // ckern's code (../kernel/ckern.rs, main): a reduced basis of E, the coordinates outside its pivots, lt = the
        // map mod E into those coordinates, and the target <3,3,3> with its first factors mapped by lt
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
        let dq = comp.len();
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
        for i3 in 0..3 {
            for j in 0..3 {
                for k in 0..3 {
                    let (x, y, z) = (3 * i3 + j, 3 * j + k, 3 * k + i3);
                    let lx = lt[1 << x];
                    for xp in 0..9 {
                        if (lx >> xp) & 1 == 1 {
                            tt[xp * 81 + y * 9 + z] ^= 1;
                        }
                    }
                }
            }
        }
        xl_target = 1 << dq;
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
        .map(|v| v.iter().map(|&x| lt[(x as usize) & 511]).collect())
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
    let tb = ck::Tables::new();
    let t = ck::Target::new(tt.clone(), xl, want_sym, &tb);
    let mut s = ck::Solver::new(&t, &tb);
    s.maxnodes = maxnodes;
    // the verified kernel
    let vt = Target::new(&tt, xl, want_sym);
    println!("symmetry: asked {}, verified target {}", want_sym, vt.sym);
    let mut k = Kern::new(vt);
    k.maxnodes = maxnodes;
    let (mut n_dist, mut n_rep, mut n_skip) = (0usize, 0usize, 0usize);
    let (mut bad_v, mut bad_n) = (0usize, 0usize);
    let (mut nodes_ck_d, mut nodes_vk_d, mut nodes_ck_r, mut nodes_vk_r) = (0u64, 0u64, 0u64, 0u64);
    let (mut t_ck, mut t_vk) = (0f64, 0f64);
    let mut verdicts = [[0usize; 5]; 2];
    let (mut sch_ok, mut sch_bad, mut sch_same, mut sch_other) = (0usize, 0usize, 0usize, 0usize);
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
        if vv == 3 {
            // the verified kernel's scheme: the first factors of the instance with sol_b and sol_c
            if scheme_ok(&tt, &k.a, &k.sol_b, &k.sol_c) {
                sch_ok += 1;
            } else {
                sch_bad += 1;
                if listed < 10 {
                    println!("instance {}: the verified kernel's scheme fails the check", ix);
                    listed += 1;
                }
            }
            if vc == 3 {
                let same = s.sol.len() == k.sol_b.len()
                    && (0..s.sol.len()).all(|l| s.sol[l] == (k.a[l], k.sol_b[l], k.sol_c[l]));
                if same {
                    sch_same += 1;
                } else {
                    sch_other += 1;
                    if listed < 10 {
                        println!("instance {}: the two kernels found different schemes", ix);
                        listed += 1;
                    }
                }
            }
        }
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
    println!(
        "schemes of the verified kernel: {} pass the check of the 729 entries, {} fail; {} equal to ckern's, {} other",
        sch_ok, sch_bad, sch_same, sch_other
    );
    println!("time: ckern {:.3} s, verified {:.3} s", t_ck, t_vk);
}
