// ladder_v: the ladder of stage R3 (src/ladder.rs, PLAN_reduction.md) on the classes of the route.  This driver
// is not verified: it reads the files and calls the verified functions.
//
// The class table (../classes/class_table.tsv, from ../classes/decode_class_table.py) gives a representative of
// each of the 496 classes of subspaces, the bound of Rudich and Rousseau (RR) and the bound of Tomar's table.  A
// witness file (written by ../classes/rowcls.rs) gives, for every row of an IP or of the kept table, its class and
// a group element a -> P a Q or a -> P a^T Q that maps the row's space onto the representative of the class.
//
//   ladder_v rows TABLE ROOT WITDIR [--threads N] [--no-kept]
//       A dry run of the witnesses, with the table's bounds as the premise in place of RR's.  For every IP under
//       ROOT/inputs (the 66 small classes, the 21 large classes, the point): the verified Ladder::rows_bounded
//       checks the inputs of the raise and, for every row, its class and its symmetry.  For every row of the kept
//       table: the verified Ladder::list_bound checks the bound 22 minus its capacity.
//   ladder_v raise TABLE ROOT WITDIR STEPS [--threads N]
//       The ladder from RR's bounds.  STEPS is a list in order, as "c150,c159,m298,...": cN raises class N by its
//       IP (Ladder::raise: the rows, then the entry point ip_prove with the options of the route for a small
//       class: its order o_tighta, node limit 1,000,000, split 5), and mN gives class N the bound of a class that
//       holds an image of it (Ladder::mono, with the line of WITDIR/mono.wit).
//   ladder_v reduce TABLE ROOT WITDIR [STEPS] [--threads N]
//       Stage R4: the reduction at run time.  With STEPS, the ladder from RR's bounds runs first, as in `raise`;
//       without, the premise is the table's bounds.  Then the verified SymTab::new checks the 56,448 symmetries
//       of the group, closure_class proves the capacities of the closure classes (WITDIR/closure.wit), and
//       reduction_check checks the 511 points (points.wit) and every row of the kept table (kept.wit).  When it
//       returns true, the rank bound follows from the premise on the bounds, the premise on the types (reduce.rs:
//       types_ok, Tomar's Corollary 4.6, which the route's search of case II uses) and the two premises on the
//       search for the admissible sets (admis_complete, listed_refuted).
//
// ROOT is the folder of the port (the folder above verus_ckern).  The witness of a group element goes to the
// verified check as a symmetry of <3,3,3>: the nine functionals of the map on the first factors, the images of
// the unit vectors under the maps on the second and third factors, and the swap (ip_sym.rs, sym_wit).
use ckern_verified::ip_build::build;
use ckern_verified::ladder::{Ladder, SymTab, SymW};
use ckern_verified::reduce_run::{cc_new, closure_class, reduction_check};
use std::collections::HashMap;
use std::env;
use std::fs;
use std::time::Instant;

#[allow(dead_code)]
mod common;
use common::{group_witnesses, label_order, mmul, mtr, parse_ints, read_ip};

struct Table {
    reps: Vec<Vec<u16>>,
    rr: Vec<u8>,
    tab: Vec<u8>,
    dim: Vec<usize>,
}

fn read_table(path: &str) -> Table {
    let mut t = Table { reps: Vec::new(), rr: Vec::new(), tab: Vec::new(), dim: Vec::new() };
    for line in fs::read_to_string(path).expect("cannot read the class table").lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let a: Vec<&str> = line.split('\t').collect();
        assert_eq!(a[0].parse::<usize>().unwrap(), t.reps.len());
        let fs_: Vec<u16> = parse_ints(a[6]);
        t.reps.push((1..512u16).filter(|&w| fs_.iter().all(|&f| (w & f).count_ones() % 2 == 0)).collect());
        t.dim.push(a[1].parse().unwrap());
        t.tab.push(a[3].parse().unwrap());
        t.rr.push(a[4].parse().unwrap());
    }
    assert_eq!(t.reps.len(), 496);
    t
}

// the inverse of every invertible 3x3 matrix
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

// The group element a -> P a Q (tr false) or a -> P a^T Q as a symmetry of <3,3,3>: X -> A X B^-1, Y -> B Y,
// Z -> Z A^-1 with A = P and B = Q^-1, or with the transpose X -> A X^T B^-1, the second factor B Z^T from the
// third and the third Y^T A^-1 from the second (as group_witnesses of common/mod.rs, without a quotient).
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

// a witness file: one line a row, "class tr P Q"
fn read_wit(path: &str, inv: &[u16]) -> (Vec<usize>, Vec<SymW>) {
    let mut rowc = Vec::new();
    let mut roww = Vec::new();
    for line in fs::read_to_string(path).expect("cannot read a witness file").lines() {
        let a: Vec<i64> = parse_ints(line);
        assert_eq!(a.len(), 4, "a witness line must be: class tr P Q");
        rowc.push(if a[0] < 0 { usize::MAX } else { a[0] as usize });
        roww.push(sym_of(inv, a[1] == 1, a[2] as u16, a[3] as u16));
    }
    (rowc, roww)
}

// the IPs of the route: (name, folder or file, E, order file, witness file name)
fn ip_list(root: &str) -> Vec<(String, String, String, String, String)> {
    let mut out = Vec::new();
    for sub in ["inputs/small_classes/ip", "inputs/e1g/ip/hcap/run"] {
        let mut ds: Vec<String> = fs::read_dir(format!("{}/{}", root, sub))
            .expect("cannot list the IP folders")
            .filter_map(|d| d.ok())
            .map(|d| d.file_name().to_string_lossy().to_string())
            .filter(|n| n.starts_with('c'))
            .collect();
        ds.sort();
        for d in ds {
            let dir = format!("{}/{}/{}", root, sub, d);
            let eb = fs::read_to_string(format!("{}/eb", dir)).expect("cannot read eb");
            let e = eb.split_whitespace().next().unwrap().to_string();
            out.push((d.clone(), format!("{}/ipns", dir), e, format!("{}/o_tighta", dir), format!("{}.wit", d)));
        }
    }
    out.push((
        "point".to_string(),
        format!("{}/inputs/e1g/ip/ipns", root),
        "1".to_string(),
        format!("{}/inputs/e1g/ip/oP1_tighta", root),
        "point.wit".to_string(),
    ));
    out
}

// The steps of a ladder, in order: cN raises class N by its IP, mN gives class N a bound by monotonicity.
// Returns the numbers of classes raised by an IP, bounded by monotonicity, and of failed steps.
fn run_steps(ld: &mut Ladder, table: &Table, root: &str, witdir: &str, steps: &str, threads: usize, inv: &[u16]) -> (usize, usize, usize) {
    let mut mono: HashMap<usize, Vec<i64>> = HashMap::new();
    if let Ok(txt) = fs::read_to_string(format!("{}/mono.wit", witdir)) {
        for line in txt.lines() {
            let a: Vec<i64> = parse_ints(line);
            mono.insert(a[0] as usize, a[1..].to_vec());
        }
    }
    let ips: HashMap<String, (String, String, String, String)> =
        ip_list(root).into_iter().map(|(n, f, e, o, w)| (n, (f, e, o, w))).collect();
    let t0 = Instant::now();
    let (mut n_raise, mut n_mono, mut n_fail) = (0usize, 0usize, 0usize);
    for step in steps.split(',').filter(|s| !s.is_empty()) {
        let c: usize = step[1..].parse().expect("a step is cN or mN");
        if step.starts_with('m') {
            let Some(w) = mono.get(&c) else {
                println!("class {}: no line in mono.wit", c);
                n_fail += 1;
                continue;
            };
            let c2 = w[0] as usize;
            let ok = ld.mono(c, c2, &sym_of(inv, w[1] == 1, w[2] as u16, w[3] as u16));
            if ok {
                n_mono += 1;
            } else {
                n_fail += 1;
            }
            println!(
                "class {} (dimension {}): {} from class {} (dimension {}): bound {} (RR {}, table {})",
                c,
                table.dim[c],
                if ok { "BOUND BY MONOTONICITY" } else { "NO bound by monotonicity" },
                c2,
                table.dim[c2],
                ld.lb[c],
                table.rr[c],
                table.tab[c]
            );
            continue;
        }
        let Some((ipf, e, ord, wf)) = ips.get(&format!("c{}", c)) else {
            println!("class {}: no IP under the root", c);
            n_fail += 1;
            continue;
        };
        let (ip, vecs) = read_ip(ipf);
        let order = label_order(&ip, &Some(ord.clone()), &None);
        let e: Vec<u16> = parse_ints(e);
        let (rowc, roww) = read_wit(&format!("{}/{}", witdir, wf), inv);
        let Some(built) = build(&ip, &order) else {
            println!("class {}: the verified build refused the file", c);
            n_fail += 1;
            continue;
        };
        let gw = group_witnesses(&ip, &vecs, &e, &built.md, &built.lay);
        let split = 5usize;
        let heavy: Vec<bool> = Vec::new();
        let t1 = Instant::now();
        let (ok, rep) = ld.raise(c, &ip, &order, &vecs, &e, &rowc, &roww, 1_000_000, &gw, split, &heavy, split + 4, threads.max(1), false, 2_000_000_000);
        if ok {
            n_raise += 1;
        } else {
            n_fail += 1;
        }
        println!(
            "class {} (dimension {}): R {}, {} rows: {}: bound {} (RR {}, table {}); search nodes {} leaves {} check value {:016x}, {} refuted, {} kernel nodes; {:.1} s",
            c,
            table.dim[c],
            ip.r,
            ip.rows.len(),
            if ok { "RAISED" } else { "NOT raised" },
            ld.lb[c],
            table.rr[c],
            table.tab[c],
            rep.st.nodes.wrapping_sub(rep.njobs as u64),
            rep.st.leaves,
            rep.st.hash,
            rep.st.unsat,
            rep.st.kn_nodes,
            t1.elapsed().as_secs_f64()
        );
    }
    (n_raise, n_mono, n_fail)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut threads = 1usize;
    let mut no_kept = false;
    let mut pos: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("bad --threads");
            }
            "--no-kept" => no_kept = true,
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() < 4 {
        eprintln!("usage: ladder_v rows TABLE ROOT WITDIR [--threads N] [--no-kept] | ladder_v raise TABLE ROOT WITDIR STEPS [--threads N] | ladder_v reduce TABLE ROOT WITDIR [STEPS] [--threads N]");
        std::process::exit(2);
    }
    let table = read_table(&pos[1]);
    let root = pos[2].clone();
    let witdir = pos[3].clone();
    let inv = inverses();
    match pos[0].as_str() {
        "rows" => {
            // the premise of the dry run: the table's bounds
            let ld = Ladder::new(table.reps.clone(), table.tab.clone()).expect("the class table has an entry that is not a 9-bit vector");
            println!("dry run: the premise is the bound of Tomar's table for each of the 496 classes");
            let t0 = Instant::now();
            let (mut n_ip, mut n_ok, mut n_rows) = (0usize, 0usize, 0usize);
            for (name, ipf, e, _ord, wf) in ip_list(&root).iter() {
                let (ip, vecs) = read_ip(ipf);
                let e: Vec<u16> = parse_ints(e);
                let (rowc, roww) = read_wit(&format!("{}/{}", witdir, wf), &inv);
                let t1 = Instant::now();
                let res = ld.rows_bounded(&ip, &vecs, &e, &rowc, &roww);
                n_ip += 1;
                n_rows += ip.rows.len();
                if res.is_some() {
                    n_ok += 1;
                }
                println!(
                    "{}: R {}, {} labels, {} rows: {} ({:.2} s)",
                    name,
                    ip.r,
                    ip.nl,
                    ip.rows.len(),
                    if res.is_some() { "every row has the bound R minus its capacity" } else { "NOT bounded" },
                    t1.elapsed().as_secs_f64()
                );
            }
            println!("IPs: {} of {} with every row bounded; {} rows; {:.1} s", n_ok, n_ip, n_rows, t0.elapsed().as_secs_f64());
            if !no_kept {
                let t2 = Instant::now();
                let data = fs::read_to_string(format!("{}/inputs/tables/kept_C3eDc4d.txt", root)).expect("cannot read the kept table");
                let mut rows: Vec<Vec<u16>> = Vec::new();
                let mut caps: Vec<i64> = Vec::new();
                for line in data.lines() {
                    let v: Vec<u32> = parse_ints(line);
                    if v.len() < 3 {
                        continue;
                    }
                    caps.push(v[1] as i64);
                    rows.push(v[2..].iter().map(|&x| x as u16).collect());
                }
                let wit: Vec<Vec<i64>> = fs::read_to_string(format!("{}/kept.wit", witdir))
                    .expect("cannot read kept.wit")
                    .lines()
                    .map(|l| parse_ints(l))
                    .collect();
                assert_eq!(wit.len(), rows.len());
                let n = rows.len();
                let chunk = (n + threads - 1) / threads.max(1);
                let ldr = &ld;
                let invr = &inv;
                let parts: Vec<(usize, HashMap<usize, usize>)> = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for ((rc, cc), wc) in rows.chunks(chunk).zip(caps.chunks(chunk)).zip(wit.chunks(chunk)) {
                        hs.push(sc.spawn(move || {
                            let mut ok = 0usize;
                            let mut bad: HashMap<usize, usize> = HashMap::new();
                            for ((r, &cap), w) in rc.iter().zip(cc.iter()).zip(wc.iter()) {
                                let c = if w[0] < 0 { usize::MAX } else { w[0] as usize };
                                let sw = sym_of(invr, w[1] == 1, w[2] as u16, w[3] as u16);
                                if ldr.list_bound(r, c, &sw, 22 - cap) {
                                    ok += 1;
                                } else {
                                    *bad.entry(c).or_insert(0) += 1;
                                }
                            }
                            (ok, bad)
                        }));
                    }
                    hs.into_iter().map(|h| h.join().unwrap()).collect()
                });
                let ok: usize = parts.iter().map(|p| p.0).sum();
                let mut bad: HashMap<usize, usize> = HashMap::new();
                for p in parts.iter() {
                    for (&c, &k) in p.1.iter() {
                        *bad.entry(c).or_insert(0) += k;
                    }
                }
                let mut bl: Vec<(usize, usize)> = bad.into_iter().collect();
                bl.sort();
                println!(
                    "kept table: {} rows; {} have the bound 22 minus their capacity; {} do not, in the classes {:?} (class, rows); {:.1} s on {} threads",
                    n,
                    ok,
                    n - ok,
                    bl,
                    t2.elapsed().as_secs_f64(),
                    threads
                );
            }
        }
        "raise" => {
            if pos.len() < 5 {
                eprintln!("usage: ladder_v raise TABLE ROOT WITDIR STEPS [--threads N]");
                std::process::exit(2);
            }
            let mut ld = Ladder::new(table.reps.clone(), table.rr.clone()).expect("the class table has an entry that is not a 9-bit vector");
            println!("ladder: the premise is the bound of Rudich and Rousseau for each of the 496 classes");
            let t0 = Instant::now();
            let (n_raise, n_mono, n_fail) = run_steps(&mut ld, &table, &root, &witdir, &pos[4], threads, &inv);
            let above: Vec<usize> = (0..496).filter(|&c| ld.lb[c] > table.rr[c]).collect();
            let at_table = above.iter().filter(|&&c| ld.lb[c] == table.tab[c]).count();
            println!(
                "ladder: {} classes raised by their IPs, {} by monotonicity, {} steps failed; {} classes now have a bound above RR's, {} of them the table's bound; {:.1} s",
                n_raise,
                n_mono,
                n_fail,
                above.len(),
                at_table,
                t0.elapsed().as_secs_f64()
            );
        }
        "reduce" => {
            // the bounds: the ladder from RR's bounds, or the table's bounds as the premise
            let with_steps = pos.len() >= 5;
            let mut ld = Ladder::new(table.reps.clone(), if with_steps { table.rr.clone() } else { table.tab.clone() })
                .expect("the class table has an entry that is not a 9-bit vector");
            if with_steps {
                println!("reduce: the premise on the bounds is the bound of Rudich and Rousseau for each of the 496 classes");
                let (n_raise, n_mono, n_fail) = run_steps(&mut ld, &table, &root, &witdir, &pos[4], threads, &inv);
                println!("reduce: the ladder raised {} classes by their IPs and {} by monotonicity; {} steps failed", n_raise, n_mono, n_fail);
            } else {
                println!("reduce: the premise on the bounds is the bound of Tomar's table for each of the 496 classes");
            }
            // the group: a -> P a Q and a -> P a^T Q for the 168 x 168 pairs of invertible matrices
            let t0 = Instant::now();
            let gl: Vec<u16> = (0..512u16).filter(|&a| inv[a as usize] != 0).collect();
            let mut syms: Vec<SymW> = Vec::with_capacity(2 * gl.len() * gl.len());
            let mut gidx: HashMap<(bool, u16, u16), usize> = HashMap::new();
            for tr in [false, true] {
                for &p in gl.iter() {
                    for &q in gl.iter() {
                        gidx.insert((tr, p, q), syms.len());
                        syms.push(sym_of(&inv, tr, p, q));
                    }
                }
            }
            let ng = syms.len();
            let Some(st) = SymTab::new(&ld.trows, syms) else {
                println!("reduce: a group element failed the verified check of a symmetry of <3,3,3>");
                std::process::exit(1);
            };
            println!("group: {} elements, each a symmetry of <3,3,3> with a one-to-one map on the first factors ({:.1} s)", ng, t0.elapsed().as_secs_f64());
            let gof = |a: &[i64]| -> usize { *gidx.get(&(a[1] == 1, a[2] as u16, a[3] as u16)).expect("a group element outside the group") };
            // the closure classes
            let mut cc = cc_new(&ld);
            let ctxt = fs::read_to_string(format!("{}/closure.wit", witdir)).expect("cannot read closure.wit");
            let mut it = ctxt.lines();
            while let Some(head) = it.next() {
                let h: Vec<&str> = head.split_whitespace().collect();
                assert!(h.len() == 4 && h[0] == "K", "a block of closure.wit starts with: K class capacity n");
                let (c, k, n): (usize, u8, usize) = (h[1].parse().unwrap(), h[2].parse().unwrap(), h[3].parse().unwrap());
                let mut subs: Vec<Vec<u16>> = Vec::new();
                let mut subc: Vec<usize> = Vec::new();
                let mut subg: Vec<usize> = Vec::new();
                for _ in 0..n {
                    let a: Vec<i64> = parse_ints(it.next().expect("a short block in closure.wit"));
                    subc.push(a[0] as usize);
                    subg.push(gof(&a));
                    subs.push(a[5..].iter().map(|&x| x as u16).collect());
                }
                let ok = closure_class(&ld, &st, &mut cc, c, k, &subs, &subc, &subg);
                println!(
                    "closure class {} (dimension {}): {} the capacity {} at 22 terms, from {} subspaces inside (22 minus the bound of the class is {})",
                    c,
                    table.dim[c],
                    if ok { "HAS" } else { "has NOT" },
                    k,
                    n,
                    22 - ld.lb[c] as i64
                );
            }
            // the points
            let mut pc: Vec<usize> = vec![0; 512];
            let mut pg: Vec<usize> = vec![0; 512];
            for (v, line) in fs::read_to_string(format!("{}/points.wit", witdir)).expect("cannot read points.wit").lines().enumerate() {
                let a: Vec<i64> = parse_ints(line);
                pc[v + 1] = a[0] as usize;
                pg[v + 1] = gof(&a);
            }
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
            let mut rc: Vec<u16> = Vec::with_capacity(rows.len());
            let mut rg: Vec<u32> = Vec::with_capacity(rows.len());
            for line in fs::read_to_string(format!("{}/kept.wit", witdir)).expect("cannot read kept.wit").lines() {
                let a: Vec<i64> = parse_ints(line);
                rc.push(a[0] as u16);
                rg.push(gof(&a) as u32);
            }
            let t_read = t1.elapsed().as_secs_f64();
            let t2 = Instant::now();
            // the route's search of case II has the type condition (admis --typecut): the premise on the types
            // (Tomar's Corollary 4.6) joins the premises
            let ok = reduction_check(&ld, &st, &cc, &pc, &pg, &rows, &caps, &rc, &rg, true);
            println!(
                "reduction: {} rows of the kept table and 511 points ({:.1} s to read, {:.1} s to check): {}",
                rows.len(),
                t_read,
                t2.elapsed().as_secs_f64(),
                if ok {
                    "CHECKED: with the premise on the bounds, the premise on the types (no decomposition into 22 terms has a type that Tomar's Corollary 4.6 excludes), the completeness of the search for the admissible sets on this table and group with the type condition in case II, and no listed set with a completion, <3,3,3> has no decomposition with 22 terms or fewer"
                } else {
                    "NOT checked: a point or a row of the kept table is without its bound or capacity"
                }
            );
            std::process::exit(if ok { 0 } else { 1 });
        }
        _ => {
            eprintln!("unknown mode");
            std::process::exit(2);
        }
    }
}
