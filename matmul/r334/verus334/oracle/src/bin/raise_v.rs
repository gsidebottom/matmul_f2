//! raise_v: steps of the verified ladder, in the order given (stage S4 of PLAN_334.md).
//!
//!   raise_v TABLE_V2_TSV STEP.. [--threads N] [--split D] [--maxnodes N] [--secondmax N] [--hardmax N] [--liftmax N]
//!           [--set C=B,..]
//!           [--nogauge] [--norootsym] [--nopairsym] [--lp MIN MAX] [--lpadd N] [--look K] [--sibk K] [--noinherit]
//!
//! A STEP is `IP_FILE:CLASS` (the raise of the class by its IP, from R to R + 1), `tr:C:C2` (class C gets the
//! bound that the ladder has for class C2: the transposition maps the representative of C onto a subspace of the
//! class C2), or `lift:IP_FILE:CLASS` (stage S9c: the raise of the point class in lift mode, which proves that no
//! R terms modulo the point have a small lift; the rule for equal first factors is off there).  The steps run
//! through one ladder, so a later step can use the bound of an earlier one.
//!
//! A leaf that its first completion search does not refute within --maxnodes nodes (default 2,000,000) is a hard
//! leaf.  In a raise the second pass searches the hard leaves again, each on one thread, all threads at once, with
//! the node limit --secondmax (default 300,000,000; 0: no second pass); every hard leaf that is left is searched on
//! all threads, cut into pieces of at most --hardmax nodes (default 1,000,000).  Lift mode cannot cut a leaf into pieces, so a lift step takes --liftmax (default: none) in the place
//! of both limits: every leaf is searched to its end in its job, and a leaf over --liftmax ends the step with NOT
//! PROVED.
//!
//! TABLE_V2_TSV is Tomar's table_v2.tsv: the basis of each class (column 3) and its bound (column cert_lb; a class
//! without a value there gets the bound 0).  --set changes bounds of the table before the ladder starts: the
//! statement of the run then has that changed table as its premise, and every result line says so.
//!
//! What the program does that is not verified: it reads the files, finds the witnesses (the class of the space of
//! every row with a symmetry onto the representative, a symmetry for every group element of an IP, the symmetry of
//! a step by the transposition), and makes the LP oracles for the model.  Then `Ladder::raise` and `Ladder::mono`
//! (verified) do the rest: they check every witness; a raise builds the model again, runs the search on the threads,
//! and gives the class the bound R + 1 only when the theorem of the raise holds.  A step prints "RAISED" or "BOUND"
//! with the class and the bound, or "NOT RAISED" with the stage that failed; then the program stops with status 1.
#![forbid(unsafe_code)]

use mm334_oracle::ipfile::{read_ipfile, Ip};
use mm334_oracle::lpo::{LpOpt, LpOracle, SpillShared};
use mm334_oracle::route::point_settings;
use mm334_oracle::sym334::{group_wits, mtr, row_wits, rref, span, Classes, Gl3, G};
use mm334_verified::ip_build::build;
use mm334_verified::ip_run::JobPlan;
use mm334_verified::kstate::Opt;
use mm334_verified::ladder::Ladder;
use mm334_verified::qmap::QMap;
use std::collections::HashMap;
use std::time::Instant;

/// No job is cut again.
struct NoPlan;

impl JobPlan for NoPlan {
    fn depth_for(&mut self, _job: &Vec<u16>) -> usize {
        0
    }
}

/// The bases and the bounds of the classes of table_v2.tsv.
fn read_table(path: &str) -> (Vec<Vec<u16>>, Vec<u8>) {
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = Vec::new();
    let mut nt: usize = 1;
    let mut split: usize = 3;
    let mut maxnodes: u64 = 2_000_000;
    // the size of a piece of a hard leaf (ip_hard.rs)
    let mut hardmax: u64 = 1_000_000;
    // the node limit of the second pass over the hard leaves (ip_par.rs; 0: none)
    let mut secondmax: u64 = 300_000_000;
    // the node limit of a hard leaf in a lift step (none: such a leaf is searched to its end)
    let mut liftmax: u64 = u64::MAX;
    let mut sets: Vec<(usize, u8)> = Vec::new();
    let mut opt = Opt { gauge: true, rsym: true, psym: true };
    let mut lpopt = LpOpt { lpmin: 1, lpmax: 20, lpadd: 10, look: 7, inherit: true, warm: false, sibk: 4, freex: true, warmx: true, wxi: 1e-8, wtau: 0.5, inhtau: 0.5, skipx: true, hotx: 0, sepw: false, sepstop: 0, devex: false };
    let mut lpmax_set = false;
    let mut spill_min: u64 = 20_000;
    let mut auto_point = true;
    // negative tests of the lift mode (runs/s9/gate_raise.sh): a wrong full witness, the rule for equal first factors
    let mut bad_fwit = false;
    let mut lift_gauge = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                nt = args[i].parse().unwrap();
            }
            "--split" => {
                i += 1;
                split = args[i].parse().unwrap();
            }
            "--maxnodes" => {
                i += 1;
                maxnodes = args[i].parse().unwrap();
            }
            "--hardmax" => {
                i += 1;
                hardmax = args[i].parse().unwrap();
            }
            "--secondmax" => {
                i += 1;
                secondmax = args[i].parse().unwrap();
            }
            "--liftmax" => {
                i += 1;
                liftmax = args[i].parse().unwrap();
            }
            "--set" => {
                i += 1;
                for e in args[i].split(',') {
                    let (c, b) = e.split_once('=').expect("--set C=B,..");
                    sets.push((c.parse().unwrap(), b.parse().unwrap()));
                }
            }
            "--spill" => {
                i += 1;
                spill_min = args[i].parse().unwrap();
            }
            "--nospill" => spill_min = u64::MAX,
            "--badfwit" => bad_fwit = true,
            "--liftgauge" => lift_gauge = true,
            "--nogauge" => opt.gauge = false,
            "--norootsym" => opt.rsym = false,
            "--nopairsym" => opt.psym = false,
            "--lp" => {
                lpopt.lpmin = args[i + 1].parse().unwrap();
                lpopt.lpmax = args[i + 2].parse().unwrap();
                lpmax_set = true;
                i += 2;
            }
            "--lpadd" => {
                i += 1;
                lpopt.lpadd = args[i].parse().unwrap();
            }
            "--look" => {
                i += 1;
                lpopt.look = args[i].parse().unwrap();
            }
            "--sibk" => {
                i += 1;
                lpopt.sibk = args[i].parse().unwrap();
            }
            "--noinherit" => lpopt.inherit = false,
            "--plain" => {
                // without the settings of ../../../run_plane4.sh (the warm LP, the free child, the rows of a child by slack)
                lpopt.freex = false;
                lpopt.warmx = false;
                lpopt.inhtau = -1.0;
                lpopt.skipx = false;
                auto_point = false;
            }
            "--freex" => lpopt.freex = true,
            "--warmx" => lpopt.warmx = true,
            "--skipx" => lpopt.skipx = true,
            "--sepw" => lpopt.sepw = true,
            "--devex" => lpopt.devex = true,
            "--sepstop" => {
                i += 1;
                lpopt.sepstop = args[i].parse().unwrap();
            }
            "--wtau" => {
                i += 1;
                lpopt.wtau = args[i].parse().unwrap();
            }
            "--point" => {
                // the settings of ../../../run_plane4.sh for a point IP (beside the tuned settings): HOTX=1024,
                // WTAU=0.1, WDEVEX=1, SEPSTOP=40, --lpadd 40, --look 8
                lpopt.hotx = 1024;
                lpopt.wtau = 0.1;
                lpopt.devex = true;
                lpopt.sepw = true;
                lpopt.sepstop = 40;
                lpopt.lpadd = 40;
                lpopt.look = 8;
            }
            "--hotx" => {
                i += 1;
                lpopt.hotx = args[i].parse().unwrap();
            }
            "--inhtau" => {
                i += 1;
                lpopt.inhtau = args[i].parse().unwrap();
            }
            "--tuned" => {
                // the settings of ../../../run_plane4.sh: WARMX=1 WXI=1e-8 FREEX=1 INHTAU=0.5
                lpopt.warmx = true;
                lpopt.freex = true;
                lpopt.inhtau = 0.5;
                lpopt.skipx = true;
            }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() < 2 {
        eprintln!("usage: raise_v TABLE_V2_TSV STEP.. [--threads N] [--split D] [--maxnodes N] [--secondmax N] [--hardmax N] [--liftmax N] [--set C=B,..] [--nogauge] [--norootsym] [--nopairsym] [--lp MIN MAX] [--lpadd N] [--look K] [--sibk K] [--noinherit]\n  STEP: IP_FILE:CLASS, tr:C:C2 or lift:IP_FILE:CLASS");
        std::process::exit(2);
    }
    let t0 = Instant::now();
    let premise = if sets.is_empty() { String::new() } else { format!("; premise: Tomar's table with the bounds {:?} changed", sets) };
    // the table and the ladder
    let (bases, mut tab) = read_table(&pos[0]);
    for &(c, b) in sets.iter() {
        tab[c] = b;
    }
    let reps: Vec<Vec<u16>> = bases.iter().map(|b| span(b)).collect();
    let mut ld = Ladder::new(reps, tab.clone()).expect("the ladder refuses the table");
    let gl = Gl3::new();
    // the steps, and the dimensions of the subspaces whose classes they need
    enum Step {
        Raise(String, usize, bool),
        Tr(usize, usize),
    }
    let mut steps: Vec<Step> = Vec::new();
    let mut dims = [false; 10];
    for st in pos[1..].iter() {
        if let Some(rest) = st.strip_prefix("tr:") {
            let (c, c2) = rest.split_once(':').expect("tr:C:C2");
            let (c, c2): (usize, usize) = (c.parse().unwrap(), c2.parse().unwrap());
            dims[bases[c].len()] = true;
            steps.push(Step::Tr(c, c2));
        } else {
            let (lift, st) = match st.strip_prefix("lift:") {
                Some(rest) => (true, rest),
                None => (false, st.as_str()),
            };
            let (path, c) = st.rsplit_once(':').expect("IP_FILE:CLASS");
            let class: usize = c.parse().unwrap();
            let (ip, vecs, _) = read_ipfile(path);
            for i in 0..ip.rows.len() {
                if ip.caps[i] < ip.r as i64 {
                    let mut basis = bases[class].clone();
                    basis.extend(ip.rows[i].iter().map(|&l| vecs[l as usize] as u16));
                    dims[rref(&basis).len()] = true;
                }
            }
            steps.push(Step::Raise(path.to_string(), class, lift));
        }
    }
    let cl = Classes::new(&bases, &dims, &gl);
    println!("the classes of the subspaces of {} dimensions: {} subspaces, {:.1} s", dims.iter().filter(|d| **d).count(), cl.map.len(), t0.elapsed().as_secs_f64());
    for st in steps.iter() {
        match st {
            Step::Tr(c, c2) => {
                // the transposes of the vectors of the basis of C span a subspace of some class; with a symmetry
                // a -> P a Q onto the representative of that class, a -> P a^T Q maps the representative of C onto it
                let tb: Vec<u16> = bases[*c].iter().map(|&v| mtr(v)).collect();
                let found = cl.find(&tb);
                let ok = match found {
                    Some((c3, g)) if c3 == *c2 => ld.mono(*c, *c2, &G { p: g.p, q: g.q, tr: true }.symw(&gl)),
                    _ => false,
                };
                if ok {
                    println!("BOUND class {} has the bound {} of class {} by the transposition{}", c, ld.lb[*c], c2, premise);
                } else {
                    println!("NOT RAISED class {} by the transposition from class {} (the transpose of its representative is in class {:?})", c, c2, found.map(|x| x.0));
                    std::process::exit(1);
                }
            }
            Step::Raise(path, class, lift) => {
                let class = *class;
                let lift = *lift;
                let t1 = Instant::now();
                let (ip, vecs, ks) = read_ipfile(path);
                let e = bases[class].clone();
                let order: Vec<usize> = (0..ip.nl).collect();
                let r = ip.r;
                println!(
                    "class {} (dimension {}, bound {} in the ladder), IP {}: R {} labels {} rows {} permutations {}{}",
                    class,
                    e.len(),
                    ld.lb[class],
                    path,
                    r,
                    ip.nl,
                    ip.rows.len(),
                    ip.perms.len(),
                    if lift { "; lift mode" } else { "" }
                );
                // the model, as the verified raise will build it again: for the witnesses of the group and the oracles
                let b = build(&ip, &order).expect("the build refuses the IP");
                let qm = QMap::new(&e).expect("the map modulo E fails a check");
                let (syms, rowc, rowg) = row_wits(&ip, &vecs, &e, &cl, &gl).expect("a row without a class");
                let nsym = syms.len();
                let mut wits = group_wits(&ip, &vecs, &e, &b.md, &b.lay, &qm, &gl);
                if bad_fwit {
                    // a wrong P for the first group element with a witness: the verified check must refuse it
                    if let Some(Some(w)) = wits.iter_mut().find(|w| w.is_some()) {
                        w.fprow[0] ^= 1;
                    }
                }
                let n_wit = wits.iter().filter(|w| w.is_some()).count();
                println!(
                    "model: {} elements, {} rows, {} group elements ({} with a symmetry); {} symmetries for the rows; witnesses {:.1} s",
                    b.md.nx,
                    b.md.rows.len(),
                    b.md.ng,
                    n_wit,
                    nsym,
                    t1.elapsed().as_secs_f64()
                );
                // the oracles: the rows of the model with the number k of their line in the file
                let mut kmap: HashMap<Vec<usize>, usize> = HashMap::new();
                for (i, row) in ip.rows.iter().enumerate() {
                    let mut ls: Vec<usize> = row.iter().map(|&l| l as usize).collect();
                    ls.sort_unstable();
                    kmap.insert(ls, ks[i]);
                }
                let oip = Ip::from_model(&b.md, &b.lay, ip.nl, &|ls: &[usize]| *kmap.get(ls).unwrap_or(&0));
                let mut lo = lpopt;
                let point = auto_point && ip.nl > 64;
                if point {
                    point_settings(&mut lo);
                }
                if !lpmax_set {
                    // the LP to depth R - 4 for a plane IP and to R - 1 for a point IP (LPBACK of ../../../run_plane4.sh)
                    lo.lpmax = r.saturating_sub(if point { 1 } else { 4 }).max(1);
                }
                let spsh = SpillShared::new();
                let orcs: Vec<LpOracle> = (0..nt.max(1))
                    .map(|_| {
                        let mut o = LpOracle::new(&oip, lo);
                        o.set_spill(spsh.clone(), spill_min);
                        o
                    })
                    .collect();
                drop(b);
                // the raise
                let t2 = Instant::now();
                let (ok, rep) = if lift {
                    let mut lopt = opt;
                    lopt.gauge = lift_gauge;
                    ld.raise_lift(class, &ip, &order, &vecs, &e, syms, &rowc, &rowg, &wits, orcs, &mut NoPlan, split, 0, lopt, liftmax, liftmax, 0)
                } else {
                    ld.raise(class, &ip, &order, &vecs, &e, syms, &rowc, &rowg, &wits, orcs, &mut NoPlan, split, 0, opt, maxnodes, hardmax, secondmax)
                };
                let secs = t2.elapsed().as_secs_f64();
                let st = &rep.st;
                println!(
                    "stage {}; model R {} elements {} rows {} group {}; xl {}; group elements with witnesses {} checked {}; jobs {} (top nodes {}); rounds {}, jobs given back {}, hard leaves {} (after the second pass {}, pieces {})",
                    rep.stage, rep.r, rep.nx, rep.nrows, rep.ng, rep.xl, rep.n_wit, rep.n_ok, rep.njobs, rep.top_nodes, rep.rounds, rep.nspill, rep.nhard, rep.nhard2, rep.npieces
                );
                println!(
                    "search: nodes {} leaves {} dropped {} cuts used {} cuts that failed their check {}; completion search: refuted {} with a completion {} over the limit {} not instances {} nodes {} hard {}; every job ran: {}; {:.1} s on {} threads",
                    st.nodes, st.leaves, st.drop, st.used, st.rej, st.n_unsat, st.n_sat, st.n_abort, st.n_bad, st.kn_nodes, st.n_hard, rep.ran_all, secs, nt
                );
                let s2 = &rep.st2;
                println!(
                    "second pass: leaves {} refuted {} with a completion {} over the limit {} not instances {} nodes {}; hard leaves left for the pieces {}",
                    s2.leaves, s2.n_unsat, s2.n_sat, s2.n_abort, s2.n_bad, s2.kn_nodes, rep.nhard2
                );
                for (h, k) in rep.open.iter().zip(rep.okind.iter()) {
                    println!(
                        "open leaf (answer {}: {}): elements {:?}",
                        k,
                        match k {
                            1 => "a completion was found",
                            2 => "the node limit",
                            _ => "not an instance",
                        },
                        h
                    );
                }
                if ok && lift {
                    println!("NO LIFT class {} at R = {}: no {} terms modulo its point have a small lift; {} leaves, all refuted in lift mode{}", class, ld.nl[class], r, st.leaves, premise);
                } else if ok {
                    println!("RAISED class {} from {} to {}: {} leaves, all refuted{}", class, r, ld.lb[class], st.leaves, premise);
                } else if lift {
                    println!("NOT PROVED no lift of class {} at R = {} (stage {})", class, r, rep.stage);
                    std::process::exit(1);
                } else {
                    println!("NOT RAISED class {} at R = {} (stage {})", class, r, rep.stage);
                    std::process::exit(1);
                }
            }
        }
    }
}
