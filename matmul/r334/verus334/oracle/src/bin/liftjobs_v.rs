//! liftjobs_v: a test of the lift mode of the threads of a raise (stage S9c of PLAN_334.md) on given leaves.
//!
//!   liftjobs_v IP_FILE SAT_LINES V [--lift] [--threads N] [--maxnodes N] [--secondmax N] [--hardmax N] [--liftmax N]
//!
//! SAT_LINES holds lines `SAT a_1 .. a_R | ...` (the leaves with a completion of the main session's leaf checker:
//! the first factors as 9-bit vectors).  Each line becomes a job of full length: the elements of the model whose
//! labels have the cosets of the first factors modulo the point V.  The verified `run_threads` (ip_par.rs) then runs
//! those jobs with the shared data of a raise (KShared), in lift mode with --lift (the full target <3,3,4>, the
//! point V, the vector of the label of each element as its representative), else in the normal mode without the rule
//! for equal first factors.  It prints what `run_threads` reports: in lift mode a leaf whose completions all pass
//! the lift test is refuted; in the normal mode a leaf with a completion is not.
//!
//! --maxnodes N: the node limit of the first completion search of a leaf (default 10,000,000); a leaf over it is a
//! hard leaf.  --hardmax N: in the normal mode, the size of a piece of a hard leaf (default 100,000,000).
//! --liftmax N: in lift mode, the node limit of a hard leaf, searched again on one thread (default: none).
//! --secondmax N: the node limit of the second pass over the hard leaves (each leaf on one thread, all threads at
//! once; default 0: no second pass), in either mode.
//!
//! Not a proof of anything about the IP: the jobs cover only the given leaves.
#![forbid(unsafe_code)]

use mm334_oracle::ipfile::{read_ipfile, Ip};
use mm334_oracle::lpo::{LpOpt, LpOracle};
use mm334_oracle::route::point_settings;
use mm334_verified::ip_build::build;
use mm334_verified::ip_entry::element_values;
use mm334_verified::ip_par::{run_threads, KShared};
use mm334_verified::kleaf::LiftIn;
use mm334_verified::kstate::Opt;
use mm334_verified::ksym::Gl4;
use mm334_verified::qmap::QMap;
use mm334_verified::quo::quot_rows;
use mm334_verified::raise_lift::element_reps;
use mm334_verified::top::mm334_rows;
use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = Vec::new();
    let mut lift = false;
    let mut nt: usize = 1;
    let mut maxnodes: u64 = 10_000_000;
    let mut hardmax: u64 = 100_000_000;
    let mut liftmax: u64 = u64::MAX;
    let mut secondmax: u64 = 0;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--lift" => lift = true,
            "--threads" => {
                i += 1;
                nt = args[i].parse().unwrap();
            }
            "--maxnodes" => {
                i += 1;
                maxnodes = args[i].parse().unwrap();
            }
            "--hardmax" => {
                i += 1;
                hardmax = args[i].parse().unwrap();
            }
            "--liftmax" => {
                i += 1;
                liftmax = args[i].parse().unwrap();
            }
            "--secondmax" => {
                i += 1;
                secondmax = args[i].parse().unwrap();
            }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 3 {
        eprintln!("usage: liftjobs_v IP_FILE SAT_LINES V [--lift] [--threads N] [--maxnodes N] [--secondmax N] [--hardmax N] [--liftmax N]");
        std::process::exit(2);
    }
    let t0 = Instant::now();
    let v: u16 = pos[2].parse().unwrap();
    let (ip, vecs, ks) = read_ipfile(&pos[0]);
    let order: Vec<usize> = (0..ip.nl).collect();
    let b = build(&ip, &order).expect("the build refuses the IP");
    let e = vec![v];
    let qm = QMap::new(&e).expect("the map modulo the point fails a check");
    let trows = quot_rows(&qm.fx, qm.k);
    let ival = element_values(&b, &vecs, &qm).expect("a label without a vector");
    let rvec = element_reps(&b, &vecs).expect("a label without a vector");
    // the label of each coset
    let mut label = vec![usize::MAX; 512];
    for (l, &w) in vecs.iter().enumerate().take(ip.nl) {
        label[w as usize] = l;
        label[(w as usize) ^ (v as usize)] = l;
    }
    // the jobs: one for each SAT line
    let txt = std::fs::read_to_string(&pos[1]).expect("the SAT lines");
    let mut jobs: Vec<Vec<u16>> = Vec::new();
    for ln in txt.lines().filter(|l| l.starts_with("SAT")) {
        let a: Vec<usize> = ln[3..].split('|').next().unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let mut count: HashMap<usize, usize> = HashMap::new();
        for &x in a.iter() {
            let l = label[x];
            assert!(l != usize::MAX, "a first factor outside the labels: {}", x);
            *count.entry(l).or_insert(0) += 1;
        }
        let mut el: Vec<u16> = Vec::new();
        for (&l, &k) in count.iter() {
            for j in 0..k {
                el.push((b.lay.fst[l] as usize + j) as u16);
            }
        }
        el.sort_unstable();
        assert_eq!(el.len(), ip.r, "a SAT line with another number of terms");
        jobs.push(el);
    }
    println!("{} jobs of full length from {}; R {} elements {} group elements {}; {:.1} s", jobs.len(), pos[1], ip.r, b.md.nx, b.md.ng, t0.elapsed().as_secs_f64());
    // the oracles, as raise_v makes them for a point IP
    let mut kmap: HashMap<Vec<usize>, usize> = HashMap::new();
    for (i, row) in ip.rows.iter().enumerate() {
        let mut ls: Vec<usize> = row.iter().map(|&l| l as usize).collect();
        ls.sort_unstable();
        kmap.insert(ls, ks[i]);
    }
    let oip = Ip::from_model(&b.md, &b.lay, ip.nl, &|ls: &[usize]| *kmap.get(ls).unwrap_or(&0));
    let mut lo = LpOpt { lpmin: 1, lpmax: 20, lpadd: 10, look: 7, inherit: true, warm: false, sibk: 4, freex: true, warmx: true, wxi: 1e-8, wtau: 0.5, inhtau: 0.5, skipx: true, hotx: 0, sepw: false, sepstop: 0, devex: false };
    point_settings(&mut lo);
    lo.lpmax = ip.r.saturating_sub(1).max(1);
    let orcs: Vec<LpOracle> = (0..nt.max(1)).map(|_| LpOracle::new(&oip, lo)).collect();
    let sy = Arc::new(Gl4::new().expect("the tables of GL4"));
    let li = if lift {
        LiftIn { on: true, full: mm334_rows(), v, rvec }
    } else {
        LiftIn { on: false, full: Vec::new(), v: 0, rvec: Vec::new() }
    };
    let sh = KShared { md: b.md, trows, xl: qm.lift.len(), ival, opt: Opt { gauge: false, rsym: true, psym: true }, maxnodes, hardmax: if lift { liftmax } else { hardmax }, secondmax, lift: li };
    let t1 = Instant::now();
    let (ok, out) = run_threads(sh, jobs, sy, orcs);
    let st = &out.st;
    println!(
        "{}: every job ran {}; leaves {} refuted {} with a completion {} over the limit {} not instances {}; nodes of the completion search {}; hard leaves {}; {:.1} s on {} threads",
        if lift { "lift mode" } else { "normal mode" },
        out.ran_all,
        st.leaves,
        st.n_unsat,
        st.n_sat,
        st.n_abort,
        st.n_bad,
        st.kn_nodes,
        out.nhard,
        t1.elapsed().as_secs_f64(),
        nt
    );
    let s2 = &out.st2;
    println!(
        "second pass: leaves {} refuted {} with a completion {} over the limit {} not instances {}; nodes of its completion search {}; hard leaves left for the pieces {}; rounds of both passes {}",
        s2.leaves, s2.n_unsat, s2.n_sat, s2.n_abort, s2.n_bad, s2.kn_nodes, out.nhard2, out.rounds
    );
    for (h, k) in out.open.iter().zip(out.okind.iter()) {
        println!("open leaf (answer {}): elements {:?}", k, h);
    }
    println!("{}", if ok { "ALL REFUTED" } else { "NOT ALL REFUTED" });
}
