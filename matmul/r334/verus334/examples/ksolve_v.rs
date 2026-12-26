//! ksolve_v: the verified completion search (src/ksearch.rs) on the leaves of a class, one line a leaf as `csolve`
//! of the folder above writes them.
//!
//!   ksolve_v SEEDED_TSV CLASS INSTANCES [--maxnodes N] [--first K] [--gauge] [--pairsym] [--norootsym] [--raw]
//!
//! --raw: a line has the first factors as the profile search writes them (matrices of 9 bits); they are sorted and
//! mapped to coset coordinates by the verified quotient map, as ../exp/oneleaf.rs does with its own map.
//! --gauge: the rule for equal first factors (its premise: no shorter instance of the class has a completion).
//! --pairsym: the symmetry of the pairs at every node.  --norootsym: without Tomar's root rule (csolve has it
//! always).  The options are those of ../csolve.rs, so that the two programs can be compared node for node.
//!
//! SEEDED_TSV is Tomar's seeded334.tsv (the basis of the class).  The target is the quotient of <3,3,4> by the class's
//! subspace, built by verified code (`quot_functionals`, `quot_rows`, `KTab::new`).  INSTANCES has a leaf a line,
//! "name: c1 .. cL", the coset coordinates of its first factors (the format of ../leafq.py).
//! Verdicts: UNSAT (the verified search answered 0: the leaf has no completion), SAT (a completion was found; the
//! line says whether it gives T(X) for every functional when multiplied out here), ABORT (the node limit), BAD (not
//! an instance of the target).  The last line of the output has the totals.
//!
//! --lift: the lift mode of stage S9b (a point class only): what the search looks for is a completion with a small lift
//! (src/lift.rs) in the full target (<3,3,4>, or the 108 numbers of --liftfull FILE) by the point v of the class, with
//! the first factors of each leaf mapped back to 9-bit representatives of their cosets.  The rule for equal first
//! factors is off.  The symmetry rules stay on only when every element of GL4 keeps the full target (checked by
//! verified code).  "lifts N" on a line: the completions that passed the lift test.
//! --pieces NT BUDGET: each leaf through `refute_leaf_par` (src/ip_hard.rs), as a hard leaf of a raise: its search cut
//! into pieces of at most BUDGET nodes on NT threads.  Verdicts: UNSAT (refuted) or NOTREFUTED (with sat 1 when a
//! piece found a completion); the node count is that of all pieces, a piece over the budget counted too.  With
//! --maxnodes N no round starts after N nodes (then NOTREFUTED with sat 0).
#![forbid(unsafe_code)]

use mm334_verified::ip_hard::refute_leaf_par;
use mm334_verified::kstate::{Kern, LiftData};
use mm334_verified::ksym::{keeps_full, Gl4, KRoot};
use mm334_verified::top::mm334_rows;
use mm334_verified::ktab::KTab;
use mm334_verified::quo::{quot_functionals, quot_rows, qval_exec};
use std::io::{BufRead, Write};
use std::sync::Arc;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = Vec::new();
    let mut maxnodes: u64 = u64::MAX;
    let mut first: usize = usize::MAX;
    let mut gauge = false;
    let mut pairsym = false;
    let mut rootsym = true;
    let mut raw = false;
    let mut lift = false;
    let mut liftfull: Option<String> = None;
    let mut pieces: Option<(usize, u64)> = None;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--maxnodes" => {
                i += 1;
                maxnodes = args[i].parse().unwrap();
            }
            "--first" => {
                i += 1;
                first = args[i].parse().unwrap();
            }
            "--gauge" => {
                gauge = true;
            }
            "--pairsym" => {
                pairsym = true;
            }
            "--norootsym" => {
                rootsym = false;
            }
            "--pieces" => {
                let nt: usize = args[i + 1].parse().unwrap();
                let b: u64 = args[i + 2].parse().unwrap();
                pieces = Some((nt, b));
                i += 2;
            }
            "--raw" => {
                raw = true;
            }
            "--lift" => {
                lift = true;
            }
            "--liftfull" => {
                i += 1;
                liftfull = Some(args[i].clone());
            }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 3 {
        eprintln!("usage: ksolve_v SEEDED_TSV CLASS INSTANCES [--maxnodes N] [--first K] [--gauge] [--pairsym] [--norootsym]");
        std::process::exit(2);
    }
    let class: usize = pos[1].parse().unwrap();
    let mut basis: Option<Vec<u16>> = None;
    for ln in std::fs::read_to_string(&pos[0]).expect("the seeded table").lines().skip(1) {
        let f: Vec<&str> = ln.split('\t').collect();
        if f[0].parse::<usize>().unwrap() == class {
            basis = Some(f[2].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect());
        }
    }
    let basis = basis.expect("the class is in the table");
    let (fx, k) = quot_functionals(&basis);
    let rows = quot_rows(&fx, k);
    let xl = 1usize << k;
    assert!(xl >= 2);
    let tb = KTab::new(rows.clone(), xl);
    // the tables of the symmetry; without them (a table out of its bounds, or an element that does not keep the
    // target) the symmetric rules stay off
    let sya = Arc::new(Gl4::new().expect("the tables of GL4 fit their bounds"));
    let sy: &Gl4 = &sya;
    let rt = KRoot::new(&tb, sy);
    let has_sym = rt.is_some();
    let rt = rt.unwrap_or(KRoot { xcol: Vec::new(), mcol: Vec::new() });
    let mut kern = Kern::new(tb, maxnodes);
    kern.opt.gauge = gauge;
    kern.opt.rsym = rootsym && has_sym;
    kern.opt.psym = pairsym && rootsym && has_sym;
    if lift {
        assert!(basis.len() == 1, "the lift mode is for a point class");
        assert!(!gauge, "the lift mode has the rule for equal first factors off");
        let full: Vec<u16> = match &liftfull {
            Some(f) => std::fs::read_to_string(f).expect("the full target").split_whitespace().map(|x| x.parse().unwrap()).collect(),
            None => mm334_rows(),
        };
        assert!(full.len() == 108);
        if (kern.opt.rsym || kern.opt.psym) && !keeps_full(sy, &full) {
            eprintln!("an element of GL4 does not keep the full target: the symmetry rules are off");
            kern.opt.rsym = false;
            kern.opt.psym = false;
        }
        kern.lift = LiftData { on: true, full, v: basis[0], reps: Vec::new() };
    }
    eprintln!("class {} xl {} symmetry tables {} gauge {} rootsym {} pairsym {}", class, xl, has_sym, kern.opt.gauge, kern.opt.rsym, kern.opt.psym);
    let t0 = std::time::Instant::now();
    let out = std::io::stdout();
    let mut w = std::io::BufWriter::new(out.lock());
    let (mut n, mut unsat, mut sat, mut abort, mut bad, mut nodes, mut root) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let rd = std::io::BufReader::new(std::fs::File::open(&pos[2]).expect("the instance file"));
    for ln in rd.lines() {
        let ln = ln.unwrap();
        let s = ln.trim_end();
        if s.trim().is_empty() {
            continue;
        }
        if n as usize >= first {
            break;
        }
        n += 1;
        let body = match s.find(':') {
            Some(p) => &s[p + 1..],
            None => s,
        };
        let mut inst: Vec<u16> = body.split_whitespace().map(|x| x.parse().unwrap()).collect();
        if raw {
            inst.sort_unstable();
            for a in inst.iter_mut() {
                *a = qval_exec(&fx, k, *a);
            }
        }
        if let Some((nt, budget)) = pieces {
            let tp = std::time::Instant::now();
            let (ok, st) = refute_leaf_par(&rows, xl, kern.opt, budget, &inst, sya.clone(), nt, maxnodes);
            nodes += st.nodes;
            if ok {
                unsat += 1;
            } else if st.sat {
                sat += 1;
            } else {
                abort += 1;
            }
            writeln!(
                w,
                "{} {}| nodes {} pieces {} expanded {} rounds {} sat {} seconds {:.2}",
                if ok { "UNSAT" } else { "NOTREFUTED" },
                s,
                st.nodes,
                st.nsearch,
                st.nexpand,
                st.rounds,
                st.sat as u8,
                tp.elapsed().as_secs_f64()
            )
            .unwrap();
            w.flush().unwrap();
            continue;
        }
        if lift {
            // a 9-bit representative of each coset (the first one in increasing order)
            let mut reps: Vec<u16> = Vec::new();
            for &q in inst.iter() {
                let a = (1u16..512).find(|&a| qval_exec(&fx, k, a) == q).expect("a coset of the quotient");
                reps.push(a);
            }
            kern.lift.reps = reps;
            kern.lift_n = 0;
        }
        let v = kern.solve(sy, &rt, &inst);
        nodes += kern.nodes;
        let mut line = match v {
            0 => {
                unsat += 1;
                if kern.nodes <= 1 {
                    root += 1;
                }
                if lift {
                    format!("UNSAT {}| nodes {} lifts {}", s, kern.nodes, kern.lift_n)
                } else {
                    format!("UNSAT {}| nodes {}", s, kern.nodes)
                }
            }
            1 => {
                sat += 1;
                if lift {
                    format!("SAT {}| nodes {} lifts {}", s, kern.nodes, kern.lift_n)
                } else {
                    format!("SAT {}| nodes {}", s, kern.nodes)
                }
            }
            2 => {
                abort += 1;
                format!("ABORT {}| nodes {}", s, kern.nodes)
            }
            _ => {
                bad += 1;
                format!("BAD {}", s)
            }
        };
        if v == 1 {
            // multiply the completion out: for every functional X, T(X) = sum over the terms with X(a) = 1 of b c^T
            let mut ok = kern.sol_b.len() == inst.len() && kern.sol_c.len() == inst.len();
            if ok {
                for x in 1..xl {
                    let mut m = [0u16; 12];
                    for (l, &a) in inst.iter().enumerate() {
                        if (a as usize & x).count_ones() & 1 == 1 {
                            for (y, my) in m.iter_mut().enumerate() {
                                if (kern.sol_b[l] >> y) & 1 == 1 {
                                    *my ^= kern.sol_c[l];
                                }
                            }
                        }
                    }
                    for (y, my) in m.iter().enumerate() {
                        let mut t = 0u16;
                        for i in 0..k {
                            if (x >> i) & 1 == 1 {
                                t ^= rows[12 * i + y];
                            }
                        }
                        if *my != t {
                            ok = false;
                        }
                    }
                }
            }
            line.push_str(&format!(" | verified {} | B", ok as u8));
            for b in kern.sol_b.iter() {
                line.push_str(&format!(" {}", b));
            }
            line.push_str(" C");
            for c in kern.sol_c.iter() {
                line.push_str(&format!(" {}", c));
            }
        }
        writeln!(w, "{}", line).unwrap();
    }
    writeln!(
        w,
        "TOTAL class {} leaves {} UNSAT {} (with at most one node {}) SAT {} ABORT {} BAD {} nodes {} seconds {:.1}",
        class,
        n,
        unsat,
        root,
        sat,
        abort,
        bad,
        nodes,
        t0.elapsed().as_secs_f64()
    )
    .unwrap();
}
