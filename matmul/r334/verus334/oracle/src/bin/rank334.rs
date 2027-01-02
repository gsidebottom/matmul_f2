//! rank334: the one call `rank334_prove` (src/main_theorem.rs) on a route (stage S5 of PLAN_334.md).
//!
//!   rank334 TABLE_V2_TSV ROUTE_FILE [--record FILE] [--threads N] [--split D] [--maxnodes N] [--secondmax N]
//!           [--hardmax N] [--liftmax N] [--set C=B,..] [--nogauge] [--norootsym] [--nopairsym] [--lp MIN MAX] [--lpadd N]
//!           [--look K] [--sibk K]
//!
//! TABLE_V2_TSV is Tomar's table_v2.tsv: the basis of each class and its bound (the column cert_lb; no value: 0).
//! The route has one step a line, in the order of the run (`#` starts a comment):
//!
//!   raise CLASS IP_FILE     the raise of the class by its IP, from R to R + 1
//!   lift CLASS IP_FILE      the raise of a point class by its IP at the size R in lift mode: no R terms modulo the
//!                           point have a small lift (stage S9c; the rule for equal first factors is off there)
//!   tr C C2                 class C gets the bound of class C2 by the transposition
//!   mono C C2               class C gets the bound of class C2 by a containment: a map a -> P a Q (or a -> P a^T Q)
//!                           sends the representative of C into the representative of C2
//!   last C2 C3              the last step, with the classes of the two points of rank two and three (both at 27)
//!   lastfine C2 C3          the finer last step (stage S9d): C2 at 27, C3 at 26 and no small lift of 26 terms
//!
//! What this program does is not verified: it reads the files, finds the witnesses, makes the LP oracles, and hands
//! each step to the verified call when the call asks for it (`Script::next`).  The call checks everything that it
//! takes.  When it returns true the program prints the statement that is then proved: IF every class of the table
//! has the bound of the table, THEN <3,3,4> over F2 has no decomposition with 27 terms or fewer.  With --set the
//! table of the statement is the changed table (for tests: a statement about Tomar's table needs a run without it).
//!
//! Every step ends with a line in the log and, with --record, in the record file.
//!
//! The node limits of the completion search: a leaf that its first search does not refute within --maxnodes nodes
//! (default 2,000,000) is a hard leaf.  After the rounds of a raise the second pass searches the hard leaves again,
//! each on one thread, all threads at once, with the node limit --secondmax (default 300,000,000; 0: no second
//! pass).  Every hard leaf that is left is searched on all threads, one after the other, cut into pieces of at most
//! --hardmax nodes (default 1,000,000).  Lift mode cannot cut a leaf into pieces: there a
//! hard leaf would be searched again after the rounds, one after another, each on one thread while the other
//! threads wait.  So a lift step takes --liftmax (default: none) in the place of both limits: every leaf is searched
//! to its end in its job, in the rounds, and a leaf over --liftmax ends the step with NOT PROVED.
#![forbid(unsafe_code)]

use mm334_oracle::lpo::{LpOpt, LpOracle};
use mm334_oracle::route::{last_wits, mono_sym, raise_in, read_table, row_dims, tr_sym, RunOpt};
use mm334_oracle::sym334::{Classes, Gl3};
use mm334_verified::ip_entry::IpReport;
use mm334_verified::ip_run::JobPlan;
use mm334_verified::kstate::Opt;
use mm334_verified::main_theorem::{rank334_prove, Script, StepIn};
use std::io::Write;
use std::time::Instant;

enum Step {
    Raise(usize, String),
    Lift(usize, String),
    Tr(usize, usize),
    Mono(usize, usize),
    Last(usize, usize),
    LastFine(usize, usize),
}

struct Route {
    steps: Vec<Step>,
    pos: usize,
    failed: bool,
    bases: Vec<Vec<u16>>,
    cl: Classes,
    gl: Gl3,
    ro: RunOpt,
    /// The node limit of a hard leaf in a lift step (searched again on one thread; u64::MAX: none).
    liftmax: u64,
    record: Option<std::fs::File>,
    t_step: Instant,
}

impl Route {
    fn say(&mut self, s: &str) {
        println!("{}", s);
        if let Some(f) = self.record.as_mut() {
            writeln!(f, "{}", s).unwrap();
            f.flush().unwrap();
        }
    }
}

impl JobPlan for Route {
    /// No job is cut again.
    fn depth_for(&mut self, _job: &Vec<u16>) -> usize {
        0
    }
}

impl Script<LpOracle> for Route {
    fn next(&mut self, lb: &Vec<u8>) -> StepIn<LpOracle> {
        if self.failed || self.pos >= self.steps.len() {
            return StepIn::Stop;
        }
        self.t_step = Instant::now();
        let i = self.pos;
        self.pos += 1;
        match &self.steps[i] {
            Step::Raise(c, path) => {
                let (c, path) = (*c, path.clone());
                match raise_in(&path, c, &self.bases, &self.cl, &self.gl, &self.ro) {
                    Ok((x, line)) => {
                        self.say(&format!("step {}: raise of class {} (bound {} in the ladder); {}", i, c, lb[c], line));
                        StepIn::Raise(x)
                    }
                    Err(e) => {
                        self.say(&format!("step {}: raise of class {}: {}", i, c, e));
                        StepIn::Stop
                    }
                }
            }
            Step::Lift(c, path) => {
                let (c, path) = (*c, path.clone());
                let mut ro = self.ro;
                ro.opt.gauge = false;
                // lift mode cannot cut a hard leaf into pieces: every leaf is searched to its end in its job, with
                // the node limit --liftmax (a leaf over it would fail again on one thread after the rounds)
                ro.maxnodes = self.liftmax;
                ro.hardmax = self.liftmax;
                // and no second pass (it would search a leaf over --liftmax again)
                ro.secondmax = 0;
                match raise_in(&path, c, &self.bases, &self.cl, &self.gl, &ro) {
                    Ok((x, line)) => {
                        let lim = if self.liftmax == u64::MAX { "none".to_string() } else { self.liftmax.to_string() };
                        self.say(&format!("step {}: raise of class {} in lift mode (bound {} in the ladder; node limit of a leaf: {}); {}", i, c, lb[c], lim, line));
                        StepIn::RaiseLift(x)
                    }
                    Err(e) => {
                        self.say(&format!("step {}: raise of class {} in lift mode: {}", i, c, e));
                        StepIn::Stop
                    }
                }
            }
            Step::Tr(c, c2) => match tr_sym(*c, *c2, &self.bases, &self.cl, &self.gl) {
                Some(w) => StepIn::Mono { c: *c, c2: *c2, w },
                None => {
                    let (c, c2) = (*c, *c2);
                    self.say(&format!("step {}: the transpose of the representative of class {} is not in class {}", i, c, c2));
                    StepIn::Stop
                }
            },
            Step::Mono(c, c2) => match mono_sym(*c, *c2, &self.bases, &self.gl) {
                Some(w) => StepIn::Mono { c: *c, c2: *c2, w },
                None => {
                    let (c, c2) = (*c, *c2);
                    self.say(&format!("step {}: no map a -> P a Q or a -> P a^T Q sends the representative of class {} into the representative of class {}", i, c, c2));
                    StepIn::Stop
                }
            },
            Step::Last(c2, c3) => {
                let (syms, kind, wa, wb) = last_wits(&self.cl, &self.gl);
                StepIn::Last { syms, kind, wa, wb, c2: *c2, c3: *c3 }
            }
            Step::LastFine(c2, c3) => {
                let (syms, kind, wa, wb) = last_wits(&self.cl, &self.gl);
                StepIn::LastFine { syms, kind, wa, wb, c2: *c2, c3: *c3 }
            }
        }
    }

    fn done(&mut self, step: usize, kind: u8, c: usize, ok: bool, bound: u8, rep: &IpReport) {
        let secs = self.t_step.elapsed().as_secs_f64();
        let st = &rep.st;
        let line = match kind {
            0 | 3 => format!(
                "step {}: {} class {} ({} {} now); stage {}; R {} elements {} rows {} group {} (checked {}); jobs {} (rounds {}, jobs given back {}, hard leaves {}, after the second pass {}, pieces {}); nodes {} leaves {} dropped {} cuts {} failed cuts {}; refuted {} with a completion {} over the limit {} not instances {} completion nodes {} hard {}; second pass: leaves {} refuted {} with a completion {} over the limit {} completion nodes {}; open leaves {}; {:.1} s",
                step,
                match (kind, ok) {
                    (0, true) => "RAISED",
                    (0, false) => "NOT RAISED",
                    (_, true) => "NO LIFT",
                    (_, false) => "NOT PROVED no lift of",
                },
                c,
                if kind == 3 { "no small lift of" } else { "bound" },
                bound,
                rep.stage,
                rep.r,
                rep.nx,
                rep.nrows,
                rep.ng,
                rep.n_ok,
                rep.njobs,
                rep.rounds,
                rep.nspill,
                rep.nhard,
                rep.nhard2,
                rep.npieces,
                st.nodes,
                st.leaves,
                st.drop,
                st.used,
                st.rej,
                st.n_unsat,
                st.n_sat,
                st.n_abort,
                st.n_bad,
                st.kn_nodes,
                st.n_hard,
                rep.st2.leaves,
                rep.st2.n_unsat,
                rep.st2.n_sat,
                rep.st2.n_abort,
                rep.st2.kn_nodes,
                rep.open.len(),
                secs
            ),
            1 => {
                let how = match self.steps.get(step) {
                    Some(Step::Mono(_, c2)) => format!("by a containment in class {}", c2),
                    _ => "by the transposition".to_string(),
                };
                format!("step {}: {} class {} {} (bound {} now); {:.1} s", step, if ok { "BOUND" } else { "NO BOUND" }, c, how, bound, secs)
            }
            _ => format!("step {}: the last step {}; {:.1} s", step, if ok { "passed" } else { "FAILED" }, secs),
        };
        self.say(&line);
        for (h, k) in rep.open.iter().zip(rep.okind.iter()) {
            self.say(&format!("  open leaf (answer {}): elements {:?}", k, h));
        }
        if !ok {
            self.failed = true;
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = Vec::new();
    let mut record: Option<String> = None;
    let mut sets: Vec<(usize, u8)> = Vec::new();
    // the node limit of a hard leaf in a lift step (none: such a leaf is searched to its end)
    let mut liftmax: u64 = u64::MAX;
    let mut ro = RunOpt {
        nt: 1,
        split: 3,
        maxnodes: 2_000_000,
        // the size of a piece of a hard leaf (ip_hard.rs)
        hardmax: 1_000_000,
        // the node limit of the second pass over the hard leaves (ip_par.rs)
        secondmax: 300_000_000,
        opt: Opt { gauge: true, rsym: true, psym: true },
        lp: LpOpt { lpmin: 1, lpmax: 20, lpadd: 10, look: 7, inherit: true, warm: false, sibk: 4, freex: true, warmx: true, wxi: 1e-8, wtau: 0.5, inhtau: 0.5, skipx: true, hotx: 0, sepw: false, sepstop: 0, devex: false },
        lpmax_set: false,
        spill_min: 20_000,
        auto_point: true,
    };
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--record" => {
                i += 1;
                record = Some(args[i].clone());
            }
            "--threads" => {
                i += 1;
                ro.nt = args[i].parse().unwrap();
            }
            "--split" => {
                i += 1;
                ro.split = args[i].parse().unwrap();
            }
            "--maxnodes" => {
                i += 1;
                ro.maxnodes = args[i].parse().unwrap();
            }
            "--hardmax" => {
                i += 1;
                ro.hardmax = args[i].parse().unwrap();
            }
            "--secondmax" => {
                i += 1;
                ro.secondmax = args[i].parse().unwrap();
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
                // the nodes that a job must have before it may spill
                i += 1;
                ro.spill_min = args[i].parse().unwrap();
            }
            "--nospill" => ro.spill_min = u64::MAX,
            "--nogauge" => ro.opt.gauge = false,
            "--norootsym" => ro.opt.rsym = false,
            "--nopairsym" => ro.opt.psym = false,
            "--lp" => {
                ro.lp.lpmin = args[i + 1].parse().unwrap();
                ro.lp.lpmax = args[i + 2].parse().unwrap();
                ro.lpmax_set = true;
                i += 2;
            }
            "--lpadd" => {
                i += 1;
                ro.lp.lpadd = args[i].parse().unwrap();
            }
            "--look" => {
                i += 1;
                ro.lp.look = args[i].parse().unwrap();
            }
            "--sibk" => {
                i += 1;
                ro.lp.sibk = args[i].parse().unwrap();
            }
            "--plain" => {
                // without the settings of ../../../run_plane4.sh (the warm LP, the free child, the rows of a child by slack)
                ro.lp.freex = false;
                ro.lp.warmx = false;
                ro.lp.inhtau = -1.0;
                ro.lp.skipx = false;
                ro.auto_point = false;
            }
            "--freex" => ro.lp.freex = true,
            "--warmx" => ro.lp.warmx = true,
            "--skipx" => ro.lp.skipx = true,
            "--sepw" => ro.lp.sepw = true,
            "--devex" => ro.lp.devex = true,
            "--sepstop" => {
                i += 1;
                ro.lp.sepstop = args[i].parse().unwrap();
            }
            "--wtau" => {
                i += 1;
                ro.lp.wtau = args[i].parse().unwrap();
            }
            "--point" => {
                // the settings of ../../../run_plane4.sh for a point IP (beside the tuned settings): HOTX=1024,
                // WTAU=0.1, WDEVEX=1, SEPSTOP=40, --lpadd 40, --look 8
                ro.lp.hotx = 1024;
                ro.lp.wtau = 0.1;
                ro.lp.devex = true;
                ro.lp.sepw = true;
                ro.lp.sepstop = 40;
                ro.lp.lpadd = 40;
                ro.lp.look = 8;
            }
            "--hotx" => {
                i += 1;
                ro.lp.hotx = args[i].parse().unwrap();
            }
            "--inhtau" => {
                i += 1;
                ro.lp.inhtau = args[i].parse().unwrap();
            }
            "--tuned" => {
                // the settings of ../../../run_plane4.sh: WARMX=1 WXI=1e-8 FREEX=1 INHTAU=0.5
                ro.lp.warmx = true;
                ro.lp.freex = true;
                ro.lp.inhtau = 0.5;
                ro.lp.skipx = true;
            }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 2 {
        eprintln!("usage: rank334 TABLE_V2_TSV ROUTE_FILE [--record FILE] [--threads N] [--split D] [--maxnodes N] [--secondmax N] [--hardmax N] [--liftmax N] [--set C=B,..] [--nogauge] [--norootsym] [--nopairsym] [--lp MIN MAX] [--lpadd N] [--look K] [--sibk K]");
        std::process::exit(2);
    }
    let t0 = Instant::now();
    let (bases, mut tab) = read_table(&pos[0]);
    for &(c, b) in sets.iter() {
        tab[c] = b;
    }
    // the route, and the dimensions of the subspaces whose classes its steps need
    let mut steps: Vec<Step> = Vec::new();
    let mut dims = [false; 10];
    // the IP files of the route are named from the folder of the route file
    let rdir = std::path::Path::new(&pos[1]).parent().map(|d| d.to_path_buf()).unwrap_or_default();
    for ln in std::fs::read_to_string(&pos[1]).expect("the route file").lines() {
        let ln = ln.split('#').next().unwrap();
        let f: Vec<&str> = ln.split_whitespace().collect();
        if f.is_empty() {
            continue;
        }
        match f[0] {
            "raise" => {
                let c: usize = f[1].parse().unwrap();
                let path = rdir.join(f[2]).to_string_lossy().to_string();
                row_dims(&path, &bases[c], &mut dims);
                steps.push(Step::Raise(c, path));
            }
            "tr" => {
                let c: usize = f[1].parse().unwrap();
                dims[bases[c].len()] = true;
                steps.push(Step::Tr(c, f[2].parse().unwrap()));
            }
            "mono" => {
                let (c, c2): (usize, usize) = (f[1].parse().unwrap(), f[2].parse().unwrap());
                assert!(c < bases.len() && c2 < bases.len(), "a class of the route that is not in the table: {}", ln);
                steps.push(Step::Mono(c, c2));
            }
            "lift" => {
                let c: usize = f[1].parse().unwrap();
                let path = rdir.join(f[2]).to_string_lossy().to_string();
                row_dims(&path, &bases[c], &mut dims);
                steps.push(Step::Lift(c, path));
            }
            "last" => {
                dims[1] = true;
                steps.push(Step::Last(f[1].parse().unwrap(), f[2].parse().unwrap()));
            }
            "lastfine" => {
                dims[1] = true;
                steps.push(Step::LastFine(f[1].parse().unwrap(), f[2].parse().unwrap()));
            }
            _ => panic!("a line of the route that is not a step: {}", ln),
        }
    }
    let gl = Gl3::new();
    let cl = Classes::new(&bases, &dims, &gl);
    let nsteps = steps.len();
    let rec = record.map(|p| std::fs::OpenOptions::new().create(true).append(true).open(p).expect("the record file"));
    let mut route = Route { steps, pos: 0, failed: false, bases: bases.clone(), cl, gl, ro, liftmax, record: rec, t_step: Instant::now() };
    let table_words = if sets.is_empty() {
        "Tomar's table (table_v2.tsv, the column cert_lb)".to_string()
    } else {
        format!(
            "Tomar's table with the bounds {:?} changed (a statement about the changed table, not about his; with the records of earlier runs that proved those bounds on his table it gives the statement about his table)",
            sets
        )
    };
    route.say(&format!("rank334: {} classes, {} steps, {} threads; the table: {}; setup {:.1} s", bases.len(), nsteps, ro.nt, table_words, t0.elapsed().as_secs_f64()));
    let (ok, lb) = rank334_prove(&bases, &tab, &mut route, nsteps + 1);
    // the bounds of the ladder at the end: the call proves them under the premise on the table, also when it stops
    // early.  A later run can take them with --set
    let raised: Vec<String> = (0..lb.len()).filter(|&c| lb[c] != tab[c]).map(|c| format!("{}={}", c, lb[c])).collect();
    route.say(&format!(
        "bounds above the table at the end (proved by the call under the premise that every class of {} has its bound): {}",
        table_words,
        if raised.is_empty() { "none".to_string() } else { raised.join(",") }
    ));
    if ok {
        route.say(&format!(
            "PROVED by the verified call rank334_prove: IF every class of {} has its bound, THEN <3,3,4> over F2 has no decomposition with 27 terms or fewer; {:.1} s",
            table_words,
            t0.elapsed().as_secs_f64()
        ));
    } else {
        route.say(&format!("NOT PROVED: the call returned false; {:.1} s", t0.elapsed().as_secs_f64()));
        std::process::exit(1);
    }
}
