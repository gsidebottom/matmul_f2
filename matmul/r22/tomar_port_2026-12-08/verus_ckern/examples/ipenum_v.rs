// ipenum_v: the verified search of src/ip_search.rs on an IP file in Tomar's format, for runs against
// ../classes/ipenum.rs.  The model comes from the verified build of src/ip_build.rs (stage 4 of PLAN_ipenum.md);
// this driver only reads the file and the order of the labels.  The search has ipenum's canonicity test (stage 3),
// so its counts must equal ipenum's on the same IP and order.
//
// With --check-model the driver also builds the model with a copy of ipenum's load_model (the driver's model
// before stage 4) and compares the two models, field by field.
//
// With --complete --E e1,e2,.. (stage 5) every leaf goes to the verified kernel, as in ipenum: the target is <3,3,3>
// with its first factor taken modulo the span of E (src/ip_leaf.rs), --maxnodes is the kernel's node limit, and
// --hard-out FILE gets the leaves that the kernel did not refute, one a line, as the vectors of their labels (as
// ipenum's --hard-out).  The driver also checks the value of every element against a copy of ipenum's table lt.
//
// With --split D (stage 6, 0 < D < r) the search runs as ipenum's: the verified top search (src/ip_job.rs,
// run_split) lists the nodes of depth D as jobs, and threads (--threads N, or IPENUM_THREADS; 1 by default) take the
// jobs one at a time, each thread with its own search, kernel and hard list.  Each job is run by the verified
// run_job, which keeps the depths that the job shares with the thread's previous job.  --job-stats FILE gets one
// line a job, as ipenum's job log: "index name nodes leaves check seconds 1 refuted satisfiable over-the-limit
// kernel-nodes", in the order of the jobs.  With --whole the split search runs on one thread through the verified
// run_split_search instead, which proves the jobs together cover the search; it writes no job lines.  The threads,
// the order in which they take the jobs, and the files stay outside the proof.
//
// With --theorem (stage 7) the driver finds, for every group element of the model, the witnesses that the verified
// check needs (group_witnesses, not verified): the permutation of the file whose lift it is, its inverse, for each row
// of the file the row of its preimage, and a symmetry of <3,3,3> fixing E that induces it.  Then one verified call,
// ip_prove (src/ip_entry.rs, the entry point), does the rest.  It has no precondition: it builds the model again, sets
// up the leaf, checks each group element with its witnesses (GroupCheck::check, src/ip_orbit.rs) and runs the theorem.
// So the driver cannot give one IP, model or leaf to the check of the group and another to the theorem.  The model and
// the leaf that the driver builds before that call serve its own output and the search for the witnesses.
// On one thread, the verified ip_theorem_run runs the search (split at D with --split), refutes the hard list with
// the kernel (node limit --hardmax, 2,000,000,000 by
// default) and proves: no solution over the labels has an instance with a completion.  With --split D and --threads N
// (N >= 2) the verified ip_theorem_threads runs the jobs on N threads instead (src/ip_threads.rs), each thread on its
// own kernel over the same target, each refuting its own hard list.  With --refine JOBLOG, the jobs that took more than
// --refine-secs seconds (600 by default) in an earlier job log of the same split ("index name nodes leaves check
// seconds ...") are split again at depth --split2 (split + 4 by default) before the threads take them; the verified
// refine proves that the new list still covers every solution, whatever jobs are chosen.  The threads take the jobs
// from a shared counter (the verified ip_theorem_queue: a free thread takes the next job); with --round-robin thread t
// of N takes the jobs t, t + N, ... instead (ip_theorem_threads).  --jobs-only stops after the jobs are made and
// prints their number and the nodes of the top search and of the searches below the heavy jobs.
//
// usage: ipenum_v IPFILE [--order FILE | --orbit-order a,b,...] [--check-model] [--build-only]
//                [--complete --E e1,e2,.. [--maxnodes N] [--hard-out FILE]]
//                [--split D [--threads N] [--job-stats FILE] [--whole]]
//                [--theorem [--hardmax N] [--group-only] [--spoil-rows | --spoil-sym]] (with --complete --E)
// --group-only checks the group step by step and stops (no theorem).  --spoil-rows and --spoil-sym are run-time controls: they spoil
// the row witness of row 0, or bit 0 of the functional prow[0], of every group element before the verified check.
// output: the size of the model and the time of the build, then the nodes and leaves of the search, its check
// value (ipenum's) and its time, and with --complete the counts of the completion search, in ipenum's words.
use ckern_verified::ip_bits::M256;
use ckern_verified::ip_build::{build, IpFile, IpLayout};
use ckern_verified::ip_canon::IpCanon;
use ckern_verified::ip_job::{run_split, run_split_search};
use ckern_verified::ip_leaf::{run_search, IpLeaf};
use ckern_verified::ip_entry::{ip_prove, GroupWit};
use ckern_verified::raise::raise_prove;
use ckern_verified::ip_orbit::GroupCheck;
use ckern_verified::ip_threads::make_jobs;
use ckern_verified::ip_search::IpSearch;
use ckern_verified::ip_spec::{IpModel, NONE};
use std::collections::HashMap;
use std::env;
use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

// What a job gave: ipenum's job line, and the leaves that the kernel did not refute (as elements).
struct JobRec {
    index: usize,
    nodes: u64,
    leaves: u64,
    hash: u64,
    secs: f64,
    unsat: u64,
    sat: u64,
    abort: u64,
    kn_nodes: u64,
    hard: Vec<Vec<u16>>,
}

fn parse_ints<T: std::str::FromStr>(s: &str) -> Vec<T> {
    s.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<T>().ok()).collect()
}

fn m_set(m: &mut M256, i: usize) {
    m[i >> 6] |= 1u64 << (i & 63);
}

// The file as ipenum reads it (Tomar's format): "R r N nl", the vectors of the labels, rows "C id cap n l1 .. ln",
// then "G ng" and ng permutations of the labels.  Every row is kept, one-label rows included.  Returns the vectors
// of the labels too.
fn read_ip(path: &str) -> (IpFile, Vec<u32>) {
    let txt = fs::read_to_string(path).expect("cannot read the IP file");
    let mut it = txt.lines();
    let head: Vec<&str> = it.next().unwrap().split_whitespace().collect();
    assert!(head.len() == 4 && head[0] == "R" && head[2] == "N", "first line must be: R <size> N <labels>");
    let r: usize = head[1].parse().unwrap();
    let nl: usize = head[3].parse().unwrap();
    let vecs: Vec<u32> = parse_ints(it.next().unwrap());
    assert_eq!(vecs.len(), nl);
    let mut rows: Vec<Vec<u16>> = Vec::new();
    let mut caps: Vec<i64> = Vec::new();
    let mut perms: Vec<Vec<u16>> = Vec::new();
    while let Some(line) = it.next() {
        if line.starts_with("C ") {
            let v: Vec<i64> = parse_ints(&line[2..]);
            let (cap, n) = (v[1], v[2] as usize);
            assert_eq!(v.len(), 3 + n);
            let ls: Vec<u16> = v[3..]
                .iter()
                .map(|&x| {
                    assert!((0..=u16::MAX as i64).contains(&x), "a label out of range");
                    x as u16
                })
                .collect();
            rows.push(ls);
            caps.push(cap);
        } else if line.starts_with("G ") {
            let ng_file: usize = line[2..].trim().parse().unwrap();
            for _ in 0..ng_file {
                let p: Vec<u16> = parse_ints(it.next().unwrap());
                assert_eq!(p.len(), nl);
                perms.push(p);
            }
            break;
        } else if !line.trim().is_empty() {
            panic!("unknown line in the IP file");
        }
    }
    (IpFile { r, nl, rows, caps, perms }, vecs)
}

// ipenum's table lt with --E (classes/ipenum.rs, main): a reduced basis of E, the coordinates outside its pivots,
// and lt[a] = those coordinates of a reduced by the basis.  Only to check the values of the verified setup.
fn ipenum_lt(e: &[u16]) -> Vec<u16> {
    let mut lt: Vec<u16> = (0..512u16).collect();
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
    lt
}

// ipenum's order of the labels: the order file, or the orbits in the order given (ipenum's --orbit-order: the
// orbit of a label is the set of its images under the listed group elements), or 0 .. nl - 1.
fn label_order(ip: &IpFile, order_file: &Option<String>, orbit_order: &Option<Vec<usize>>) -> Vec<usize> {
    let nl = ip.nl;
    if let Some(f) = order_file {
        let o: Vec<usize> = parse_ints(&fs::read_to_string(f).expect("cannot read the order file"));
        assert_eq!(o.len(), nl, "the order file must list every label");
        return o;
    }
    if let Some(oo) = orbit_order {
        let mut orbit_of = vec![usize::MAX; nl];
        let mut orbits: Vec<Vec<usize>> = Vec::new();
        for l in 0..nl {
            if orbit_of[l] == usize::MAX {
                let mut orb: Vec<usize> = ip.perms.iter().map(|p| p[l] as usize).collect();
                orb.push(l);
                orb.sort_unstable();
                orb.dedup();
                for &x in orb.iter() {
                    orbit_of[x] = orbits.len();
                }
                orbits.push(orb);
            }
        }
        let mut o = Vec::new();
        let mut used = vec![false; orbits.len()];
        for &i in oo.iter() {
            assert!(i < orbits.len() && !used[i], "bad --orbit-order");
            used[i] = true;
            o.extend(orbits[i].iter().cloned());
        }
        for i in 0..orbits.len() {
            if !used[i] {
                o.extend(orbits[i].iter().cloned());
            }
        }
        return o;
    }
    (0..nl).collect()
}

// ipenum's load_model (../classes/ipenum.rs) after the parse, with masks of 256 elements: the driver's model
// before stage 4, kept to check the verified build.
fn load_model_copy(ip: &IpFile, order: &[usize]) -> IpModel {
    let (r, nl) = (ip.r, ip.nl);
    let mut ub: Vec<i64> = vec![r as i64; nl];
    let mut raw_rows: Vec<(Vec<u16>, i64)> = Vec::new();
    for (ls, &cap) in ip.rows.iter().zip(ip.caps.iter()) {
        if ls.len() == 1 {
            let l = ls[0] as usize;
            ub[l] = ub[l].min(cap.max(0));
        } else {
            raw_rows.push((ls.clone(), cap));
        }
    }
    for (ls, cap) in raw_rows.iter() {
        assert!(*cap >= 0, "a row with a negative capacity: the IP has no solution");
        for &l in ls.iter() {
            ub[l as usize] = ub[l as usize].min(*cap);
        }
    }
    let ub: Vec<u8> = ub.iter().map(|&x| x.min(255) as u8).collect();
    let mut elab: Vec<u16> = Vec::new();
    let mut first: M256 = [0; 4];
    let mut next: Vec<u16> = Vec::new();
    let mut elem_of: Vec<usize> = vec![usize::MAX; nl];
    for &l in order.iter() {
        for c in 0..ub[l] as usize {
            let e = elab.len();
            assert!(e < 256, "more than 256 copies");
            if c == 0 {
                elem_of[l] = e;
                m_set(&mut first, e);
            }
            elab.push(l as u16);
            next.push(if c + 1 < ub[l] as usize { (e + 1) as u16 } else { NONE });
        }
    }
    let nx = elab.len();
    let mut rows: Vec<M256> = Vec::new();
    let mut cap: Vec<u8> = Vec::new();
    for (ls, c) in raw_rows.iter() {
        let mut m: M256 = [0; 4];
        let mut tot = 0i64;
        for &l in ls.iter() {
            let l = l as usize;
            for k in 0..ub[l] as usize {
                m_set(&mut m, elem_of[l] + k);
                tot += 1;
            }
        }
        if tot <= *c || *c >= r as i64 {
            continue;
        }
        rows.push(m);
        cap.push(*c as u8);
    }
    let mut seen: HashMap<Vec<u16>, ()> = HashMap::new();
    let mut gperm: Vec<u16> = Vec::new();
    let mut ng = 0usize;
    for p in ip.perms.iter() {
        let mut q: Vec<u16> = vec![0; nx];
        let mut ident = true;
        for e in 0..nx {
            let l = elab[e] as usize;
            let k = e - elem_of[l];
            let img = elem_of[p[l] as usize] + k;
            q[e] = img as u16;
            if img != e {
                ident = false;
            }
        }
        if ident || seen.contains_key(&q) {
            continue;
        }
        seen.insert(q.clone(), ());
        gperm.extend(q);
        ng += 1;
    }
    let mut gsuf: Vec<u16> = vec![NONE; ng * nx];
    for g in 0..ng {
        let mut best = NONE;
        for e in (0..nx).rev() {
            gsuf[g * nx + e] = best;
            best = best.min(gperm[g * nx + e]);
        }
    }
    let mut above: Vec<M256> = Vec::with_capacity(nx);
    for u in 0..nx {
        let mut m: M256 = [0; 4];
        for x in u + 1..nx {
            m_set(&mut m, x);
        }
        above.push(m);
    }
    let mut pool0: M256 = [0; 4];
    for e in 0..nx {
        m_set(&mut pool0, e);
    }
    IpModel { r, nx, first, next, rows, cap, ng, gperm, gsuf, above, pool0 }
}

// The first field in which the two models differ, or None.
fn model_diff(a: &IpModel, b: &IpModel) -> Option<&'static str> {
    if a.r != b.r {
        return Some("r");
    }
    if a.nx != b.nx {
        return Some("nx");
    }
    if a.first != b.first {
        return Some("first");
    }
    if a.next != b.next {
        return Some("next");
    }
    if a.rows != b.rows {
        return Some("rows");
    }
    if a.cap != b.cap {
        return Some("cap");
    }
    if a.ng != b.ng {
        return Some("ng");
    }
    if a.gperm != b.gperm {
        return Some("gperm");
    }
    if a.gsuf != b.gsuf {
        return Some("gsuf");
    }
    if a.above != b.above {
        return Some("above");
    }
    if a.pool0 != b.pool0 {
        return Some("pool0");
    }
    None
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut order_file: Option<String> = None;
    let mut orbit_order: Option<Vec<usize>> = None;
    let mut ip_path: Option<String> = None;
    let mut check_model = false;
    let mut build_only = false;
    let mut complete = false;
    let mut e_list: Option<Vec<u16>> = None;
    let mut maxnodes = u64::MAX;
    let mut hard_file: Option<String> = None;
    let mut split = 0usize;
    let mut threads: usize = env::var("IPENUM_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
    let mut job_file: Option<String> = None;
    let mut whole = false;
    let mut theorem = false;
    let mut raise = false;
    let mut hardmax: u64 = 2_000_000_000;
    let mut group_only = false;
    let mut spoil_rows = false;
    let mut spoil_sym = false;
    let mut round_robin = false;
    let mut jobs_only = false;
    let mut refine_file: Option<String> = None;
    let mut refine_secs: f64 = 600.0;
    let mut split2: usize = 0;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--order" => {
                i += 1;
                order_file = Some(args[i].clone());
            }
            "--orbit-order" => {
                i += 1;
                orbit_order = Some(parse_ints(&args[i]));
            }
            "--check-model" => check_model = true,
            "--build-only" => build_only = true,
            "--complete" => complete = true,
            "--E" => {
                i += 1;
                e_list = Some(args[i].split(',').map(|t| t.trim().parse::<u16>().expect("bad --E")).collect());
            }
            "--maxnodes" => {
                i += 1;
                maxnodes = args[i].parse().expect("bad --maxnodes");
            }
            "--hard-out" => {
                i += 1;
                hard_file = Some(args[i].clone());
            }
            "--split" => {
                i += 1;
                split = args[i].parse().expect("bad --split");
            }
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("bad --threads");
            }
            "--job-stats" => {
                i += 1;
                job_file = Some(args[i].clone());
            }
            "--whole" => whole = true,
            "--theorem" => theorem = true,
            "--raise" => {
                theorem = true;
                raise = true;
            }
            "--group-only" => group_only = true,
            "--spoil-rows" => spoil_rows = true,
            "--spoil-sym" => spoil_sym = true,
            "--round-robin" => round_robin = true,
            "--jobs-only" => jobs_only = true,
            "--refine" => {
                i += 1;
                refine_file = Some(args[i].clone());
            }
            "--refine-secs" => {
                i += 1;
                refine_secs = args[i].parse().expect("bad --refine-secs");
            }
            "--split2" => {
                i += 1;
                split2 = args[i].parse().expect("bad --split2");
            }
            "--hardmax" => {
                i += 1;
                hardmax = args[i].parse().expect("bad --hardmax");
            }
            _ => ip_path = Some(args[i].clone()),
        }
        i += 1;
    }
    let t0 = Instant::now();
    let (ip, vecs) = read_ip(&ip_path.expect("no IP file"));
    let order = label_order(&ip, &order_file, &orbit_order);
    let t_read = t0.elapsed().as_secs_f64();
    let t1 = Instant::now();
    let built = match build(&ip, &order) {
        Some(b) => b,
        None => {
            println!("verified build: refused (the file breaks a rule of the build)");
            std::process::exit(2);
        }
    };
    let t_build = t1.elapsed().as_secs_f64();
    let md: &IpModel = &built.md;
    let elab: Vec<u16> = built.lay.elab.clone();
    println!(
        "model: r {}, {} labels, {} rows in the file, {} elements, {} rows that can bind, {} group elements; read {:.3} s, verified build {:.3} s",
        md.r,
        ip.nl,
        ip.rows.len(),
        md.nx,
        md.rows.len(),
        md.ng,
        t_read,
        t_build
    );
    if check_model {
        let t2 = Instant::now();
        let mc = load_model_copy(&ip, &order);
        match model_diff(&md, &mc) {
            None => println!("model check: equal to ipenum's load_model in every field ({:.3} s)", t2.elapsed().as_secs_f64()),
            Some(f) => {
                println!("model check: DIFFERENT in {}", f);
                std::process::exit(3);
            }
        }
    }
    if build_only {
        return;
    }
    let mut lf = if complete {
        let e = e_list.clone().expect("--complete needs --E, the basis of the subspace");
        let t4 = Instant::now();
        let lf = match IpLeaf::new(&md, &elab, &vecs, &e, maxnodes) {
            Some(lf) => lf,
            None => {
                println!("verified leaf setup: refused (a vector of E or of a label, the map modulo E, or r)");
                std::process::exit(2);
            }
        };
        let lt = ipenum_lt(&e);
        let same = (0..md.nx).all(|x| lf.ival[x] == lt[(vecs[elab[x] as usize] & 511) as usize]);
        println!(
            "leaf setup: the quotient target has {} functionals; the value of every element is {} ipenum's lt; {:.3} s",
            lf.kern.tg.xl - 1,
            if same { "equal to" } else { "DIFFERENT from" },
            t4.elapsed().as_secs_f64()
        );
        if !same {
            std::process::exit(3);
        }
        lf
    } else {
        IpLeaf::counting(&md, &elab, &vecs)
    };
    if theorem {
        assert!(complete, "--theorem needs --complete --E");
        let e = e_list.clone().unwrap();
        let t5 = Instant::now();
        let mut gw = group_witnesses(&ip, &vecs, &e, md, &built.lay);
        let t_wit = t5.elapsed().as_secs_f64();
        for w in gw.iter_mut().flatten() {
            if spoil_rows && !w.wit.is_empty() {
                w.wit[0] = (w.wit[0] + 1) % w.wit.len();
            }
            if spoil_sym {
                w.prow[0] ^= 1;
            }
        }
        if group_only {
            // the check of the group alone, step by step; no theorem
            let mut gc = GroupCheck::new(md.ng);
            let (mut n_wit, mut n_ok) = (0usize, 0usize);
            for (g, w) in gw.iter().enumerate() {
                if let Some(w) = w {
                    n_wit += 1;
                    if gc.check(&ip, &built, &lf.trows, &lf.ival, g, w.p, &w.pinv, &w.wit, w.k, &w.prow, &w.bs, &w.cs, w.sw) {
                        n_ok += 1;
                    }
                }
            }
            println!(
                "group: {} elements of the model, {} with witnesses ({:.2} s), {} passed the verified check ({:.2} s)",
                md.ng, n_wit, t_wit, n_ok, t5.elapsed().as_secs_f64() - t_wit
            );
            std::process::exit(if n_ok == md.ng { 0 } else { 1 });
        }
        let nth = threads.max(1);
        let on_threads = nth >= 2 && split > 0 && split < md.r;
        // the heavy jobs of an earlier job log
        let mut heavy: Vec<bool> = Vec::new();
        if on_threads {
            if let Some(rf) = &refine_file {
                for line in fs::read_to_string(rf).expect("cannot read the job log").lines() {
                    let a: Vec<&str> = line.split_whitespace().collect();
                    if a.len() >= 6 {
                        if let (Ok(j), Ok(t)) = (a[0].parse::<usize>(), a[5].parse::<f64>()) {
                            if t > refine_secs {
                                if heavy.len() <= j {
                                    heavy.resize(j + 1, false);
                                }
                                heavy[j] = true;
                            }
                        }
                    }
                }
            }
        }
        let nheavy = heavy.iter().filter(|&&h| h).count();
        let s2 = if split2 > 0 { split2 } else { split + 4 };
        if jobs_only {
            assert!(on_threads, "--jobs-only needs --split D inside the search and --threads 2 or more");
            let (jobs, above) = make_jobs(md, &elab, &vecs, split, &heavy, s2);
            println!(
                "jobs: {} (split {}, {} heavy jobs split again at depth {}); nodes of the top search and of the searches below the heavy jobs: {}",
                jobs.len(), split, nheavy, s2, above
            );
            std::process::exit(0);
        }
        // the entry point (src/ip_entry.rs): one verified call builds the model again, sets up the leaf, checks the
        // group with the witnesses and runs the theorem.  It has no precondition.
        let t6 = Instant::now();
        // --raise: raise_prove (src/raise.rs) runs ip_prove and then checks the inputs of the raise (the elements of
        // E, the labels against the cosets of E, a nonzero slice of <3,3,3> modulo E); when all pass, the bound R + 1
        // of E follows from the bounds R - cap of the rows' spaces (stage R2 of PLAN_reduction.md).
        let (ok, rep, elist) = if raise {
            let (res, rep) = raise_prove(&ip, &order, &vecs, &e, maxnodes, &gw, split, &heavy, s2, nth, round_robin, hardmax);
            (res.is_some(), rep, res)
        } else {
            let (ok, rep) = ip_prove(&ip, &order, &vecs, &e, maxnodes, &gw, split, &heavy, s2, nth, round_robin, hardmax);
            (ok, rep, None)
        };
        let t_all = t6.elapsed().as_secs_f64();
        println!("entry point: ip_prove ran the build, the leaf setup, the check of the group and the theorem in one verified call");
        if rep.stage == 0 {
            println!("entry point: the verified build refused the file");
            std::process::exit(2);
        }
        if rep.stage == 1 {
            println!("entry point: the verified leaf setup refused a vector of E or of a label, the map modulo E, or r");
            std::process::exit(2);
        }
        println!(
            "group: {} elements of the model, {} with witnesses ({:.2} s), {} passed the verified check",
            rep.ng, rep.n_wit, t_wit, rep.n_ok
        );
        let st = &rep.st;
        if rep.stage >= 3 && rep.threaded {
            println!(
                "verified search on {} threads{} (split {}, {} jobs, {} heavy jobs split again at depth {}): nodes {} leaves {} check value {:016x}; {} refuted, {} SATISFIABLE, {} over the node limit; {} nodes; hard lists of {} refuted with the node limit {}",
                nth, if round_robin { ", round robin" } else { "" }, split, rep.njobs, nheavy, s2, st.nodes.wrapping_sub(rep.njobs as u64), st.leaves, st.hash, st.unsat, st.sat, st.abort, st.kn_nodes, st.hard, hardmax
            );
        } else if rep.stage >= 3 {
            println!(
                "verified search on one thread{}: {} refuted, {} SATISFIABLE, {} over the node limit; {} nodes; hard list of {} refuted with the node limit {}",
                if split > 0 && split < md.r { format!(" (split {})", split) } else { String::new() },
                st.unsat, st.sat, st.abort, st.kn_nodes, st.hard, hardmax
            );
        }
        if raise {
            match &elist {
                Some(el) => {
                    let mut dims = 0usize;
                    let mut n = el.len() + 1;
                    while n > 1 {
                        n /= 2;
                        dims += 1;
                    }
                    println!(
                        "raise: RAISED: the subspace E of dimension {} ({} nonzero elements) has the bound {} on the target <3,3,3>, when each of the {} rows of the IP has the bound {} minus its capacity for its space (the elements of E and the cosets of its labels) ({:.1} s)",
                        dims, el.len(), ip.r + 1, ip.rows.len(), ip.r, t_all
                    );
                }
                None => {
                    println!(
                        "raise: NOT raised: the theorem of the IP failed, or a check of its inputs (the vectors of E, the labels against the cosets of E, a nonzero slice modulo E) ({:.1} s)",
                        t_all
                    );
                }
            }
            std::process::exit(if ok { 0 } else { 1 });
        }
        println!(
            "theorem: {} ({:.1} s)",
            if ok { "PROVED: no solution over the labels has an instance with a completion" } else { "NOT proved" },
            t_all
        );
        std::process::exit(if ok { 0 } else { 1 });
    }
    let t3 = Instant::now();
    // the hard leaves, as elements, and the counts: (nodes, leaves, check, refuted, satisfiable, over, kernel nodes,
    // at most one node)
    let mut hard_all: Vec<Vec<u16>> = Vec::new();
    let counts: (u64, u64, u64, u64, u64, u64, u64, u64);
    if split == 0 || split >= md.r {
        // ipenum with --split 0 or D >= r: the top search does all
        let s = run_search(&md, &mut lf);
        counts = (s.nodes, s.nleaves, lf.hash, lf.n_unsat, lf.n_sat, lf.n_abort, lf.kn_nodes, lf.n_le1);
        hard_all = lf.hard.clone();
    } else if whole {
        let (st, s, nj) = run_split_search(&md, &elab, &vecs, &mut lf, split);
        println!("top: {} jobs; the search on one thread (run_split_search)", nj);
        let nodes = st.nodes.wrapping_sub(nj as u64).wrapping_add(s.nodes);
        counts = (nodes, s.nleaves, lf.hash, lf.n_unsat, lf.n_sat, lf.n_abort, lf.kn_nodes, lf.n_le1);
        hard_all = lf.hard.clone();
    } else {
        let mut tl = IpLeaf::splitter(&md, &elab, &vecs, split);
        let top = run_split(&md, &mut tl);
        let jobs = std::mem::take(&mut tl.jobs);
        let njobs = jobs.len();
        // the root of each job is counted when the job runs (as ipenum)
        let top_nodes = top.nodes.wrapping_sub(njobs as u64);
        eprintln!("top: {} jobs, {} nodes above them; {:.1} s", njobs, top_nodes, t3.elapsed().as_secs_f64());
        let next = AtomicUsize::new(0);
        let e = e_list.clone().unwrap_or_default();
        let nth = threads.max(1);
        let outs: Vec<(Vec<JobRec>, usize, u64)> = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for _ in 0..nth {
                let (mdr, elabr, vecsr, er, jr, nr) = (&md, &elab, &vecs, &e, &jobs, &next);
                hs.push(sc.spawn(move || {
                    let mut s = IpSearch::new(mdr);
                    let mut cn = IpCanon::new(mdr);
                    let mut lf = if complete {
                        IpLeaf::new(mdr, elabr, vecsr, er, maxnodes).expect("the leaf setup was accepted once")
                    } else {
                        IpLeaf::counting(mdr, elabr, vecsr)
                    };
                    let mut per: Vec<JobRec> = Vec::new();
                    let mut not_nodes = 0usize;
                    loop {
                        let j = nr.fetch_add(1, Ordering::Relaxed);
                        if j >= jr.len() {
                            break;
                        }
                        let tj = Instant::now();
                        let (n0, l0, h0) = (s.nodes, s.nleaves, lf.hash);
                        let (u0, s0, a0, k0, hl0) = (lf.n_unsat, lf.n_sat, lf.n_abort, lf.kn_nodes, lf.hard.len());
                        if !s.run_job(mdr, &mut cn, &mut lf, &jr[j]) {
                            not_nodes += 1;
                        }
                        per.push(JobRec {
                            index: j,
                            nodes: s.nodes.wrapping_sub(n0),
                            leaves: s.nleaves.wrapping_sub(l0),
                            hash: lf.hash.wrapping_sub(h0),
                            secs: tj.elapsed().as_secs_f64(),
                            unsat: lf.n_unsat - u0,
                            sat: lf.n_sat - s0,
                            abort: lf.n_abort - a0,
                            kn_nodes: lf.kn_nodes.wrapping_sub(k0),
                            hard: lf.hard[hl0..].to_vec(),
                        });
                    }
                    (per, not_nodes, lf.n_le1)
                }));
            }
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut per_all: Vec<JobRec> = Vec::new();
        let mut not_nodes = 0usize;
        let mut le1 = 0u64;
        for (per, nn, l1) in outs {
            per_all.extend(per);
            not_nodes += nn;
            le1 += l1;
        }
        per_all.sort_by_key(|p| p.index);
        assert!(per_all.len() == njobs && per_all.iter().enumerate().all(|(k, p)| p.index == k), "a job was not run once");
        let (mut nodes, mut leaves, mut hash) = (top_nodes, 0u64, 0u64);
        let (mut un, mut sa, mut ab, mut kn) = (0u64, 0u64, 0u64, 0u64);
        let mut log = String::new();
        let secs: f64 = per_all.iter().map(|p| p.secs).sum();
        for p in per_all.iter() {
            nodes = nodes.wrapping_add(p.nodes);
            leaves += p.leaves;
            hash = hash.wrapping_add(p.hash);
            un += p.unsat;
            sa += p.sat;
            ab += p.abort;
            kn = kn.wrapping_add(p.kn_nodes);
            hard_all.extend(p.hard.iter().cloned());
            log.push_str(&format!(
                "{} {} {} {} {:016x} {:.3} 1 {} {} {} {}\n",
                p.index, p.index, p.nodes, p.leaves, p.hash, p.secs, p.unsat, p.sat, p.abort, p.kn_nodes
            ));
        }
        println!("jobs: {} in all, {} run once each on {} threads; seconds on their threads {:.1}", njobs, per_all.len(), nth, secs);
        if not_nodes > 0 {
            println!("      {} prefixes are not nodes of this search", not_nodes);
        }
        if let Some(jf) = &job_file {
            fs::write(jf, log).expect("cannot write the job file");
        }
        counts = (nodes, leaves, hash, un, sa, ab, kn, le1);
    }
    let (nodes, leaves, hash, un, sa, ab, kn, le1) = counts;
    println!("verified search: nodes {} leaves {} in {:.3} s", nodes, leaves, t3.elapsed().as_secs_f64());
    println!("check value {:016x}", hash);
    if complete {
        println!(
            "verified completion search on every solution: {} refuted, {} SATISFIABLE, {} over the node limit; {} nodes; {} with at most one node",
            un, sa, ab, kn, le1
        );
        if let Some(hf) = hard_file {
            let mut out = String::new();
            for h in hard_all.iter() {
                let line: Vec<String> = h.iter().map(|&x| vecs[elab[x as usize] as usize].to_string()).collect();
                out.push_str(&line.join(","));
                out.push('\n');
            }
            fs::write(&hf, out).expect("cannot write the hard file");
        }
    }
}

// ---------------------------------------------------------------- the witnesses of the group (stage 7, not verified)

// GroupWit (src/ip_entry.rs): p, pinv, wit, k, prow, bs, cs, sw

// 3x3 matrices over F2 as 9-bit numbers, bit 3 i + j for entry (i, j)
fn mget(m: u16, i: usize, j: usize) -> bool {
    (m >> (3 * i + j)) & 1 == 1
}
fn mmul(a: u16, b: u16) -> u16 {
    let mut c = 0u16;
    for i in 0..3 {
        for j in 0..3 {
            let mut s = false;
            for k in 0..3 {
                s ^= mget(a, i, k) && mget(b, k, j);
            }
            if s {
                c |= 1 << (3 * i + j);
            }
        }
    }
    c
}
fn mtr(a: u16) -> u16 {
    let mut c = 0u16;
    for i in 0..3 {
        for j in 0..3 {
            if mget(a, i, j) {
                c |= 1 << (3 * j + i);
            }
        }
    }
    c
}
fn lin_img(img: &[u16], v: u16) -> u16 {
    let mut s = 0u16;
    for i in 0..img.len() {
        if (v >> i) & 1 == 1 {
            s ^= img[i];
        }
    }
    s
}

// For each group element of the model: the permutation p of the file whose lift it is, its inverse, for each row of
// the file a row of its preimage with the least capacity, and a symmetry of <3,3,3> fixing E that induces p:
// X -> A X B^-1, Y -> B Y, Z -> Z A^-1, or with the transpose X -> A X^T B^-1, with the second factor B Z^T from the
// third and the third Y^T A^-1 from the second (sw).  The maps go to the verified check as ip_sym.rs takes them: the
// functionals prow of the map on the quotient (coordinates of ipenum's lt), and the images bs, cs of the unit vectors.
fn group_witnesses(ip: &IpFile, vecs: &[u32], e: &[u16], md: &IpModel, lay: &IpLayout) -> Vec<Option<GroupWit>> {
    let nx = md.nx;
    let nl = ip.nl;
    // the lift of each permutation of the file
    let mut lifts: HashMap<Vec<u16>, usize> = HashMap::new();
    for (p, perm) in ip.perms.iter().enumerate() {
        let lift: Vec<u16> = (0..nx)
            .map(|x| {
                let l = lay.elab[x] as usize;
                (lay.fst[perm[l] as usize] + (x - lay.fst[l])) as u16
            })
            .collect();
        lifts.entry(lift).or_insert(p);
    }
    // the rows: label set -> a row with the least capacity
    let mut rowmap: HashMap<Vec<u16>, (i64, usize)> = HashMap::new();
    for (j, row) in ip.rows.iter().enumerate() {
        let mut s = row.clone();
        s.sort_unstable();
        let c = ip.caps[j];
        rowmap.entry(s).and_modify(|m| if c < m.0 { *m = (c, j) }).or_insert((c, j));
    }
    // E, the labels' cosets, the quotient coordinates (ipenum's lt) and lifts of its unit vectors
    let mut ine = vec![false; 512];
    ine[0] = true;
    for &bv in e.iter() {
        let cur: Vec<usize> = (0..512).filter(|&v| ine[v]).collect();
        for v in cur {
            ine[v ^ bv as usize] = true;
        }
    }
    let mut coset = vec![u16::MAX; 512];
    for (l, &v) in vecs.iter().enumerate() {
        for w in 0..512usize {
            if ine[w] {
                coset[(v as usize) ^ w] = l as u16;
            }
        }
    }
    let lt = ipenum_lt(e);
    let k = (16 - (0..512).map(|v| lt[v]).max().unwrap().leading_zeros()) as usize;
    let mut lift = vec![u16::MAX; k];
    for v in 0..512usize {
        let q = lt[v];
        if q.count_ones() == 1 {
            let i = q.trailing_zeros() as usize;
            if lift[i] == u16::MAX {
                lift[i] = v as u16;
            }
        }
    }
    // GL3 and the symmetries fixing E, by the permutation of the labels they induce
    let id = 0b100_010_001u16;
    let mut inv = vec![0u16; 512];
    let mut gl: Vec<u16> = Vec::new();
    for a in 0..512u16 {
        for b in 0..512u16 {
            if mmul(a, b) == id {
                inv[a as usize] = b;
                gl.push(a);
                break;
            }
        }
    }
    let mut syms: HashMap<Vec<u16>, (u16, u16, bool)> = HashMap::new();
    for &a in gl.iter() {
        for &b in gl.iter() {
            let bi = inv[b as usize];
            for tr in [false, true] {
                let pmap = |x: u16| -> u16 { mmul(mmul(a, if tr { mtr(x) } else { x }), bi) };
                if !e.iter().all(|&v| ine[pmap(v) as usize]) {
                    continue;
                }
                let sigma: Option<Vec<u16>> = vecs.iter().map(|&v| {
                    let c = coset[pmap(v as u16) as usize];
                    if c == u16::MAX { None } else { Some(c) }
                }).collect();
                if let Some(sigma) = sigma {
                    syms.entry(sigma).or_insert((a, b, tr));
                }
            }
        }
    }
    let mut out: Vec<Option<GroupWit>> = Vec::new();
    for g in 0..md.ng {
        let row: Vec<u16> = md.gperm[g * nx..(g + 1) * nx].to_vec();
        let Some(&p) = lifts.get(&row) else {
            out.push(None);
            continue;
        };
        let perm = &ip.perms[p];
        let mut pinv = vec![0u16; nl];
        for (l, &m) in perm.iter().enumerate() {
            pinv[m as usize] = l as u16;
        }
        let mut wit: Vec<usize> = Vec::with_capacity(ip.rows.len());
        let mut ok = true;
        for row in ip.rows.iter() {
            let mut s: Vec<u16> = row.iter().map(|&m| pinv[m as usize]).collect();
            s.sort_unstable();
            match rowmap.get(&s) {
                Some(&(_, i)) => wit.push(i),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        let Some(&(a, b, tr)) = (if ok { syms.get(perm) } else { None }) else {
            out.push(None);
            continue;
        };
        let bi = inv[b as usize];
        let ai = inv[a as usize];
        let m1: Vec<u16> = (0..9).map(|x| mmul(mmul(a, if tr { mtr(1 << x) } else { 1 << x }), bi)).collect();
        let (bs, cs): (Vec<u16>, Vec<u16>) = if tr {
            ((0..9).map(|z| mmul(b, mtr(1 << z))).collect(), (0..9).map(|y| mmul(mtr(1 << y), ai)).collect())
        } else {
            ((0..9).map(|y| mmul(b, 1 << y)).collect(), (0..9).map(|z| mmul(1 << z, ai)).collect())
        };
        // the map on the quotient: column i is the value of the image of the lift of unit vector i; the functional
        // prow[i2] has bit i when column i has bit i2
        let pq: Vec<u16> = (0..k).map(|i| lt[lin_img(&m1, lift[i]) as usize]).collect();
        let prow: Vec<u16> = (0..9)
            .map(|i2| if i2 < k { (0..k).filter(|&i| (pq[i] >> i2) & 1 == 1).fold(0u16, |acc, i| acc | (1 << i)) } else { 0 })
            .collect();
        out.push(Some(GroupWit { p, pinv, wit, k, prow, bs, cs, sw: tr }));
    }
    out
}
