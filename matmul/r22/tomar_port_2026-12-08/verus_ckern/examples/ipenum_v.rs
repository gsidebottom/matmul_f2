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
// usage: ipenum_v IPFILE [--order FILE | --orbit-order a,b,...] [--check-model] [--build-only]
//                [--complete --E e1,e2,.. [--maxnodes N] [--hard-out FILE]]
// output: the size of the model and the time of the build, then the nodes and leaves of the search and its time,
// and with --complete the counts of the completion search, in ipenum's words.
use ckern_verified::ip_bits::M256;
use ckern_verified::ip_build::{build, IpFile};
use ckern_verified::ip_leaf::{run_search, IpLeaf};
use ckern_verified::ip_spec::{IpModel, NONE};
use std::collections::HashMap;
use std::env;
use std::fs;
use std::time::Instant;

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
    let md = built.md;
    let elab = built.lay.elab;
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
        IpLeaf::counting(&md)
    };
    let t3 = Instant::now();
    let s = run_search(&md, &mut lf);
    println!("verified search: nodes {} leaves {} in {:.3} s", s.nodes, s.nleaves, t3.elapsed().as_secs_f64());
    if complete {
        println!(
            "verified completion search on every solution: {} refuted, {} SATISFIABLE, {} over the node limit; {} nodes; {} with at most one node",
            lf.n_unsat, lf.n_sat, lf.n_abort, lf.kn_nodes, lf.n_le1
        );
        if let Some(hf) = hard_file {
            let mut out = String::new();
            for h in lf.hard.iter() {
                let line: Vec<String> = h.iter().map(|&x| vecs[elab[x as usize] as usize].to_string()).collect();
                out.push_str(&line.join(","));
                out.push('\n');
            }
            fs::write(&hf, out).expect("cannot write the hard file");
        }
    }
}
