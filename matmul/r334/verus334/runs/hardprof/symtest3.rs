// symtest: the completion search of ccore_sym.rs (patch_sym.py: ccore.rs with the group rule) with and without the
// group rule.
//
// usage: symtest TARGET FILE MODE [--grpsym] [--nopairsym] [--nogauge] [--nosym] [--all] [--quiet] [--threads N]
//                [--maxnodes N] [--timelimit S]
//   MODE --pieces: FILE has lines "name | coset coordinates | l b c [l b c ...] | nodes" (prof.rs, mkpieces.py); each
//     piece is the search below one node; prints its node count (the recorded one is for the old rules) and time.
//   MODE --leaves: FILE has lines "tag: q1 .. qR" (coset coordinates); the whole search of each leaf.
//   MODE --ub: FILE has lines "a b c" (a completion, runs/ub of the main session); the leaf is its first factors in
//     increasing order, and the search runs in the all-completions mode: the class of the known completion must be
//     among the classes found.
//   MODE --ubs: FILE has lines "name | a b c | a b c | ..." (flipsat.rs), each a known completion as in --ub.
//   --all: every completion (the all-completions mode of ccore.rs), each with its class: the least, over GL4, of the
//     key (per group of equal first factors the matrix sum b c^T, per other term b * 4096 + c), which is the same on
//     the whole orbit under GL4 x the GL_k of the groups.  Per leaf the sorted list of class hashes.
//   --quiet: no line per job on stderr; on stdout only the leaves that are not UNSAT, and the totals.
//   --grpsym: the group rule below the root; --grproot: also at the root (implies --grpsym).
//   --nosym: no GL4 rule at all (the class's usesym off); --nogauge: his order of equal first factors in place of the
//   echelon form; --nopairsym: only the root rule.
// build: rustc --edition 2021 -O -C target-cpu=native symtest.rs -o symtest   (ccore_sym.rs beside it)
#[path = "ccore_sym.rs"]
mod ccore;
use ccore::*;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn nums(s: &str) -> Vec<u64> { s.split_whitespace().map(|x| x.parse().unwrap()).collect() }
fn fnv(v: &[u32]) -> u64 { let mut h = 0xcbf29ce484222325u64; for &x in v { for k in 0..4 { h ^= ((x >> (8 * k)) & 255) as u64; h = h.wrapping_mul(0x100000001b3); } } h }

// the class of a completion under GL4 x prod GL_k (and the order of the terms of a group)
fn class_key(cl: &Class, a: &[usize], bb: &[u16], cc: &[u16]) -> u64 {
    let r = a.len();
    let mut groups: Vec<Vec<usize>> = vec![];
    for l in 0..r { match groups.iter_mut().find(|g| a[g[0]] == a[l]) { Some(g) => g.push(l), None => groups.push(vec![l]) } }
    groups.sort_by_key(|g| a[g[0]]);
    let mut best: Vec<u32> = vec![u32::MAX; 1];
    let mut cur: Vec<u32> = Vec::with_capacity(16 * r);
    for g in 0..cl.gl4.len() {
        cur.clear();
        for gr in groups.iter() {
            cur.push(a[gr[0]] as u32 | 0x8000_0000);
            if gr.len() == 1 { let l = gr[0]; cur.push((cl.act_b(g, bb[l]) as u32) << 12 | cl.act_c(g, cc[l]) as u32); }
            else {
                let mut m = [0u16; 12];
                for &l in gr.iter() { let (b, c) = (cl.act_b(g, bb[l]), cl.act_c(g, cc[l])); for y in 0..12 { if (b >> y) & 1 == 1 { m[y] ^= c; } } }
                for y in 0..12 { cur.push(m[y] as u32); }
            }
        }
        if best.len() == 1 || cur < best { best = cur.clone(); }
    }
    fnv(&best)
}

struct Job { name: String, cs: Vec<usize>, path: Vec<(usize, u16, u16)>, expect: u64, known: Option<(Vec<usize>, Vec<u16>, Vec<u16>)> }
struct Out { i: usize, nodes: u64, secs: f64, found: bool, aborted: bool, hyper: bool, nsol: u64, classes: Vec<u64>, gs: [u64; 4], verified: bool }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (mut th, mut maxnodes, mut tlim) = (1usize, u64::MAX, 1e30f64);
    let (mut grpsym, mut nopairsym, mut nogauge, mut nosym, mut all) = (false, false, false, false, false);
    let mut grproot = false;
    let mut quiet = false;
    let mut mode = String::new();
    let mut pos: Vec<String> = vec![];
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { i += 1; th = args[i].parse().unwrap(); }
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            "--timelimit" => { i += 1; tlim = args[i].parse().unwrap(); }
            "--grpsym" => grpsym = true, "--nopairsym" => nopairsym = true, "--nogauge" => nogauge = true,
            "--nosym" => nosym = true, "--all" => all = true, "--quiet" => quiet = true, "--grproot" => { grpsym = true; grproot = true; }
            "--pieces" | "--leaves" | "--ub" | "--ubs" => mode = args[i].clone(),
            a => pos.push(a.to_string()),
        }
        i += 1;
    }
    if pos.len() != 2 || mode.is_empty() { eprintln!("usage: symtest TARGET FILE --pieces|--leaves|--ub|--ubs [--grpsym] [--nopairsym] [--nogauge] [--nosym] [--all] [--threads N] [--maxnodes N] [--timelimit S]"); std::process::exit(2); }
    let mut cl = setup(&std::fs::read_to_string(&pos[0]).unwrap());
    if nosym { cl.usesym = false; }
    let cl = cl;
    let txt = std::fs::read_to_string(&pos[1]).unwrap();
    let mut jobs: Vec<Job> = vec![];
    match mode.as_str() {
        "--pieces" => for l in txt.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()) {
            let f: Vec<&str> = l.split('|').collect(); assert_eq!(f.len(), 4, "a piece line has four fields");
            let p = nums(f[2]); assert!(p.len() % 3 == 0 && !p.is_empty());
            jobs.push(Job { name: f[0].trim().to_string(), cs: nums(f[1]).iter().map(|&x| x as usize).collect(),
                path: p.chunks(3).map(|w| (w[0] as usize, w[1] as u16, w[2] as u16)).collect(), expect: f[3].trim().parse().unwrap(), known: None });
        },
        "--leaves" => for l in txt.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()) {
            let (tag, rest) = match l.find(':') { Some(k) => (l[..k].trim().to_string(), &l[k + 1..]), None => (format!("{}", jobs.len()), l) };
            jobs.push(Job { name: tag, cs: nums(rest).iter().map(|&x| x as usize).collect(), path: vec![], expect: 0, known: None });
        },
        "--ubs" => {
            for l in txt.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()) {
                let f: Vec<&str> = l.split('|').collect();
                let mut t: Vec<(usize, u16, u16)> = f[1..].iter().map(|x| { let v = nums(x); assert_eq!(v.len(), 3); (v[0] as usize, v[1] as u16, v[2] as u16) }).collect();
                t.sort();
                let cs: Vec<usize> = t.iter().map(|x| x.0).collect();
                jobs.push(Job { name: f[0].trim().to_string(), cs: cs.clone(), path: vec![], expect: 0,
                    known: Some((cs, t.iter().map(|x| x.1).collect(), t.iter().map(|x| x.2).collect())) });
            }
            all = true;
        }
        _ => {
            let mut t: Vec<(usize, u16, u16)> = txt.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty())
                .map(|l| { let v = nums(l); assert_eq!(v.len(), 3); (v[0] as usize, v[1] as u16, v[2] as u16) }).collect();
            t.sort();
            let cs: Vec<usize> = t.iter().map(|x| x.0).collect();
            jobs.push(Job { name: pos[1].rsplit('/').next().unwrap().to_string(), cs: cs.clone(), path: vec![], expect: 0,
                known: Some((cs, t.iter().map(|x| x.1).collect(), t.iter().map(|x| x.2).collect())) });
            all = true;
        }
    }
    eprintln!("target: XLT {}, GL4 symmetry {}; {} jobs ({}), {} threads; grpsym {} pairsym {} gauge {} all {}", cl.xlt, cl.usesym, jobs.len(), mode, th,
              grpsym, !nopairsym, !nogauge, all);
    let next = AtomicUsize::new(0);
    let outs: Mutex<Vec<Out>> = Mutex::new(vec![]);
    let t0 = std::time::Instant::now();
    std::thread::scope(|sc| {
        for _ in 0..th {
            sc.spawn(|| {
                loop {
                    let k = next.fetch_add(1, Ordering::SeqCst);
                    if k >= jobs.len() { break; }
                    let p = &jobs[k];
                    let keys: std::sync::Arc<Mutex<Vec<u64>>> = std::sync::Arc::new(Mutex::new(vec![]));
                    let mut s = Solver::new(&cl, maxnodes, tlim, !nopairsym); s.set_gauge(!nogauge); s.set_grpsym(grpsym); s.set_grproot(grproot);
                    if all { let kk = keys.clone(); let clr = &cl; s.allsol = Some(Box::new(move |a: &[usize], b: &[u16], c: &[u16]| { kk.lock().unwrap().push(class_key(clr, a, b, c)); false })); }
                    let hyper = !s.begin(&p.cs);
                    let t = std::time::Instant::now();
                    if !hyper { if p.path.is_empty() { s.solve(); } else { s.solve_at(&p.path); } }
                    let secs = t.elapsed().as_secs_f64();
                    let verified = !s.found || s.verified();
                    let mut classes = keys.lock().unwrap().clone(); classes.sort(); classes.dedup();
                    let o = Out { i: k, nodes: s.nodes, secs, found: s.found || s.nsol > 0, aborted: s.aborted, hyper, nsol: s.nsol, classes, gs: s.gs_stat, verified };
                    if !quiet { eprintln!("job {} {}: nodes {} {:.2}s found {} rule nodes {}", k, p.name, o.nodes, secs, o.found, o.gs[0]); }
                    outs.lock().unwrap().push(o);
                }
            });
        }
    });
    let mut outs = outs.into_inner().unwrap();
    outs.sort_by_key(|o| o.i);
    let (mut tn, mut ts) = (0u64, 0f64); let mut gs = [0u64; 4]; let mut nsat = 0; let mut nab = 0; let mut bad = 0;
    let mut nfired = 0u64; let mut nfired_sat = 0u64; let mut ncomp = 0u64;
    for o in outs.iter() {
        let p = &jobs[o.i];
        tn += o.nodes; ts += o.secs; for q in 0..4 { gs[q] += o.gs[q]; }
        if o.found { nsat += 1; } if o.aborted { nab += 1; }
        if o.gs[0] > 0 { nfired += 1; if o.found { nfired_sat += 1; } }
        ncomp += o.nsol;
        let mut line = format!("{} {} | {} nodes {} {:.3}s | rule nodes {} listed {} c-drops {}", if o.hyper { "HYPER" } else if o.aborted { "ABORT" } else if o.found { "SAT" } else { "UNSAT" },
            p.name, if mode == "--pieces" { format!("depth {} recorded {} |", p.path.len(), p.expect) } else { format!("r {} |", p.cs.len()) }, o.nodes, o.secs, o.gs[0], o.gs[1], o.gs[2]);
        if !o.verified { line.push_str(" | NOT VERIFIED"); bad += 1; }
        if all { line.push_str(&format!(" | completions {} classes {} [{}]", o.nsol, o.classes.len(), o.classes.iter().map(|h| format!("{:016x}", h)).collect::<Vec<_>>().join(" "))); }
        if let Some((a, b, c)) = p.known.as_ref() {
            let kc = class_key(&cl, a, b, c);
            let hit = o.classes.binary_search(&kc).is_ok();
            line.push_str(&format!(" | known class {:016x} {}", kc, if hit { "FOUND" } else { "MISSING" }));
            if !hit { bad += 1; }
        }
        if !quiet || o.hyper || o.aborted || o.found || !o.verified || line.contains("MISSING") { println!("{}", line); }
    }
    println!("TOTAL jobs {} sat {} aborted {} problems {} nodes {} thread-seconds {:.1} ({:.0} nodes/s a thread) wall {:.1}s | rule nodes {} listed {} c-drops {} | leaves where the rule fired {} of them sat {} | completions {}",
             outs.len(), nsat, nab, bad, tn, ts, tn as f64 / ts.max(1e-9), t0.elapsed().as_secs_f64(), gs[0], gs[1], gs[2], nfired, nfired_sat, ncomp);
}
