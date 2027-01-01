// prof: the completion search of ccore.rs (a frozen copy with counters, patch_prof.py) on pieces of hard leaves.
//
// usage: prof TARGET PIECES [--threads N] [--mask M] [--noprof]
//   PIECES: lines "name | coset coordinates | l b c [l b c ...] | nodes", a piece being the search below one node of a
//   leaf, as exp/oneleaf records it (its .log lines "D depth (l b c)... nodes").  Each piece runs with --pairsym and
//   --gauge, as the raise of class 619 runs.  Prints a line a piece (its node count must equal the recorded one) and
//   the totals: nodes by depth, internal nodes by depth, and per test (ccore.rs, Prof) the nodes below the topmost
//   internal nodes where it fails.  --noprof: no counters (for times).
// build: rustc --edition 2021 -O -C target-cpu=native prof.rs -o prof
#[path = "ccore.rs"]
mod ccore;
use ccore::*;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

struct Piece { name: String, cs: Vec<usize>, path: Vec<(usize, u16, u16)>, expect: u64 }
struct Out { i: usize, nodes: u64, secs: f64, found: bool, prof: Option<Box<Prof>>, cst: [u64; 16] }

fn nums(s: &str) -> Vec<u64> { s.split_whitespace().map(|x| x.parse().unwrap()).collect() }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (mut th, mut mask, mut noprof, mut maxnodes) = (1usize, 7u32, false, u64::MAX);
    let mut pos: Vec<String> = vec![];
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { i += 1; th = args[i].parse().unwrap(); }
            "--mask" => { i += 1; mask = args[i].parse().unwrap(); }
            "--noprof" => { noprof = true; }
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            a => pos.push(a.to_string()),
        }
        i += 1;
    }
    if pos.len() != 2 { eprintln!("usage: prof TARGET PIECES [--threads N] [--mask M] [--noprof]"); std::process::exit(2); }
    let cl = setup(&std::fs::read_to_string(&pos[0]).unwrap());
    let txt = std::fs::read_to_string(&pos[1]).unwrap();
    let pieces: Vec<Piece> = txt.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()).map(|l| {
        let f: Vec<&str> = l.split('|').collect();
        assert_eq!(f.len(), 4, "a piece line has four fields");
        let p = nums(f[2]); assert!(p.len() % 3 == 0 && !p.is_empty());
        Piece { name: f[0].trim().to_string(), cs: nums(f[1]).iter().map(|&x| x as usize).collect(),
                path: p.chunks(3).map(|w| (w[0] as usize, w[1] as u16, w[2] as u16)).collect(), expect: f[3].trim().parse().unwrap() }
    }).collect();
    eprintln!("target: XLT {}, GL4 symmetry {}; {} pieces, {} threads, counters {}", cl.xlt, if cl.usesym { "on" } else { "off" },
              pieces.len(), th, if noprof { "off".to_string() } else { format!("mask {}", mask) });
    let next = AtomicUsize::new(0);
    let outs: Mutex<Vec<Out>> = Mutex::new(vec![]);
    let t0 = std::time::Instant::now();
    std::thread::scope(|sc| {
        for _ in 0..th {
            sc.spawn(|| {
                loop {
                    let k = next.fetch_add(1, Ordering::SeqCst);
                    if k >= pieces.len() { break; }
                    let p = &pieces[k];
                    let mut s = Solver::new(&cl, maxnodes, 1e30, true); s.set_gauge(true);
                    if !noprof { s.prof = Some(Box::new(Prof::new(mask))); }
                    assert!(s.begin(&p.cs), "hyperplane fail at a recorded piece");
                    let t = std::time::Instant::now();
                    s.solve_at(&p.path);
                    let secs = t.elapsed().as_secs_f64();
                    let o = Out { i: k, nodes: s.nodes, secs, found: s.found, prof: s.prof.take(), cst: std::array::from_fn(|q| s.cst[q].get()) };
                    eprintln!("piece {} {} depth {}: nodes {} (recorded {}) {:.2}s", k, p.name, p.path.len(), o.nodes, p.expect, secs);
                    outs.lock().unwrap().push(o);
                }
            });
        }
    });
    let mut outs = outs.into_inner().unwrap();
    outs.sort_by_key(|o| o.i);
    let (mut tn, mut ts, mut bad) = (0u64, 0f64, 0usize);
    let mut tot = Prof::new(mask);
    let mut cst = [0u64; 16];
    for o in outs.iter() {
        let p = &pieces[o.i];
        let ok = o.nodes == p.expect && !o.found;
        if !ok { bad += 1; }
        tn += o.nodes; ts += o.secs;
        for q in 0..16 { cst[q] += o.cst[q]; }
        let mut line = format!("{} {} depth {} nodes {} {} {:.3}s {:.0} nodes/s", if ok { "OK" } else { "MISMATCH" }, p.name, p.path.len(), o.nodes, p.expect, o.secs, o.nodes as f64 / o.secs);
        if let Some(q) = o.prof.as_ref() {
            for t in 0..NTEST { if (mask >> t) & 1 == 1 { line.push_str(&format!(" | t{} fails {} cut {} ({:.1}%)", t, q.fails[t], q.pruned[t], 100.0 * q.pruned[t] as f64 / o.nodes as f64)); } }
            for d in 0..MAXR + 2 {
                tot.nodes_depth[d] += q.nodes_depth[d]; tot.internal_depth[d] += q.internal_depth[d]; tot.kids_depth[d] += q.kids_depth[d];
                for t in 0..NTEST { tot.pruned_depth[t][d] += q.pruned_depth[t][d]; tot.fails_depth[t][d] += q.fails_depth[t][d]; }
            }
            for t in 0..NTEST { tot.pruned[t] += q.pruned[t]; tot.fails[t] += q.fails[t]; }
            tot.evals += q.evals;
        }
        println!("{}", line);
    }
    println!("TOTAL pieces {} mismatches {} nodes {} thread-seconds {:.1} ({:.0} nodes/s a thread) wall {:.1}s",
             outs.len(), bad, tn, ts, tn as f64 / ts, t0.elapsed().as_secs_f64());
    let c = &cst;
    println!("children (not final) {}: dead at the lastdead test {} ({:.1}%); reach choose {}; get a branching term {} ({:.2}%); so dead in choose {}",
             c[0], c[1], 100.0 * c[1] as f64 / c[0] as f64, c[12], c[13], 100.0 * c[13] as f64 / c[0] as f64, c[12] - c[13]);
    let names = ["", "", "", "", "left kernels span every b", "no b after the gauge", "gauge: no place", "right kernels span every c", "no c", "bilinear equations inconsistent", "no pair after enumerating the b", "a pair (alive)"];
    let dsum: u64 = (4..11).map(|q| c[q]).sum();
    for q in 4..12 { println!("  lastdead test ends: {:32} {:12} ({:.1}% of the dead ones)", names[q], c[q], if q < 11 { 100.0 * c[q] as f64 / dsum.max(1) as f64 } else { 0.0 }); }
    println!("lastdead tests where the tested term has the first factor of the child's term: {} ({:.1}% of the tests), {} of them dead", c[2], 100.0 * c[2] as f64 / (c[1] + (c[12] - c[13]).min(0) + c[11]).max(1) as f64, c[3]);
    println!("tight functionals of the tested term in the lastdead tests: {} not touched by the child's pair ({:.1}%), {} touched", c[14], 100.0 * c[14] as f64 / (c[14] + c[15]).max(1) as f64, c[15]);
    { let h: Vec<u64> = (0..8).map(|q| HSTAT[q].load(Ordering::Relaxed)).collect();
      if h[0] > 0 { println!("root children {} with {} nodes below them; b least in its H-orbit: {} children ({:.1}%), {} nodes ({:.1}%); pair least: {} children ({:.1}%), {} nodes ({:.1}%)",
          h[0], h[1], h[2], 100.0 * h[2] as f64 / h[0] as f64, h[3], 100.0 * h[3] as f64 / h[1] as f64, h[4], 100.0 * h[4] as f64 / h[0] as f64, h[5], 100.0 * h[5] as f64 / h[1] as f64); } }
    if !noprof {
        println!("internal nodes {} ({:.1}% of the nodes)", tot.evals, 100.0 * tot.evals as f64 / tn as f64);
        for t in 0..NTEST { if (mask >> t) & 1 == 1 {
            println!("test {}: fails at {} topmost internal nodes; cut {} nodes = {:.2}% of all", t, tot.fails[t], tot.pruned[t], 100.0 * tot.pruned[t] as f64 / tn as f64);
        } }
        println!("depth: nodes internal children-of-internal | per test: topmost fails, nodes cut below them");
        for d in 0..MAXR + 2 {
            if tot.nodes_depth[d] == 0 && tot.internal_depth[d] == 0 { continue; }
            let mut line = format!("  {:2}: {:12} {:11} {:12}", d, tot.nodes_depth[d], tot.internal_depth[d], tot.kids_depth[d]);
            for t in 0..NTEST { if (mask >> t) & 1 == 1 { line.push_str(&format!(" | t{} {} {}", t, tot.fails_depth[t][d], tot.pruned_depth[t][d])); } }
            println!("{}", line);
        }
    }
}
