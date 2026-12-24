// csolve: Tomar's completion search tsolve334 (B334 archive, search/leaves/tsolve334.cc) in Rust, with the same tree.
//
// A leaf question: the first factors a_1..a_R (coset coordinates of T mod S) of a decomposition; find second and third
// factors b_t (3 x 4, 12 bits) and c_t (4 x 3, 12 bits) with sum_t a_t (x) b_t (x) c_t = T mod S, or prove there are none.
// The search is his: at a node it computes, for every functional X on the first-factor space, the rank and the bases of
// the residual T(X) - sum over the assigned terms; it branches on the unassigned term with the fewest candidate pairs
// (b, c) under the rules of Lemma 6.1 of his <3,3,4> paper (at the root, among the terms whose coset occurs once, with b
// restricted to the smallest of its orbit under b -> b S, S in GL4, when T is invariant); a pair is kept when every
// functional with X(a) = 1 keeps rank T(X) <= u_X after it; equal first factors take their pairs in increasing order.
// The same branching term at every node, so on a leaf without a completion the number of nodes is his, whatever the
// order of the candidates; the candidates are also listed in his order.
//
// What is faster: the count of the candidates of a term enumerates the b of its linear system by a Gray code and does
// not build lists, stops as soon as the count exceeds the best count so far (his cap), and the terms are counted with
// the likely-small ones first (the choice is the same: the least count, ties to the lowest term).
// At the root the information of every T(X) comes from the class, and a term whose coset occurs once takes only the 15
// nonzero b that are the smallest of their orbit (not a Gray code over all 4,095).  The search itself is in ccore.rs.
//
// --pairsym: also the symmetry of the pairs (b, c) under GL4 beyond his root rule (a smaller tree; not his).
// --gauge: the terms with one first factor a (a group of k terms) enter every equation only through the matrix
// M = sum b_i c_i^T.  When T mod S has no decomposition with fewer terms than the leaf (a raise from a proved bound:
// the leaf has as many terms as the bound), M has rank k in every completion, so the pairs with this M are the
// (B G, C G^-T), G in GL_k, and exactly one of them has the b_i, in the order of the terms, as the reduced echelon
// basis of their span.  Only that one is searched (in place of his order of the pairs, which it implies): a smaller
// tree, not his.  Without that premise the rule can lose a completion (one with a group of lower rank).
//
// usage: csolve TARGET INSTANCES [--threads T] [--timelimit S] [--maxnodes N] [--pairsym] [--gauge]
//   TARGET: lines "x y z" (T mod S); INSTANCES: lines "tag: v1 .. vR" (as leafq.py writes).  Output lines as tsolve334:
//   "UNSAT|SAT|ABORT <line>| nodes N time Ts", in the order of the input.
// build: rustc --edition 2021 -O -C target-cpu=native csolve.rs -o csolve   (ccore.rs in the same folder)
mod ccore;
use ccore::*;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = vec![]; let mut th = 1usize; let mut tlim = 1e30f64; let mut maxnodes = u64::MAX; let mut pairsym = false; let mut gauge = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { i += 1; th = args[i].parse().unwrap(); }
            "--timelimit" => { i += 1; tlim = args[i].parse().unwrap(); }
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            "--pairsym" => { pairsym = true; }
            "--gauge" => { gauge = true; }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 2 { eprintln!("usage: csolve TARGET INSTANCES [--threads T] [--timelimit S] [--maxnodes N] [--pairsym]"); std::process::exit(2); }
    let cl = setup(&std::fs::read_to_string(&pos[0]).unwrap());
    eprintln!("target: XLT {}, GL4 symmetry {}", cl.xlt, if cl.usesym { "on" } else { "off" });
    // the leaves stream through in batches; the results are written in the order of the input
    use std::io::BufRead;
    let mut rd = std::io::BufReader::with_capacity(1 << 22, std::fs::File::open(&pos[1]).unwrap());
    let mut w = std::io::BufWriter::with_capacity(1 << 22, std::io::stdout().lock());
    let batch = 1usize << 16;
    loop {
        let mut lines: Vec<String> = Vec::with_capacity(batch);
        let mut ln = String::new();
        while lines.len() < batch {
            ln.clear();
            if rd.read_line(&mut ln).unwrap() == 0 { break; }
            let s = ln.trim_end();
            if !s.trim().is_empty() { lines.push(s.to_string()); }
        }
        if lines.is_empty() { break; }
        let next = AtomicUsize::new(0);
        let out: Vec<std::sync::Mutex<String>> = (0..lines.len()).map(|_| std::sync::Mutex::new(String::new())).collect();
        std::thread::scope(|sc| {
            for _ in 0..th.max(1) {
                sc.spawn(|| { let mut s = Solver::new(&cl, maxnodes, tlim, pairsym); s.set_gauge(gauge); loop {
                    let k = next.fetch_add(1, Ordering::Relaxed); if k >= lines.len() { break; }
                    let ln = lines[k].as_str();
                    let body = match ln.find(':') { Some(p) => &ln[p + 1..], None => ln };
                    let v: Vec<usize> = body.split_whitespace().map(|x| x.parse().unwrap()).collect();
                    let pre = s.begin(&v);
                    if pre { s.solve(); }
                    let dt = s.t0.elapsed().as_secs_f64();
                    let res = if s.found { "SAT" } else if s.aborted { "ABORT" } else { "UNSAT" };
                    let mut line = format!("{} {}| nodes {} time {:.4}s{}", res, ln, s.nodes, dt, if pre { "" } else { " (hyperplane fail)" });
                    if s.found {
                        // verify: for every functional X, T(X) = sum over the terms with X(a) = 1 of b c^T
                        let ok = s.verified();
                        line.push_str(&format!(" | verified {} | B", ok as u8)); for l in 0..s.r { line.push_str(&format!(" {}", s.bb[l])); }
                        line.push_str(" C"); for l in 0..s.r { line.push_str(&format!(" {}", s.cc[l])); }
                    }
                    *out[k].lock().unwrap() = line;
                } });
            }
        });
        for o in out.iter() { writeln!(w, "{}", o.lock().unwrap()).unwrap(); }
    }
    w.flush().unwrap();
    eprintln!("check_after failed {} times", CHECK_FAILS.load(Ordering::Relaxed));
}
