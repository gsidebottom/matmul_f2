// oneleaf: the completion search of single leaves on many threads, with a record of the finished parts.
//
// The tree is that of csolve --pairsym (ccore.rs: the same routines, with paths of any length).  A piece is the search
// below one node.  A piece that passes a budget of nodes is given up: its node is expanded and its children become
// pieces of their own (handed out in batches, the newest expanded node first), so the threads share the tree of one
// hard leaf.  The node count of a leaf is that of csolve
// (one for every expanded node, and the counts of the finished pieces; the nodes of the pieces given up are counted
// apart, as "repeated").  With --log FILE every finished node down to --logdepth is written with the node count of
// its subtree, when that is --logmin nodes or more (default 1000; most nodes are dead ends of one node, and a later
// run repeats the small ones); a later run with the same file takes these subtrees as done, so a run can be stopped
// at any time.
//
// usage: oneleaf TARGET [--raw SEEDED_TSV CLASS] --in FILE [--threads N] [--budget B] [--maxsplit D] [--nopairsym] [--gauge]
//                [--log FILE] [--logdepth K] [--sat FILE] [--progress SECS] [--scatter K]
//   --scatter K: K of the threads take the children of a random open node, not of the newest, while at most 64 are open.
//   Leaves: lines "tag: v1 .. vR" (coset coordinates), or with --raw lines of 9-bit labels as the search writes them.
//   Prints a line per leaf in the form of csolve: UNSAT or SAT, the leaf, "| nodes N time Ts".
// build: rustc --edition 2021 -O -C target-cpu=native exp/oneleaf.rs -o exp/oneleaf   (ccore.rs in the folder above)
// Written 2026-12-22 for the one leaf of class 679 (L = 24) that ran over the time limit of leafcheck in the queue of
// plane raises: runs/gate/open_leaf_c679.txt has that run and the tests of this program.
#[path = "../ccore.rs"]
mod ccore;
use ccore::*;
use std::collections::HashMap;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex};

type Step = (usize, u16, u16);

// an expanded node: its children (handed out in order, in batches), the number that are not finished yet, and the
// nodes of the finished ones.  The children are kept as pairs, not as pieces: a node may have a million of them.
struct Rec { parent: Option<Arc<Rec>>, pending: AtomicUsize, nodes: AtomicU64, path: Vec<Step>,
             l: usize, kids: Vec<(u16, u16)>, next: AtomicUsize, share_each: f64 }
struct Queue { open: Vec<Arc<Rec>>, active: usize }
struct Shared {
    q: Mutex<Queue>, cv: Condvar, found: AtomicBool, sat: Mutex<Option<(Vec<u16>, Vec<u16>, bool)>>,
    nodes: AtomicU64, repeated: AtomicU64, pieces: AtomicU64, splits: AtomicU64, restored: AtomicU64,
    share_done: Mutex<f64>, maxdepth: AtomicUsize, biggest: AtomicU64, by_depth: Vec<AtomicU64>,
    log: Mutex<Option<std::fs::File>>, logdepth: usize, logmin: u64, done: HashMap<Vec<Step>, u64>, threads: usize,
}

fn log_line(sh: &Shared, path: &[Step], n: u64) {
    if path.is_empty() || path.len() > sh.logdepth || n < sh.logmin { return; }
    let mut g = sh.log.lock().unwrap();
    if let Some(f) = g.as_mut() {
        let mut s = format!("D {}", path.len());
        for &(l, b, c) in path { s.push_str(&format!(" {} {} {}", l, b, c)); }
        s.push_str(&format!(" {}\n", n));
        f.write_all(s.as_bytes()).unwrap();
    }
}

// rec has no child left that is not finished: it is finished itself, and so on upward
fn finish(sh: &Shared, rec: &Arc<Rec>) {
    let mut cur = rec.clone();
    loop {
        let total = cur.nodes.load(SeqCst) + 1;
        log_line(sh, &cur.path, total);
        match cur.parent.clone() {
            None => break,
            Some(p) => { p.nodes.fetch_add(total, SeqCst); if p.pending.fetch_sub(1, SeqCst) != 1 { break; } cur = p; }
        }
    }
}
// a child of rec is finished with n nodes (a piece that ran to its end, or a subtree of the record)
fn child_done(sh: &Shared, rec: &Arc<Rec>, n: u64) {
    rec.nodes.fetch_add(n, SeqCst);
    if rec.pending.fetch_sub(1, SeqCst) == 1 { finish(sh, rec); }
}

// --gauge (ccore.rs: the terms with one first factor have their second factors in reduced echelon form; it holds only
// when no decomposition of T mod S has fewer terms than the leaf)
static GAUGE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn worker(sh: &Shared, cl: &Class, cs: &[usize], pairsym: bool, budget: u64, maxsplit: usize, scatter: bool, seed: u64) {
    let mut rng = seed.wrapping_mul(0x9E3779B97F4A7C15) | 1;
    let mut s = Solver::new(cl, u64::MAX, 1e30, pairsym); s.set_gauge(GAUGE.load(std::sync::atomic::Ordering::Relaxed));
    let ok = s.begin(cs); assert!(ok);
    let mut kids: Vec<(u16, u16)> = vec![];
    let mut path: Vec<Step> = vec![];
    loop {
        // a batch of children of an open node: of the newest one, as a depth-first search does; a scatter thread takes
        // any open node (other parts of the tree: a completion may be anywhere) while there are few of them
        let job = {
            let mut q = sh.q.lock().unwrap();
            loop {
                if sh.found.load(SeqCst) { break None; }
                let mut got = None;
                while !q.open.is_empty() {
                    let mut j = q.open.len() - 1;
                    if scatter && q.open.len() > 1 && q.open.len() <= 64 { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; j = (rng % q.open.len() as u64) as usize; }
                    let rec = q.open[j].clone();
                    let (k0, n) = (rec.next.load(SeqCst), rec.kids.len());
                    if k0 >= n { q.open.remove(j); continue; }
                    let k1 = (k0 + (n / (64 * sh.threads)).clamp(1, 64)).min(n);
                    rec.next.store(k1, SeqCst);
                    if k1 >= n { q.open.remove(j); }
                    got = Some((rec, k0, k1)); break;
                }
                if let Some(g) = got { q.active += 1; break Some(g); }
                if q.active == 0 { break None; }
                q = sh.cv.wait(q).unwrap();
            }
        };
        let (rec, k0, k1) = match job { Some(j) => j, None => { sh.cv.notify_all(); return; } };
        let (mut nodes, mut pieces, mut share) = (0u64, 0u64, 0f64);
        for k in k0..k1 {
            if sh.found.load(SeqCst) { break; }
            let (b, c) = rec.kids[k];
            path.clear(); path.extend_from_slice(&rec.path); path.push((rec.l, b, c));
            let d = path.len();
            if d <= sh.logdepth && !sh.done.is_empty() {
                if let Some(&n) = sh.done.get(&path) { sh.restored.fetch_add(1, SeqCst); nodes += n; share += rec.share_each; child_done(sh, &rec, n); continue; }
            }
            s.nodes = 0; s.aborted = false; s.found = false; s.tlim = 1e30;
            s.maxnodes = if d >= maxsplit { u64::MAX } else { budget };
            s.solve_at(&path);
            if s.found {
                *sh.sat.lock().unwrap() = Some((s.bb[..s.r].to_vec(), s.cc[..s.r].to_vec(), s.verified()));
                sh.found.store(true, SeqCst);
                break;
            } else if s.aborted {
                s.aborted = false; sh.repeated.fetch_add(s.nodes, SeqCst); s.nodes = 0;
                let e = s.expand_at(&path, false, &mut kids); s.nodes = 0;
                sh.splits.fetch_add(1, SeqCst); nodes += 1; sh.maxdepth.fetch_max(d + 1, SeqCst);
                let n = match e { Some(_) => kids.len(), None => 0 };
                let nrec = Arc::new(Rec { parent: Some(rec.clone()), pending: AtomicUsize::new(n), nodes: AtomicU64::new(0), path: path.clone(),
                                          l: e.unwrap_or(0), kids: if n > 0 { kids.clone() } else { vec![] }, next: AtomicUsize::new(0), share_each: rec.share_each / n.max(1) as f64 });
                if n == 0 { share += rec.share_each; finish(sh, &nrec); }
                else { sh.q.lock().unwrap().open.push(nrec); sh.cv.notify_all(); }
            } else {
                let n = s.nodes;
                nodes += n; pieces += 1; share += rec.share_each;
                sh.by_depth[d.min(sh.by_depth.len() - 1)].fetch_add(n, SeqCst);
                if d >= maxsplit { sh.biggest.fetch_max(n, SeqCst); }
                log_line(sh, &path, n);
                child_done(sh, &rec, n);
            }
        }
        sh.nodes.fetch_add(nodes, SeqCst); sh.pieces.fetch_add(pieces, SeqCst); *sh.share_done.lock().unwrap() += share;
        { let mut q = sh.q.lock().unwrap(); q.active -= 1; }
        sh.cv.notify_all();
    }
}

// the quotient map of leafq.py for a class of seeded334.tsv (as in leafcheck.rs)
fn quotient_map(seeded: &str, class: usize) -> Vec<usize> {
    let txt = std::fs::read_to_string(seeded).unwrap();
    let mut lines = txt.lines();
    let hdr: Vec<&str> = lines.next().unwrap().split('\t').collect();
    let (ci, cb) = (hdr.iter().position(|h| *h == "idx").unwrap(), hdr.iter().position(|h| *h == "basis").unwrap());
    let row = lines.map(|l| l.split('\t').collect::<Vec<&str>>()).find(|f| f[ci].parse::<usize>().unwrap() == class).expect("no such class");
    let sb: Vec<usize> = row[cb].split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
    let mut basis: Vec<(usize, usize)> = vec![];
    for &v0 in sb.iter() {
        let mut v = v0;
        for &(p, b) in basis.iter() { if (v >> p) & 1 == 1 { v ^= b; } }
        if v != 0 {
            let p = (usize::BITS - 1 - v.leading_zeros()) as usize;
            basis = basis.iter().map(|&(pp, bb)| (pp, if (bb >> p) & 1 == 1 { bb ^ v } else { bb })).collect();
            basis.push((p, v));
        }
    }
    let comp: Vec<usize> = (0..9).filter(|x| !basis.iter().any(|&(p, _)| p == *x)).collect();
    (0..512usize).map(|mut a| {
        for &(p, b) in basis.iter() { if (a >> p) & 1 == 1 { a ^= b; } }
        comp.iter().enumerate().fold(0usize, |s, (i, &x)| if (a >> x) & 1 == 1 { s | (1 << i) } else { s })
    }).collect()
}

fn parse_nums(s: &str, out: &mut Vec<usize>) {
    out.clear();
    let mut cur = 0usize; let mut have = false;
    for &ch in s.as_bytes() {
        if ch >= b'0' && ch <= b'9' { cur = cur * 10 + (ch - b'0') as usize; have = true; }
        else { if have { out.push(cur); } cur = 0; have = false; }
    }
    if have { out.push(cur); }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = vec![];
    let (mut th, mut budget, mut maxsplit, mut pairsym, mut logdepth, mut progress, mut scatter, mut logmin) = (1usize, 200_000u64, usize::MAX, true, 3usize, 30.0f64, 0usize, 1000u64);
    let (mut raw, mut input, mut logf, mut satf): (Option<(String, usize)>, Option<String>, Option<String>, Option<String>) = (None, None, None, None);
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { i += 1; th = args[i].parse().unwrap(); }
            "--budget" => { i += 1; budget = args[i].parse().unwrap(); }
            "--scatter" => { i += 1; scatter = args[i].parse().unwrap(); }
            "--maxsplit" => { i += 1; maxsplit = args[i].parse().unwrap(); }
            "--logdepth" => { i += 1; logdepth = args[i].parse().unwrap(); }
            "--logmin" => { i += 1; logmin = args[i].parse().unwrap(); }
            "--progress" => { i += 1; progress = args[i].parse().unwrap(); }
            "--nopairsym" => { pairsym = false; }
            "--gauge" => { GAUGE.store(true, std::sync::atomic::Ordering::Relaxed); }
            "--raw" => { raw = Some((args[i + 1].clone(), args[i + 2].parse().unwrap())); i += 2; }
            "--in" => { i += 1; input = Some(args[i].clone()); }
            "--log" => { i += 1; logf = Some(args[i].clone()); }
            "--sat" => { i += 1; satf = Some(args[i].clone()); }
            a => pos.push(a.to_string()),
        }
        i += 1;
    }
    if pos.len() != 1 || input.is_none() || budget == 0 { eprintln!("usage: oneleaf TARGET [--raw SEEDED_TSV CLASS] --in FILE [--threads N] [--budget B] [--maxsplit D] [--nopairsym] [--log FILE] [--logdepth K] [--sat FILE] [--progress SECS]"); std::process::exit(2); }
    let cl = setup(&std::fs::read_to_string(&pos[0]).unwrap());
    eprintln!("target: XLT {}, GL4 symmetry {}; pairsym {}; {} threads, budget {} nodes a piece", cl.xlt, if cl.usesym { "on" } else { "off" }, pairsym, th, budget);
    let lq: Option<Vec<usize>> = raw.as_ref().map(|(s, c)| quotient_map(s, *c));
    let txt = std::fs::read_to_string(input.as_ref().unwrap()).unwrap();
    let leaves: Vec<&str> = txt.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()).collect();
    if logf.is_some() && leaves.len() != 1 { eprintln!("--log is for a file with one leaf"); std::process::exit(2); }
    let (mut nsat, mut v, mut cs): (usize, Vec<usize>, Vec<usize>) = (0, vec![], vec![]);
    for ln in leaves.iter() {
        match &lq {
            Some(q) => { parse_nums(ln, &mut v); v.sort_unstable(); cs.clear(); cs.extend(v.iter().map(|&x| q[x])); }
            None => { let body = match ln.find(':') { Some(p) => &ln[p + 1..], None => ln }; parse_nums(body, &mut cs); }
        }
        let name = if lq.is_some() { format!("raw: {}", ln.trim()) } else { ln.to_string() };
        let t0 = std::time::Instant::now();
        let gauge = GAUGE.load(std::sync::atomic::Ordering::Relaxed);
        let mut s = Solver::new(&cl, u64::MAX, 1e30, pairsym); s.set_gauge(gauge);
        if !s.begin(&cs) { println!("UNSAT {}| nodes 0 time {:.4}s (hyperplane)", name, t0.elapsed().as_secs_f64()); continue; }
        let mut kids: Vec<(u16, u16)> = vec![];
        let l = match s.root_expand(&mut kids) { Some(l) => l, None => { println!("UNSAT {}| nodes 1 time {:.4}s", name, t0.elapsed().as_secs_f64()); continue; } };
        // the record of an earlier run of this leaf
        let head = format!("# leaf {} pairsym {}{}", cs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "), pairsym as u8, if gauge { " gauge 1" } else { "" });
        let mut done: HashMap<Vec<Step>, u64> = HashMap::new();
        let mut logw = None;
        if let Some(f) = logf.as_ref() {
            if let Ok(old) = std::fs::read_to_string(f) {
                let mut it = old.lines();
                if let Some(h) = it.next() { if h != head { eprintln!("the record {} is of another leaf or option", f); std::process::exit(2); } }
                let mut w: Vec<usize> = vec![];
                for dl in it {
                    if !dl.starts_with("D ") || !dl.ends_with(|c: char| c.is_ascii_digit()) { continue; }
                    parse_nums(dl, &mut w);
                    if w.len() < 2 || w.len() != 2 + 3 * w[0] { continue; }      // (a line cut off by a stop)
                    let p: Vec<Step> = (0..w[0]).map(|k| (w[1 + 3 * k], w[2 + 3 * k] as u16, w[3 + 3 * k] as u16)).collect();
                    done.insert(p, w[w.len() - 1] as u64);
                }
                eprintln!("the record {}: {} finished subtrees", f, done.len());
            }
            let fresh = !std::path::Path::new(f).exists() || std::fs::metadata(f).map(|m| m.len() == 0).unwrap_or(true);
            let mut w = std::fs::OpenOptions::new().create(true).append(true).open(f).expect("cannot open the record");
            if fresh { writeln!(w, "{}", head).unwrap(); } else { writeln!(w).unwrap(); }     // (a new line after a line cut off)
            logw = Some(w);
        }
        let sh = Shared { q: Mutex::new(Queue { open: vec![], active: 0 }), cv: Condvar::new(), found: AtomicBool::new(false), sat: Mutex::new(None),
                          nodes: AtomicU64::new(1), repeated: AtomicU64::new(0), pieces: AtomicU64::new(0), splits: AtomicU64::new(0), restored: AtomicU64::new(0),
                          share_done: Mutex::new(0.0), maxdepth: AtomicUsize::new(1), biggest: AtomicU64::new(0), by_depth: (0..MAXR + 2).map(|_| AtomicU64::new(0)).collect(),
                          log: Mutex::new(logw), logdepth, logmin, done, threads: th.max(1) };
        let root = Arc::new(Rec { parent: None, pending: AtomicUsize::new(kids.len()), nodes: AtomicU64::new(0), path: vec![],
                                  l, kids: kids.clone(), next: AtomicUsize::new(0), share_each: 1.0 / kids.len().max(1) as f64 });
        let msplit = maxsplit.min(cs.len() - 1);
        if leaves.len() == 1 { eprintln!("the root: branching term {}, {} children", l, kids.len()); }
        if !kids.is_empty() { sh.q.lock().unwrap().open.push(root.clone()); }
        std::thread::scope(|sc| {
            for k in 0..th.max(1) { let (sh, cl, cs) = (&sh, &cl, &cs); sc.spawn(move || worker(sh, cl, cs, pairsym, budget, msplit, k < scatter, k as u64 + 1)); }
            let mut last = std::time::Instant::now();
            let mut q = sh.q.lock().unwrap();
            loop {
                if sh.found.load(SeqCst) || (q.open.is_empty() && q.active == 0) { break; }
                let (g, _) = sh.cv.wait_timeout(q, std::time::Duration::from_millis(500)).unwrap(); q = g;
                if last.elapsed().as_secs_f64() >= progress {
                    last = std::time::Instant::now();
                    let bd: Vec<String> = sh.by_depth.iter().enumerate().filter(|(_, x)| x.load(SeqCst) > 0).map(|(d, x)| format!("{}:{:.2e}", d, x.load(SeqCst) as f64)).collect();
                    eprintln!("t={:.0}s nodes {} repeated {} pieces {} expanded {} restored {} open nodes {} with {} children waiting, active {} deepest {} share {:.4}% largest unsplit {} | nodes of the pieces by depth {}",
                              t0.elapsed().as_secs_f64(), sh.nodes.load(SeqCst), sh.repeated.load(SeqCst), sh.pieces.load(SeqCst), sh.splits.load(SeqCst), sh.restored.load(SeqCst), q.open.len(),
                              q.open.iter().map(|r| r.kids.len().saturating_sub(r.next.load(SeqCst))).sum::<usize>(), q.active, sh.maxdepth.load(SeqCst), 100.0 * *sh.share_done.lock().unwrap(), sh.biggest.load(SeqCst), bd.join(" "));
                }
            }
            drop(q); sh.cv.notify_all();
        });
        let dt = t0.elapsed().as_secs_f64();
        let found = sh.sat.lock().unwrap().clone();
        match found {
            Some((bb, cc, ver)) => {
                nsat += 1;
                let line = format!("SAT {} | cosets {} | verified {} | B {} C {}", name, cs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "), ver as u8,
                                   bb.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "), cc.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "));
                println!("{}", line);
                if let Some(f) = satf.as_ref() { let mut w = std::fs::OpenOptions::new().create(true).append(true).open(f).unwrap(); writeln!(w, "{}", line).unwrap(); }
            }
            None => {
                // every piece is accounted for: nothing waits, the root has no open child, and the two counts agree
                assert_eq!(root.pending.load(SeqCst), 0, "a part of the tree is not finished");
                let n = root.nodes.load(SeqCst) + 1;
                assert_eq!(n, sh.nodes.load(SeqCst), "the two node counts differ");
                println!("UNSAT {}| nodes {} time {:.4}s", name, n, dt);
            }
        }
        if leaves.len() == 1 || dt > 5.0 {
            eprintln!("end t={:.1}s: nodes {} repeated {} pieces {} expanded {} restored {} deepest {} largest unsplit {}", dt, sh.nodes.load(SeqCst), sh.repeated.load(SeqCst),
                      sh.pieces.load(SeqCst), sh.splits.load(SeqCst), sh.restored.load(SeqCst), sh.maxdepth.load(SeqCst), sh.biggest.load(SeqCst));
        }
    }
    println!("FINAL {}", if nsat > 0 { "SAT" } else { "UNSAT" });
}
