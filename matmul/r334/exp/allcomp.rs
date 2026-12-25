// allcomp: every completion of the leaves of a point search T mod <v>, each with the lift test of exp/lift.rs.
//
// Why: a decomposition of <3,3,4> with 27 terms of which one has the first factor v gives a completion of a leaf of the
// point search of v whose lift leaves a remainder of rank 1 (exp/lift.rs).  The point search of class 708 (v = 84) at
// L = 26 found leaves with a completion (2026-12-25), so its leaves no longer refute such a decomposition by
// themselves; this program lists every completion of a leaf and tests every lift of each.
//
// The search is that of csolve (ccore.rs) in its all-completions mode: a completion does not end it.  Its symmetry
// rules (at the root a b that is the smallest of its orbit under GL4, with --pairsym also below the root a pair that is
// the smallest under the elements of GL4 that fix the assigned pairs, and his increasing order of the pairs of equal
// first factors) keep at least one completion of every class under GL4 and the order of the terms of equal coset, as
// for a leaf without a completion.  The lift test gives the same answer on every member of a class: GL4 acts on the
// second and third factors by invertible maps and fixes T and the first factors, so the rank of every M_e is kept, and
// the terms of equal coset have the same two lifts.  The rule for equal first factors (--gauge) is not offered: it keeps
// one decomposition of the matrix of a group, and the lifts of the other decompositions differ.
//
// usage: allcomp TARGET INSTANCES --point V [--threads T] [--timelimit S] [--maxnodes N] [--nopairsym] [--nosym]
//                [--rank2] [--canon] [--out FILE]
//   TARGET: lines "x y z" (T mod <v>, as leafq.py writes); INSTANCES: lines "tag: q1 .. qR" (coset coordinates).
//   --nosym: no GL4 rule at all (every completion; a test of the rules); --nopairsym: only the root rule;
//   --rank2: also test for a lift of rank 2 (a decomposition of T with 28 terms; about a second a completion);
//   --canon: the class of each completion under GL4 (the least key over the group) and the size of its stabilizer;
//   --nolift: no lift test (a target that is not T mod <v>: the counts and the classes only; --point is then any value).
//   Output: per completion "COMP tag n | rank0 R dim D | min 0|1|2|>=2|>=3 [| orbit H stab K] | B b1 .. C c1 ..", for a
//   lift of rank <= 2 a line "SCHEME tag n | terms N | e E | extra b c .. | multiplied out 0|1", and per leaf
//   "LEAF tag | completions N | nodes M | time Ts | min1 K | min2 K | errors K | done|ABORT|hyperplane fail ...".
// build: rustc --edition 2021 -O -C target-cpu=native exp/allcomp.rs -o exp/allcomp  (from the folder of ccore.rs)
#[path = "../ccore.rs"]
mod ccore;
#[path = "lift.rs"]
mod lift;
use ccore::*;
use lift::*;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

struct Stat { n: u64, min1: u64, min2: u64, zero: u64, errors: u64, dmin: usize, dmax: usize, r0min: u32,
              orbits: std::collections::HashMap<u64, u32>, t0: std::time::Instant, tlast: f64 }

fn fnv(v: &[u32]) -> u64 { let mut h = 0xcbf29ce484222325u64; for &x in v { for k in 0..4 { h ^= ((x >> (8 * k)) & 255) as u64; h = h.wrapping_mul(0x100000001b3); } } h }

// the key of a completion: per term b << 12 | c, sorted within each group of equal cosets (its terms can be permuted);
// the class: the least key over GL4 (as a hash) and the number of elements of GL4 that fix the key
fn canon(cl: &Class, a: &[usize], bb: &[u16], cc: &[u16]) -> (u64, u32) {
    let r = a.len();
    let mut groups: Vec<Vec<usize>> = vec![];
    for l in 0..r { match groups.iter_mut().find(|g| a[g[0]] == a[l]) { Some(g) => g.push(l), None => groups.push(vec![l]) } }
    let sortg = |k: &mut Vec<u32>| { for g in groups.iter() { if g.len() > 1 { let mut vals: Vec<u32> = g.iter().map(|&l| k[l]).collect(); vals.sort(); for (i, &l) in g.iter().enumerate() { k[l] = vals[i]; } } } };
    let mut k0: Vec<u32> = (0..r).map(|l| (bb[l] as u32) << 12 | cc[l] as u32).collect(); sortg(&mut k0);
    let mut best = vec![u32::MAX; r]; let mut stab = 0u32; let mut cur = vec![0u32; r];
    for g in 0..cl.gl4.len() {
        for l in 0..r { cur[l] = (cl.act_b(g, bb[l]) as u32) << 12 | cl.act_c(g, cc[l]) as u32; }
        sortg(&mut cur);
        if cur == k0 { stab += 1; }
        if cur < best { best.copy_from_slice(&cur); }
    }
    (fnv(&best), stab)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = vec![]; let mut th = 1usize; let mut tlim = 1e30f64; let mut maxnodes = u64::MAX;
    let mut pairsym = true; let mut nosym = false; let mut rank2 = false; let mut canon_on = false; let mut nolift = false; let mut outp: Option<String> = None; let mut v: u16 = 0;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { i += 1; th = args[i].parse().unwrap(); }
            "--timelimit" => { i += 1; tlim = args[i].parse().unwrap(); }
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            "--point" => { i += 1; v = args[i].parse().unwrap(); }
            "--nopairsym" => { pairsym = false; }
            "--nosym" => { nosym = true; }
            "--rank2" => { rank2 = true; }
            "--canon" => { canon_on = true; }
            "--nolift" => { nolift = true; }
            "--out" => { i += 1; outp = Some(args[i].clone()); }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 2 || v == 0 || v >= 512 { eprintln!("usage: allcomp TARGET INSTANCES --point V [--threads T] [--timelimit S] [--maxnodes N] [--nopairsym] [--nosym] [--rank2] [--canon] [--out FILE]"); std::process::exit(2); }
    let mut cl = setup(&std::fs::read_to_string(&pos[0]).unwrap());
    let sym_in = cl.usesym;
    if nosym { cl.usesym = false; }
    eprintln!("allcomp: target {}, point {}, GL4 symmetry {} (of the target: {}), pair symmetry {}, rank-2 test {}, classes {}",
        pos[0], v, if cl.usesym { "on" } else { "off" }, if sym_in { "yes" } else { "no" }, if pairsym && cl.usesym { "on" } else { "off" }, rank2, canon_on);
    let leaves: Vec<(String, Vec<usize>)> = std::fs::read_to_string(&pos[1]).unwrap().lines().filter(|s| !s.trim().is_empty()).map(|ln| {
        let (tag, body) = match ln.find(':') { Some(p) => (ln[..p].trim().to_string(), &ln[p + 1..]), None => (String::from("leaf"), ln) };
        (tag, body.split_whitespace().map(|x| x.parse().unwrap()).collect())
    }).collect();
    let out: Arc<Mutex<Box<dyn Write + Send>>> = Arc::new(Mutex::new(match &outp {
        Some(f) => Box::new(std::io::BufWriter::new(std::fs::File::create(f).unwrap())),
        None => Box::new(std::io::BufWriter::new(std::io::stdout())),
    }));
    let next = AtomicUsize::new(0);
    let cl = &cl;
    std::thread::scope(|sc| {
        for _ in 0..th.max(1) {
            sc.spawn(|| { let mut s = Solver::new(cl, maxnodes, tlim, pairsym); loop {
                let k = next.fetch_add(1, Ordering::Relaxed); if k >= leaves.len() { break; }
                let (tag, q) = (&leaves[k].0, &leaves[k].1);
                let st = Arc::new(Mutex::new(Stat { n: 0, min1: 0, min2: 0, zero: 0, errors: 0, dmin: usize::MAX, dmax: 0, r0min: u32::MAX,
                                                    orbits: std::collections::HashMap::new(), t0: std::time::Instant::now(), tlast: 0.0 }));
                let pre = s.begin(q);
                {
                    let st = st.clone(); let out = out.clone(); let tag = tag.clone();
                    s.allsol = Some(Box::new(move |a: &[usize], bb: &[u16], cc: &[u16]| {
                        let reps: Vec<u16> = a.iter().map(|&x| rep_of(x, v)).collect();
                        let res = if nolift { Err(String::from("-")) } else { lift_test(&reps, v, bb, cc, rank2) };
                        let cls = if canon_on { Some(canon(cl, a, bb, cc)) } else { None };
                        let mut g = st.lock().unwrap();
                        g.n += 1;
                        let mut line = format!("COMP {} {}", tag, g.n);
                        let mut extra_line: Option<String> = None;
                        match res {
                            Err(e) => { if nolift { line.push_str(" | no lift test"); } else { g.errors += 1; line.push_str(&format!(" | ERROR {}", e)); } }
                            Ok(r) => {
                                g.dmin = g.dmin.min(r.dim); g.dmax = g.dmax.max(r.dim); g.r0min = g.r0min.min(r.rank0);
                                let (minw, scheme): (&str, Option<(u64, Vec<(u16, u16)>)>) =
                                    if let Some(e) = r.zero { g.zero += 1; g.min1 += 1; ("0", Some((e, vec![]))) }
                                    else if let Some((e, b, c)) = r.le1 { g.min1 += 1; ("1", Some((e, vec![(b, c)]))) }
                                    else if let Some((e, b1, c1, b2, c2)) = r.le2 { g.min2 += 1; ("2", Some((e, vec![(b1, c1), (b2, c2)]))) }
                                    else if r.le2_tested { (">=3", None) } else { (">=2", None) };
                                line.push_str(&format!(" | rank0 {} dim {} | min {}", r.rank0, r.dim, minw));
                                if let Some((e, ex)) = scheme {
                                    let ok = scheme_ok(&reps, v, bb, cc, e, &ex);
                                    let mut sl = format!("SCHEME {} {} | terms {} | e {} | extra", tag, g.n, reps.len() + ex.len(), e);
                                    for &(b, c) in ex.iter() { sl.push_str(&format!(" {} {}", b, c)); }
                                    sl.push_str(&format!(" | multiplied out {}", ok as u8));
                                    extra_line = Some(sl);
                                }
                            }
                        }
                        if let Some((h, stb)) = cls { line.push_str(&format!(" | orbit {:016x} stab {}", h, stb)); g.orbits.insert(h, stb); }
                        line.push_str(" | B"); for &b in bb.iter() { line.push_str(&format!(" {}", b)); }
                        line.push_str(" C"); for &c in cc.iter() { line.push_str(&format!(" {}", c)); }
                        let el = g.t0.elapsed().as_secs_f64();
                        if el - g.tlast > 60.0 { g.tlast = el; eprintln!("  {}: {} completions after {:.0} s (min 1: {}, min 2: {})", tag, g.n, el, g.min1, g.min2); }
                        drop(g);
                        let mut o = out.lock().unwrap();
                        writeln!(o, "{}", line).unwrap();
                        if let Some(sl) = extra_line { writeln!(o, "{}", sl).unwrap(); }
                        false
                    }));
                }
                if pre { s.solve(); }
                s.allsol = None;
                let g = st.lock().unwrap();
                let dt = s.t0.elapsed().as_secs_f64();
                let state = if !pre { "hyperplane fail" } else if s.aborted { "ABORT" } else if s.found { "STOPPED" } else { "done" };
                let mut line = format!("LEAF {} | completions {} | nodes {} | time {:.2}s | min1 {} | min2 {} | zero {} | errors {}",
                    tag, s.nsol, s.nodes, dt, g.min1, g.min2, g.zero, g.errors);
                if g.n > 0 { line.push_str(&format!(" | dim {}..{} | rank0 >= {}", g.dmin, g.dmax, g.r0min)); }
                if canon_on { let sum: u64 = g.orbits.values().map(|&stb| 20160 / stb as u64).sum(); line.push_str(&format!(" | classes {} of {} completions in all", g.orbits.len(), sum)); }
                if s.nsol != g.n { line.push_str(&format!(" | COUNT MISMATCH {}", g.n)); }
                line.push_str(&format!(" | {}", state));
                drop(g);
                let mut o = out.lock().unwrap(); writeln!(o, "{}", line).unwrap(); o.flush().unwrap();
                eprintln!("{}", line);
            } });
        }
    });
    out.lock().unwrap().flush().unwrap();
    eprintln!("check_after failed {} times", CHECK_FAILS.load(Ordering::Relaxed));
}
