// rank_v: the rank bound in one verified call (src/main_theorem.rs, stage R6 of PLAN_reduction.md).  This driver is
// not verified: it reads the files, finds the witnesses of the group elements of each IP and box, writes the record
// of the finished steps, and calls rank_prove once.
//
//   rank_v ROOT WITDIR STEPS BOXES [--threads N] [--record FILE] [--start table] [--round-robin] [--prepare-only]
//          [--heavy FILE|none]
//       ROOT: the folder of the port (the folder above verus_ckern).  WITDIR: the witness files that
//       ../classes/run_rowcls.sh writes (cNNN.wit and point.wit for the rows of the 88 IPs, kept.wit, mono.wit,
//       closure.wit, points.wit).  STEPS: a file with the steps of the ladder in order, "c150,c159,...,m298,...":
//       cN raises class N by its IP (class 492 by the IP of the point), mN gives class N the bound of a class of
//       larger dimension (its line of mono.wit); runs/r6/make_steps_full.py writes the whole ladder.  BOXES: the
//       boxes, "13,22,22;18,0,4;...".
//       The options are those of the route's runs: an IP of a small class has its order o_tighta and the split 5,
//       a large class the order of the route's run (classes/runs/full/order_N.chosen) and the split 6 (5 for
//       classes 485, 487 and 490), the point the orbit order 0,3,2,4,5 and the split 4; each with the node limit
//       1,000,000, the jobs over 300 s in the route's runs split again at depth split + 4 (--heavy), and the hard lists
//       refuted with the node limit 2,000,000,000.  A box has the labels in the order rank three, two, one, the
//       split 7 (5 for the box 13,22,22) and the node limits 1,000,000 and 2,000,000,000.
//       --record FILE: the record of the finished steps and boxes.  The driver writes a line after each step (with
//       the bounds of the ladder at that time) and after each box.  A run that finds the file starts the ladder from
//       the bounds of its last step, with the steps after it, and does not run its boxes: a restart, whose result
//       then rests also on the record.  The first line of the record names the inputs (steps, boxes, class table,
//       start); a record of other inputs is refused.
//       --start table: a test: the ladder starts from the bounds of Tomar's table in place of RR's, as a claim.
//       --prepare-only: read and prepare everything, print it, and stop before the call.
//       --heavy FILE: the jobs of the route's runs that took over 300 s, each by its elements (the file that
//       runs/r6/make_heavy.sh writes); the default is ROOT/verus_ckern/runs/r6/heavy_jobs.txt, and none splits no
//       job again.  The route's job logs name a job by its index in ipenum's job list.  The verified search cuts
//       branches before the split depth that ipenum keeps, so its job list is shorter and an index names another
//       job there.  The driver makes that list with the functions that the verified call uses (build,
//       IpLeaf::splitter, run_split) and marks the jobs with these elements.  The marks only share the work among
//       the threads: the result does not depend on them.
// Build with the feature wide (sets of 512 elements; the class IPs fit in them too):
//   cargo build --release --features wide --example rank_v
use ckern_verified::ip_build::{build, IpFile};
use ckern_verified::ip_entry::IpReport;
use ckern_verified::ip_job::run_split;
use ckern_verified::ip_leaf::IpLeaf;
use ckern_verified::ip_threads::refine;
use ckern_verified::ladder::{SymTab, SymW};
use ckern_verified::main_search::ip0_make;
use ckern_verified::main_theorem::{rank_prove, BoxIn, ClosureIn, RaiseIn, Report, Step};
use ckern_verified::raise::mm3_rows;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::env;
use std::fs;
use std::io::Write;
use std::time::Instant;

#[allow(dead_code)]
mod common;
use common::{group_witnesses, label_order, mmul, mtr, parse_ints, read_ip};

struct Table {
    reps: Vec<Vec<u16>>,
    rr: Vec<u8>,
    tab: Vec<u8>,
    dim: Vec<usize>,
}

fn read_table(path: &str) -> Table {
    let mut t = Table { reps: Vec::new(), rr: Vec::new(), tab: Vec::new(), dim: Vec::new() };
    for line in fs::read_to_string(path).expect("cannot read the class table").lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let a: Vec<&str> = line.split('\t').collect();
        assert_eq!(a[0].parse::<usize>().unwrap(), t.reps.len());
        let fs_: Vec<u16> = parse_ints(a[6]);
        t.reps.push((1..512u16).filter(|&w| fs_.iter().all(|&f| (w & f).count_ones() % 2 == 0)).collect());
        t.dim.push(a[1].parse().unwrap());
        t.tab.push(a[3].parse().unwrap());
        t.rr.push(a[4].parse().unwrap());
    }
    assert_eq!(t.reps.len(), 496);
    t
}

// the inverse of every invertible 3x3 matrix
fn inverses() -> Vec<u16> {
    let id = 0b100_010_001u16;
    let mut inv = vec![0u16; 512];
    for a in 0..512u16 {
        for b in 0..512u16 {
            if mmul(a, b) == id {
                inv[a as usize] = b;
                break;
            }
        }
    }
    inv
}

// The group element a -> P a Q (tr false) or a -> P a^T Q as a symmetry of <3,3,3> (as in ladder_v and main_v).
fn sym_of(inv: &[u16], tr: bool, p: u16, q: u16) -> SymW {
    let a = p;
    let b = inv[q as usize];
    let ai = inv[p as usize];
    let m1: Vec<u16> = (0..9).map(|x| mmul(mmul(a, if tr { mtr(1 << x) } else { 1 << x }), q)).collect();
    let (bs, cs): (Vec<u16>, Vec<u16>) = if tr {
        ((0..9).map(|z| mmul(b, mtr(1 << z))).collect(), (0..9).map(|y| mmul(mtr(1 << y), ai)).collect())
    } else {
        ((0..9).map(|y| mmul(b, 1 << y)).collect(), (0..9).map(|z| mmul(1 << z, ai)).collect())
    };
    let prow: Vec<u16> =
        (0..9).map(|i2| (0..9).filter(|&i| (m1[i] >> i2) & 1 == 1).fold(0u16, |acc, i| acc | (1 << i))).collect();
    SymW { prow, bs, cs, sw: tr }
}

// the group: a -> P a Q and a -> P a^T Q for the 168 x 168 pairs of invertible matrices, with the index of each
fn group_syms(inv: &[u16]) -> (Vec<SymW>, HashMap<(bool, u16, u16), usize>) {
    let gl: Vec<u16> = (0..512u16).filter(|&a| inv[a as usize] != 0).collect();
    let mut syms: Vec<SymW> = Vec::with_capacity(2 * gl.len() * gl.len());
    let mut gidx: HashMap<(bool, u16, u16), usize> = HashMap::new();
    for tr in [false, true] {
        for &p in gl.iter() {
            for &q in gl.iter() {
                gidx.insert((tr, p, q), syms.len());
                syms.push(sym_of(inv, tr, p, q));
            }
        }
    }
    (syms, gidx)
}

// a witness file: one line a row, "class tr P Q"
fn read_wit(path: &str, inv: &[u16]) -> (Vec<usize>, Vec<SymW>) {
    let mut rowc = Vec::new();
    let mut roww = Vec::new();
    for line in fs::read_to_string(path).expect("cannot read a witness file").lines() {
        let a: Vec<i64> = parse_ints(line);
        assert_eq!(a.len(), 4, "a witness line must be: class tr P Q");
        rowc.push(if a[0] < 0 { usize::MAX } else { a[0] as usize });
        roww.push(sym_of(inv, a[1] == 1, a[2] as u16, a[3] as u16));
    }
    (rowc, roww)
}

fn rank3(x: u16) -> usize {
    let mut bas: Vec<u16> = Vec::new();
    for i in 0..3 {
        let mut r = (x >> (3 * i)) & 7;
        for &b in bas.iter() {
            r = r.min(r ^ b);
        }
        if r != 0 {
            bas.push(r);
        }
    }
    bas.len()
}

// the long jobs of the route's runs, by class: lines "cN index seconds leaves elements" (runs/r6/make_heavy.sh)
fn read_heavy(path: &str) -> HashMap<usize, HashSet<Vec<u16>>> {
    let mut h: HashMap<usize, HashSet<Vec<u16>>> = HashMap::new();
    for line in fs::read_to_string(path).unwrap_or_else(|_| panic!("cannot read {}", path)).lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let a: Vec<&str> = line.split_whitespace().collect();
        assert!(a.len() == 5 && a[0].starts_with('c'), "a bad line in {}: {}", path, line);
        let c: usize = a[0][1..].parse().expect("a bad class in the file of the long jobs");
        let el: Vec<u16> = a[4].split(',').map(|x| x.parse().expect("a bad element in the file of the long jobs")).collect();
        h.entry(c).or_default().insert(el);
    }
    h
}

// the IP of a class and the options of the route's run
struct IpSpec {
    ipns: String,
    order_file: Option<String>,
    orbit: Option<Vec<usize>>,
    e: Vec<u16>,
    split: usize,
    wit: String,
}

fn ip_spec(root: &str, witdir: &str, c: usize) -> IpSpec {
    if c == 492 {
        return IpSpec {
            ipns: format!("{}/inputs/e1g/ip/ipns", root),
            order_file: None,
            orbit: Some(vec![0, 3, 2, 4, 5]),
            e: vec![1],
            split: 4,
            wit: format!("{}/point.wit", witdir),
        };
    }
    let eb = |dir: &str| -> Vec<u16> {
        let t = fs::read_to_string(format!("{}/eb", dir)).expect("cannot read eb");
        parse_ints(t.split_whitespace().next().expect("an empty eb"))
    };
    let small = format!("{}/inputs/small_classes/ip/c{}", root, c);
    if std::path::Path::new(&small).is_dir() {
        return IpSpec {
            ipns: format!("{}/ipns", small),
            order_file: Some(format!("{}/o_tighta", small)),
            orbit: None,
            e: eb(&small),
            split: 5,
            wit: format!("{}/c{}.wit", witdir, c),
        };
    }
    let large = format!("{}/inputs/e1g/ip/hcap/run/c{}", root, c);
    assert!(std::path::Path::new(&large).is_dir(), "class {} has no IP", c);
    // classes/runs/full/order_N.chosen names the order file on the machine of the route's run; the part of the path
    // after the folder of the port names the same file here
    let chosen = fs::read_to_string(format!("{}/classes/runs/full/order_{}.chosen", root, c)).expect("cannot read order_N.chosen");
    let rel = chosen.trim().rsplit("tomar_port_2026-12-08/").next().unwrap().to_string();
    IpSpec {
        ipns: format!("{}/ipns", large),
        order_file: Some(format!("{}/{}", root, rel)),
        orbit: None,
        e: eb(&large),
        split: if c == 485 || c == 487 || c == 490 { 5 } else { 6 },
        wit: format!("{}/c{}.wit", witdir, c),
    }
}

// What the reporter knows of a step: its name, its class, the class of a step of monotonicity, R and the rows of an IP.
struct StepInfo {
    name: String,
    c: usize,
    c2: Option<usize>,
    r: usize,
    nrows: usize,
}

struct Rec {
    file: RefCell<Option<fs::File>>,
    steps: Vec<StepInfo>,
    offset: usize,
    boxes: Vec<(u8, u8, u8)>,
    table: Table,
    t: RefCell<Instant>,
    t0: Instant,
}

impl Rec {
    fn write(&self, line: &str) {
        if let Some(f) = self.file.borrow_mut().as_mut() {
            writeln!(f, "{}", line).expect("cannot write the record");
            f.flush().expect("cannot write the record");
            f.sync_data().expect("cannot write the record");
        }
    }
    fn lap(&self) -> f64 {
        let s = self.t.borrow().elapsed().as_secs_f64();
        *self.t.borrow_mut() = Instant::now();
        s
    }
}

fn counts(rep: &IpReport) -> String {
    let s = &rep.st;
    format!(
        "nodes {} leaves {} check value {:016x}; {} refuted, {} SATISFIABLE, {} over the node limit; {} kernel nodes; jobs {}",
        s.nodes.wrapping_sub(rep.njobs as u64),
        s.leaves,
        s.hash,
        s.unsat,
        s.sat,
        s.abort,
        s.kn_nodes,
        rep.njobs
    )
}

impl Report for Rec {
    fn step(&self, i: usize, ok: bool, lb: &Vec<u8>, rep: &IpReport) {
        let dt = self.lap();
        let k = self.offset + i;
        let s = &self.steps[i];
        let c = s.c;
        let tb = &self.table;
        match s.c2 {
            Some(c2) => println!(
                "step {} {}: class {} (dimension {}): {} from class {} (dimension {}): bound {} (RR {}, table {}) ({:.1} s, {:.0} s in all)",
                k, s.name, c, tb.dim[c], if ok { "BOUND BY MONOTONICITY" } else { "NO bound by monotonicity" }, c2, tb.dim[c2],
                lb[c], tb.rr[c], tb.tab[c], dt, self.t0.elapsed().as_secs_f64()
            ),
            None => println!(
                "step {} {}: class {} (dimension {}): R {}, {} rows: {}: bound {} (RR {}, table {}); stage {}, group {} of {} checked; {} ({:.1} s, {:.0} s in all)",
                k, s.name, c, tb.dim[c], s.r, s.nrows, if ok { "RAISED" } else { "NOT raised" }, lb[c], tb.rr[c], tb.tab[c],
                rep.stage, rep.n_ok, rep.ng, counts(rep), dt, self.t0.elapsed().as_secs_f64()
            ),
        }
        if ok {
            let v: Vec<String> = lb.iter().map(|x| x.to_string()).collect();
            self.write(&format!("step {} {} lb {}", k, s.name, v.join(",")));
        }
    }

    fn check(&self, what: u8, j: usize, ok: bool) {
        let dt = self.lap();
        let name = match what {
            0 => "the group: 56,448 symmetries of <3,3,3>, each with a one-to-one map on the first factors".to_string(),
            1 => format!("closure class number {} of the list", j),
            2 => "the 511 points: each has the bound 21".to_string(),
            3 => "the rows of the kept table: each has its capacity".to_string(),
            4 => "the cover: the boxes hold every open type".to_string(),
            _ => "the class table (Ladder::new)".to_string(),
        };
        println!("check: {}: {} ({:.1} s)", name, if ok { "PASSED" } else { "FAILED" }, dt);
    }

    fn boxed(&self, j: usize, ok: bool, rep: &IpReport) {
        let dt = self.lap();
        let (r1, r2, r3) = self.boxes[j];
        println!(
            "box {} ({}, {}, {}): {}; stage {}, group of the model {} of {} checked; {} ({:.1} s, {:.0} s in all)",
            j, r1, r2, r3, if ok { "PROVED" } else { "NOT proved" }, rep.stage, rep.n_ok, rep.ng, counts(rep), dt,
            self.t0.elapsed().as_secs_f64()
        );
        if ok {
            self.write(&format!("box {} {},{},{} PROVED {}", j, r1, r2, r3, counts(rep)));
        }
    }
}

// FNV-1a, 64 bits
fn fnv(parts: &[&str]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for p in parts {
        for b in p.bytes().chain(std::iter::once(0u8)) {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
    }
    h
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut threads = 1usize;
    let mut record: Option<String> = None;
    let mut start_table = false;
    let mut round_robin = false;
    let mut prepare_only = false;
    let mut heavy_path: Option<String> = None;
    let mut pos: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("bad --threads");
            }
            "--record" => {
                i += 1;
                record = Some(args[i].clone());
            }
            "--start" => {
                i += 1;
                assert!(args[i] == "table", "--start takes: table");
                start_table = true;
            }
            "--round-robin" => round_robin = true,
            "--prepare-only" => prepare_only = true,
            "--heavy" => {
                i += 1;
                heavy_path = Some(args[i].clone());
            }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 4 {
        eprintln!("usage: rank_v ROOT WITDIR STEPS BOXES [--threads N] [--record FILE] [--start table] [--round-robin] [--prepare-only] [--heavy FILE|none]");
        std::process::exit(2);
    }
    let (root, witdir) = (pos[0].clone(), pos[1].clone());
    let heavy_file = heavy_path.unwrap_or_else(|| format!("{}/verus_ckern/runs/r6/heavy_jobs.txt", root));
    let heavy_of: HashMap<usize, HashSet<Vec<u16>>> = if heavy_file == "none" { HashMap::new() } else { read_heavy(&heavy_file) };
    println!(
        "rank_v: the long jobs of the route: {} jobs of {} classes (file {})",
        heavy_of.values().map(|s| s.len()).sum::<usize>(),
        heavy_of.len(),
        std::path::Path::new(&heavy_file).file_name().map(|f| f.to_string_lossy().to_string()).unwrap_or_default()
    );
    let nt = threads.max(1);
    let t0 = Instant::now();
    let table_path = format!("{}/classes/class_table.tsv", root);
    let table_text = fs::read_to_string(&table_path).expect("cannot read the class table");
    let table = read_table(&table_path);
    let steps_text = fs::read_to_string(&pos[2]).expect("cannot read the steps").trim().to_string();
    let steps_all: Vec<String> = steps_text.split(',').filter(|s| !s.is_empty()).map(|s| s.to_string()).collect();
    let boxes_text = pos[3].clone();
    let triples: Vec<(u8, u8, u8)> = boxes_text
        .split(';')
        .filter(|s| !s.is_empty())
        .map(|s| {
            let v: Vec<u8> = s.split(',').map(|t| t.trim().parse().expect("a box is r1,r2,r3")).collect();
            assert!(v.len() == 3, "a box is r1,r2,r3");
            (v[0], v[1], v[2])
        })
        .collect();
    let start_name = if start_table { "table" } else { "rr" };
    let fp = fnv(&[&steps_text, &boxes_text, &table_text, start_name]);
    let header = format!("# rank_v record 1: inputs {:016x} (the steps, the boxes, the class table and the start {})", fp, start_name);
    // the record of earlier processes
    let mut done = 0usize;
    let mut last_lb: Option<Vec<u8>> = None;
    let mut claimed: HashSet<usize> = HashSet::new();
    let mut kept_lines: Vec<String> = Vec::new();
    if let Some(rf) = &record {
        if let Ok(txt) = fs::read_to_string(rf) {
            let mut lines = txt.lines();
            let h = lines.next().unwrap_or("");
            if h != header {
                eprintln!("the record {} is of other inputs:\n  {}\n  this run: {}", rf, h, header);
                std::process::exit(2);
            }
            kept_lines.push(h.to_string());
            for line in lines {
                let a: Vec<&str> = line.split_whitespace().collect();
                if line.starts_with('#') {
                    kept_lines.push(line.to_string());
                    continue;
                }
                let good = match a.first() {
                    Some(&"step") if a.len() == 5 && a[3] == "lb" => {
                        let k: Option<usize> = a[1].parse().ok();
                        let lb: Vec<u8> = a[4].split(',').filter_map(|x| x.parse().ok()).collect();
                        if k == Some(done) && done < steps_all.len() && a[2] == steps_all[done] && lb.len() == 496 {
                            done += 1;
                            last_lb = Some(lb);
                            true
                        } else {
                            false
                        }
                    }
                    Some(&"box") if a.len() >= 4 && a[3] == "PROVED" => {
                        let j: Option<usize> = a[1].parse().ok();
                        match j {
                            Some(j) if j < triples.len() && a[2] == format!("{},{},{}", triples[j].0, triples[j].1, triples[j].2) => {
                                claimed.insert(j);
                                true
                            }
                            _ => false,
                        }
                    }
                    _ => false,
                };
                if !good {
                    // a line that an earlier process did not end (a stop while it wrote) ends the record
                    println!("record: the line \"{}\" is not a whole line of these inputs; the record ends before it", line);
                    break;
                }
                kept_lines.push(line.to_string());
            }
        }
    }
    let file = match &record {
        Some(rf) => {
            if kept_lines.is_empty() {
                kept_lines.push(header.clone());
            }
            kept_lines.push(format!(
                "# a process starts: {} steps of {} and {} boxes of {} from the record",
                done,
                steps_all.len(),
                claimed.len(),
                triples.len()
            ));
            let tmp = format!("{}.tmp", rf);
            fs::write(&tmp, kept_lines.join("\n") + "\n").expect("cannot write the record");
            fs::rename(&tmp, rf).expect("cannot write the record");
            Some(fs::OpenOptions::new().append(true).open(rf).expect("cannot open the record"))
        }
        None => None,
    };
    let rr = table.rr.clone();
    let start: Vec<u8> = match &last_lb {
        Some(lb) => lb.clone(),
        None => {
            if start_table {
                table.tab.clone()
            } else {
                table.rr.clone()
            }
        }
    };
    println!(
        "rank_v: {} steps of the ladder ({} from the record), {} boxes ({} from the record); the ladder starts from {}",
        steps_all.len(),
        done,
        triples.len(),
        claimed.len(),
        if last_lb.is_some() {
            "the bounds of the last step of the record (a claim of the record)"
        } else if start_table {
            "the bounds of Tomar's table (a test: a claim)"
        } else {
            "the bounds of Rudich and Rousseau"
        }
    );
    let inv = inverses();
    // the steps after those of the record
    let mut mono: HashMap<usize, Vec<i64>> = HashMap::new();
    for line in fs::read_to_string(format!("{}/mono.wit", witdir)).expect("cannot read mono.wit").lines() {
        let a: Vec<i64> = parse_ints(line);
        mono.insert(a[0] as usize, a[1..].to_vec());
    }
    let mut steps: Vec<Step> = Vec::new();
    let mut infos: Vec<StepInfo> = Vec::new();
    for name in steps_all[done..].iter() {
        let c: usize = name[1..].parse().expect("a step is cN or mN");
        if name.starts_with('m') {
            let w = mono.get(&c).unwrap_or_else(|| panic!("class {}: no line in mono.wit", c));
            let c2 = w[0] as usize;
            steps.push(Step::Mono(c, c2, sym_of(&inv, w[1] == 1, w[2] as u16, w[3] as u16)));
            infos.push(StepInfo { name: name.clone(), c, c2: Some(c2), r: 0, nrows: 0 });
            continue;
        }
        assert!(name.starts_with('c'), "a step is cN or mN");
        let t1 = Instant::now();
        let sp = ip_spec(&root, &witdir, c);
        let (ip, vecs): (IpFile, Vec<u32>) = read_ip(&sp.ipns);
        let order = label_order(&ip, &sp.order_file, &sp.orbit);
        let (rowc, roww) = read_wit(&sp.wit, &inv);
        let built = build(&ip, &order).unwrap_or_else(|| panic!("class {}: the verified build refused the IP", c));
        let wits = group_witnesses(&ip, &vecs, &sp.e, &built.md, &built.lay);
        let on_threads = nt >= 2 && sp.split > 0 && sp.split < built.md.r;
        // the long jobs of the route, found by their elements in the job list of the verified search, which the
        // verified call makes in the same way (ip_threads.rs: IpLeaf::splitter, run_split, refine)
        let (heavy, hnote) = match heavy_of.get(&c) {
            Some(hs) if on_threads => {
                let mut tl = IpLeaf::splitter(&built.md, &built.lay.elab, &vecs, sp.split);
                let _ = run_split(&built.md, &mut tl);
                let flags: Vec<bool> = tl.jobs.iter().map(|j| hs.contains(j)).collect();
                let found = flags.iter().filter(|&&h| h).count();
                let (refined, _) = refine(&built.md, &tl.jobs, &flags, sp.split + 4, &built.lay.elab, &vecs);
                if found < hs.len() {
                    println!("WARNING {}: {} of the {} long jobs of the route are not in the job list", name, hs.len() - found, hs.len());
                }
                let note = format!(
                    "{} long jobs of the route, {} found among its {} jobs, {} jobs after their split",
                    hs.len(),
                    found,
                    tl.jobs.len(),
                    refined.len()
                );
                (flags, note)
            }
            _ => (Vec::new(), "no job split again".to_string()),
        };
        println!(
            "prepared {}: R {}, {} labels, {} rows, {} elements of the model, {} group elements ({} with witnesses), split {}, {} ({:.1} s)",
            name,
            ip.r,
            ip.nl,
            ip.rows.len(),
            built.md.nx,
            built.md.ng,
            wits.iter().filter(|w| w.is_some()).count(),
            sp.split,
            hnote,
            t1.elapsed().as_secs_f64()
        );
        infos.push(StepInfo { name: name.clone(), c, c2: None, r: ip.r, nrows: ip.rows.len() });
        drop(built);
        steps.push(Step::Raise(RaiseIn {
            c,
            ip,
            order,
            vecs,
            e: sp.e,
            rowc,
            roww,
            maxnodes: 1_000_000,
            wits,
            split: sp.split,
            heavy,
            split2: sp.split + 4,
            hardmax: 2_000_000_000,
        }));
    }
    // the group, the closure classes, the points
    let (syms, gidx) = group_syms(&inv);
    let gof = |a: &[i64]| -> usize { *gidx.get(&(a[1] == 1, a[2] as u16, a[3] as u16)).expect("a group element outside the group") };
    let mut closures: Vec<ClosureIn> = Vec::new();
    let ctxt = fs::read_to_string(format!("{}/closure.wit", witdir)).expect("cannot read closure.wit");
    let mut it = ctxt.lines();
    while let Some(head) = it.next() {
        let h: Vec<&str> = head.split_whitespace().collect();
        assert!(h.len() == 4 && h[0] == "K", "a block of closure.wit starts with: K class capacity n");
        let (c, k, n): (usize, u8, usize) = (h[1].parse().unwrap(), h[2].parse().unwrap(), h[3].parse().unwrap());
        let mut subs: Vec<Vec<u16>> = Vec::new();
        let mut subc: Vec<usize> = Vec::new();
        let mut subg: Vec<usize> = Vec::new();
        for _ in 0..n {
            let a: Vec<i64> = parse_ints(it.next().expect("a short block in closure.wit"));
            subc.push(a[0] as usize);
            subg.push(gof(&a));
            subs.push(a[5..].iter().map(|&x| x as u16).collect());
        }
        closures.push(ClosureIn { c, k, subs, subc, subg });
    }
    let mut pc: Vec<usize> = vec![0; 512];
    let mut pg: Vec<usize> = vec![0; 512];
    for (v, line) in fs::read_to_string(format!("{}/points.wit", witdir)).expect("cannot read points.wit").lines().enumerate() {
        let a: Vec<i64> = parse_ints(line);
        pc[v + 1] = a[0] as usize;
        pg[v + 1] = gof(&a);
    }
    // the kept table and its witnesses
    let t2 = Instant::now();
    let data = fs::read_to_string(format!("{}/inputs/tables/kept_C3eDc4d.txt", root)).expect("cannot read the kept table");
    let mut rows: Vec<Vec<u16>> = Vec::new();
    let mut caps: Vec<u8> = Vec::new();
    for line in data.lines() {
        let v: Vec<u32> = parse_ints(line);
        if v.len() < 3 {
            continue;
        }
        caps.push(v[1] as u8);
        rows.push(v[2..].iter().map(|&x| x as u16).collect());
    }
    drop(data);
    let mut rc: Vec<u16> = Vec::with_capacity(rows.len());
    let mut rg: Vec<u32> = Vec::with_capacity(rows.len());
    for line in fs::read_to_string(format!("{}/kept.wit", witdir)).expect("cannot read kept.wit").lines() {
        let a: Vec<i64> = parse_ints(line);
        rc.push(a[0] as u16);
        rg.push(gof(&a) as u32);
    }
    println!("prepared the kept table: {} rows with their witnesses ({:.1} s)", rows.len(), t2.elapsed().as_secs_f64());
    // the boxes: the order of the labels, and the symmetry of each group element of the model (as main_v)
    let trows = mm3_rows();
    let (syms_d, _) = group_syms(&inv);
    let st_d = SymTab::new(&trows, syms_d).expect("a group element failed the verified check of a symmetry");
    let mut order: Vec<usize> = Vec::with_capacity(511);
    for r in [3usize, 2, 1] {
        for x in 1..512u16 {
            if rank3(x) == r {
                order.push(x as usize - 1);
            }
        }
    }
    let mut boxes: Vec<BoxIn> = Vec::new();
    for (j, &(r1, r2, r3)) in triples.iter().enumerate() {
        let gp: Vec<usize> = if claimed.contains(&j) {
            Vec::new()
        } else {
            let t3 = Instant::now();
            let (ip, _vecs, _sel) = ip0_make(&rows, &caps, &st_d, r1, r2, r3).expect("the verified construction of a box refused the kept table");
            let b = build(&ip, &order).expect("the verified build refused a box");
            let nx = b.md.nx;
            let mut lifts: HashMap<Vec<u16>, usize> = HashMap::new();
            for (p, perm) in ip.perms.iter().enumerate() {
                let lift: Vec<u16> = (0..nx)
                    .map(|x| {
                        let l = b.lay.elab[x] as usize;
                        (b.lay.fst[perm[l] as usize] + (x - b.lay.fst[l])) as u16
                    })
                    .collect();
                lifts.entry(lift).or_insert(p);
            }
            let gp: Vec<usize> = (0..b.md.ng).map(|g| *lifts.get(&b.md.gperm[g * nx..(g + 1) * nx]).expect("a group element of the model is no lift")).collect();
            println!("prepared box {} ({}, {}, {}): {} elements of the model, {} group elements ({:.1} s)", j, r1, r2, r3, nx, b.md.ng, t3.elapsed().as_secs_f64());
            gp
        };
        let split = if (r1, r2, r3) == (13, 22, 22) { 5 } else { 7 };
        boxes.push(BoxIn {
            r1,
            r2,
            r3,
            order: order.clone(),
            gp,
            maxnodes: 1_000_000,
            split,
            heavy: Vec::new(),
            split2: split + 4,
            hardmax: 2_000_000_000,
            claimed: claimed.contains(&j),
        });
    }
    drop(st_d);
    println!("prepared in {:.1} s", t0.elapsed().as_secs_f64());
    if prepare_only {
        std::process::exit(0);
    }
    let rec = Rec {
        file: RefCell::new(file),
        steps: infos,
        offset: done,
        boxes: triples.clone(),
        table,
        t: RefCell::new(Instant::now()),
        t0: Instant::now(),
    };
    let (ok, no_claim) = rank_prove(
        rec.table.reps.clone(),
        rr,
        start,
        steps,
        syms,
        closures,
        pc,
        pg,
        rows,
        caps,
        rc,
        rg,
        boxes,
        true,
        nt,
        round_robin,
        &rec,
    );
    println!(
        "rank_v: {} ({:.1} s in the call, {:.1} s in all)",
        if ok && no_claim {
            "PROVED: with the premise RR (every class has the bound of Rudich and Rousseau) and the premise on the types (no decomposition into 22 terms has a type that Tomar's Corollary 4.6 excludes), <3,3,3> has no decomposition with 22 terms or fewer"
        } else if ok {
            "PROVED WITH A CHECKPOINT: with the premise RR, the premise on the types and the claims of the record (or the bounds of Tomar's table in a test), <3,3,3> has no decomposition with 22 terms or fewer"
        } else {
            "NOT proved"
        },
        rec.t0.elapsed().as_secs_f64(),
        t0.elapsed().as_secs_f64()
    );
    std::process::exit(if ok { 0 } else { 1 });
}
