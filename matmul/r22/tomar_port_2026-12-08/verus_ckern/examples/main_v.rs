// main_v: the search at rank 22 as an IP of the zero subspace (src/main_search.rs, stage R5 of PLAN_reduction.md).
// This driver is not verified: it reads the kept table, makes the symmetries of <3,3,3> and the order of the
// labels, finds for each group element of the model its symmetry, calls the verified functions and prints.
//
//   main_v box ROOT R1 R2 R3 [--threads N] [--split D] [--split2 D2] [--maxnodes N] [--hardmax N] [--round-robin]
//       The theorem of a box (box_prove): no decomposition of <3,3,3> into 22 terms with distinct first factors
//       that respect the capacities of the kept table has at most R1, R2 and R3 first factors of rank one, two
//       and three.  The labels go in the order of the route's search: rank three, two, one, and by the number.
//       With --ck FILE [--flush SECONDS] the box is proved job by job (src/box_run.rs), and FILE is its checkpoint:
//       the driver writes the refuted jobs to it (every 60 s, or SECONDS), a process that finds the file starts
//       from it, and FILE.progress has the state of the run.  A box proved in one process has the same theorem
//       as without --ck.  A box that took jobs from the checkpoint is PROVED WITH A CHECKPOINT: its proof rests
//       also on the file, which is the record of the earlier processes of the box.
//   main_v cover BOXES [--no-types]
//       The verified cover_check: do the boxes "r1,r2,r3;r1,r2,r3;..." hold every type of 22 matrices?  Without
//       --no-types, a type with 14 or more matrices of rank one that Tomar's Corollary 4.6 excludes is left out.
//
// ROOT is the folder of the port (the folder above verus_ckern).  Build with the feature `wide`, which gives the
// verified search sets of 512 elements:
//   cargo build --release --features wide --example main_v
use ckern_verified::box_run::{BoxShared, BoxWorker};
use ckern_verified::ip_build::build;
use ckern_verified::ip_threads::ThreadStats;
use ckern_verified::ladder::{SymTab, SymW};
use ckern_verified::main_search::{box_prove, cover_check, ip0_make};
use ckern_verified::raise::mm3_rows;
use std::collections::HashMap;
use std::env;
use std::fs;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

#[allow(dead_code)]
mod common;
use common::{mmul, mtr, parse_ints};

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

// the inverse of every invertible 3x3 matrix (as examples/ladder_v.rs)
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

// The group element a -> P a Q (tr false) or a -> P a^T Q as a symmetry of <3,3,3> (as examples/ladder_v.rs):
// X -> A X B^-1, Y -> B Y, Z -> Z A^-1 with A = P and B = Q^-1, or with the transpose X -> A X^T B^-1, the second
// factor B Z^T from the third and the third Y^T A^-1 from the second.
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

// ---------------------------------------------------------------- a box job by job, with a checkpoint

// the CPU time of this process (user and system), in seconds
#[repr(C)]
struct TimeVal {
    tv_sec: i64,
    tv_usec: i32,
    _pad: i32,
}
#[repr(C)]
struct RUsage {
    ru_utime: TimeVal,
    ru_stime: TimeVal,
    rest: [i64; 14],
}
extern "C" {
    fn getrusage(who: i32, usage: *mut RUsage) -> i32;
}
fn cpu_seconds() -> f64 {
    let mut u = RUsage { ru_utime: TimeVal { tv_sec: 0, tv_usec: 0, _pad: 0 }, ru_stime: TimeVal { tv_sec: 0, tv_usec: 0, _pad: 0 }, rest: [0; 14] };
    let rc = unsafe { getrusage(0, &mut u) };
    if rc != 0 {
        return 0.0;
    }
    u.ru_utime.tv_sec as f64 + u.ru_utime.tv_usec as f64 * 1e-6 + u.ru_stime.tv_sec as f64 + u.ru_stime.tv_usec as f64 * 1e-6
}

// the counts of jobs, added up
#[derive(Clone, Copy, Default)]
struct Sums {
    nodes: u64,
    leaves: u64,
    unsat: u64,
    sat: u64,
    abort: u64,
    kn_nodes: u64,
    hard: u64,
    hash: u64,
}
impl Sums {
    fn add_st(&mut self, s: &ThreadStats) {
        self.nodes = self.nodes.wrapping_add(s.nodes);
        self.leaves = self.leaves.wrapping_add(s.leaves);
        self.unsat = self.unsat.wrapping_add(s.unsat);
        self.sat = self.sat.wrapping_add(s.sat);
        self.abort = self.abort.wrapping_add(s.abort);
        self.kn_nodes = self.kn_nodes.wrapping_add(s.kn_nodes);
        self.hard = self.hard.wrapping_add(s.hard);
        self.hash = self.hash.wrapping_add(s.hash);
    }
    fn add(&mut self, s: &Sums) {
        self.nodes = self.nodes.wrapping_add(s.nodes);
        self.leaves = self.leaves.wrapping_add(s.leaves);
        self.unsat = self.unsat.wrapping_add(s.unsat);
        self.sat = self.sat.wrapping_add(s.sat);
        self.abort = self.abort.wrapping_add(s.abort);
        self.kn_nodes = self.kn_nodes.wrapping_add(s.kn_nodes);
        self.hard = self.hard.wrapping_add(s.hard);
        self.hash = self.hash.wrapping_add(s.hash);
    }
    fn text(&self) -> String {
        format!("{} {} {} {} {} {} {} {:016x}", self.nodes, self.leaves, self.unsat, self.sat, self.abort, self.kn_nodes, self.hard, self.hash)
    }
    fn parse(v: &[&str]) -> Option<Sums> {
        if v.len() != 8 {
            return None;
        }
        Some(Sums {
            nodes: v[0].parse().ok()?,
            leaves: v[1].parse().ok()?,
            unsat: v[2].parse().ok()?,
            sat: v[3].parse().ok()?,
            abort: v[4].parse().ok()?,
            kn_nodes: v[5].parse().ok()?,
            hard: v[6].parse().ok()?,
            hash: u64::from_str_radix(v[7], 16).ok()?,
        })
    }
}

// The lines of a checkpoint.  The first line names the box, the options and the jobs.  Then:
//   P k start T ;                      process k of the box starts at the time T (seconds of the epoch)
//   J a-b c ... | 8 counts | cpu wall ;   these jobs are refuted: run returned true for each; their counts added
//                                         up; the CPU time and the time of the process when the line is written
// A line counts only when it ends with " ;": a process that stops while it writes leaves a line without it.
struct CkProc {
    start: String,
    jobs: Vec<usize>,
    sums: Sums,
    cpu: f64,
    wall: f64,
}

struct CkRead {
    done: Vec<bool>,
    sums: Sums,
    cpu: f64,
    wall: f64,
    procs: Vec<CkProc>,
}

impl CkRead {
    fn new(n: usize) -> CkRead {
        CkRead { done: vec![false; n], sums: Sums::default(), cpu: 0.0, wall: 0.0, procs: Vec::new() }
    }
    // the file in a short form: one line of jobs for each process, as runs of numbers
    fn text(&self, header: &str) -> String {
        let mut text = String::from(header);
        text.push('\n');
        for (k, p) in self.procs.iter().enumerate() {
            text.push_str(&format!("P {} start {} ;\n", k + 1, p.start));
            if !p.jobs.is_empty() {
                let mut js = p.jobs.clone();
                js.sort_unstable();
                text.push_str(&format!("J {} | {} | {:.1} {:.1} ;\n", ck_jobs(&js), p.sums.text(), p.cpu, p.wall));
            }
        }
        text
    }
}

fn ck_read(text: &str, header: &str, n: usize) -> Result<CkRead, String> {
    let mut it = text.split('\n');
    if it.next() != Some(header) {
        return Err("its first line is not that of this box, these options and these jobs".to_string());
    }
    let mut r = CkRead::new(n);
    for line in it {
        let Some(body) = line.strip_suffix(" ;") else {
            break;
        };
        if let Some(rest) = body.strip_prefix("P ") {
            let v: Vec<&str> = rest.split(' ').collect();
            if v.len() != 3 || v[1] != "start" || v[2].parse::<u64>().is_err() {
                break;
            }
            r.procs.push(CkProc { start: v[2].to_string(), jobs: Vec::new(), sums: Sums::default(), cpu: 0.0, wall: 0.0 });
        } else if let Some(rest) = body.strip_prefix("J ") {
            if r.procs.is_empty() {
                break;
            }
            let parts: Vec<&str> = rest.split(" | ").collect();
            if parts.len() != 3 {
                break;
            }
            let mut js: Vec<usize> = Vec::new();
            let mut good = true;
            for w in parts[0].split(' ') {
                let (a, b) = match w.split_once('-') {
                    Some((a, b)) => (a.parse::<usize>(), b.parse::<usize>()),
                    None => (w.parse::<usize>(), w.parse::<usize>()),
                };
                match (a, b) {
                    (Ok(a), Ok(b)) if a <= b && b < n => js.extend(a..=b),
                    _ => {
                        good = false;
                        break;
                    }
                }
            }
            let cnt: Vec<&str> = parts[1].split(' ').collect();
            let tm: Vec<&str> = parts[2].split(' ').collect();
            let (Some(s), true) = (Sums::parse(&cnt), good && tm.len() == 2) else {
                break;
            };
            let (Ok(c), Ok(w)) = (tm[0].parse::<f64>(), tm[1].parse::<f64>()) else {
                break;
            };
            if js.iter().any(|&j| r.done[j]) {
                return Err("a job is in two lines".to_string());
            }
            for &j in js.iter() {
                r.done[j] = true;
            }
            r.sums.add(&s);
            let p = r.procs.last_mut().unwrap();
            p.jobs.extend(js);
            p.sums.add(&s);
            p.cpu = c;
            p.wall = w;
        } else {
            break;
        }
    }
    for p in r.procs.iter() {
        r.cpu += p.cpu;
        r.wall += p.wall;
    }
    Ok(r)
}

// the jobs of a line: runs of numbers as a-b
fn ck_jobs(js: &[usize]) -> String {
    let mut out = String::new();
    let mut i = 0;
    while i < js.len() {
        let mut k = i;
        while k + 1 < js.len() && js[k + 1] == js[k] + 1 {
            k += 1;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        if k > i {
            out.push_str(&format!("{}-{}", js[i], js[k]));
        } else {
            out.push_str(&format!("{}", js[i]));
        }
        i = k + 1;
    }
    out
}

struct CkState {
    file: fs::File,
    sums: Sums,
    ndone: usize,
    last_progress: Instant,
    // the longest job of this process so far: its seconds on its thread, and its number
    long_s: f64,
    long_j: usize,
}

#[allow(clippy::too_many_arguments)]
fn run_ck(
    trows: &Vec<u16>,
    st: &SymTab,
    rows: &Vec<Vec<u16>>,
    caps: &Vec<u8>,
    bx: (u8, u8, u8),
    order: &Vec<usize>,
    gp: &Vec<usize>,
    maxnodes: u64,
    split: usize,
    split2: usize,
    threads: usize,
    hardmax: u64,
    ck: &str,
    flush_secs: f64,
) -> ! {
    let (r1, r2, r3) = bx;
    let heavy: Vec<bool> = Vec::new();
    let t3 = Instant::now();
    let (c, rep) = BoxShared::new(trows, st, rows, caps, r1, r2, r3, order, gp, maxnodes, split, &heavy, split2, hardmax);
    let Some(mut c) = c else {
        match rep.stage {
            0 => println!("box: the verified construction or build refused the IP"),
            1 => println!("box: the verified leaf setup refused the IP"),
            2 => println!(
                "box: the target or a value is not that of the zero subspace, or a group element failed its check: {} of {} passed",
                rep.n_ok, rep.ng
            ),
            _ => println!("box: the depth {} of the jobs is not between 1 and {}", split, rep.r.saturating_sub(1)),
        }
        std::process::exit(2);
    };
    println!("group of the model: {} elements, {} passed the verified check with witnesses for the 514 selected rows", rep.ng, rep.n_ok);
    let n = c.njobs();
    // A process takes jobs from a checkpoint only when the box, the options, and the check value of its model and
    // jobs are those of the file.
    let header = format!(
        "main_v checkpoint 1: box {} {} {} split {} split2 {} maxnodes {} hardmax {} elements {} rows {} group {} jobs {} check {:016x}",
        r1, r2, r3, split, split2, maxnodes, hardmax, rep.nx, rep.nrows, rep.ng, n, c.model_check()
    );
    let progress = format!("{}.progress", ck);
    // the checkpoint of earlier processes of this box
    let mut old = CkRead::new(n);
    if let Ok(text) = fs::read_to_string(ck) {
        match ck_read(&text, &header, n) {
            Ok(r) => old = r,
            Err(why) => {
                let aside = format!("{}.other", ck);
                fs::rename(ck, &aside).expect("cannot move the checkpoint");
                println!("checkpoint: the file is left out ({}); it is now {}", why, aside.rsplit('/').next().unwrap_or(&aside));
            }
        }
    }
    let nck = old.done.iter().filter(|&&d| d).count();
    for j in 0..n {
        if old.done[j] {
            assert!(c.mark(j));
        }
    }
    // the file again in its short form, with the lines that count, and the line of this process
    let mut text = old.text(&header);
    let started = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
    let nprocs = old.procs.len();
    text.push_str(&format!("P {} start {} ;\n", nprocs + 1, started));
    let tmp = format!("{}.tmp", ck);
    fs::write(&tmp, &text).expect("cannot write the checkpoint");
    fs::rename(&tmp, ck).expect("cannot write the checkpoint");
    let file = fs::OpenOptions::new().append(true).open(ck).expect("cannot open the checkpoint");
    println!(
        "job by job with a checkpoint: {} jobs; {} come from the record of {} earlier processes of this box",
        n, nck, nprocs
    );
    let top_nodes = c.top_nodes();
    let sh = Arc::new(c);
    let next = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let fail_job = AtomicUsize::new(usize::MAX);
    let state = Mutex::new(CkState { file, sums: Sums::default(), ndone: 0, last_progress: Instant::now(), long_s: 0.0, long_j: 0 });
    let done0 = &old.done;
    let old_sums = old.sums;
    let (old_cpu, old_procs) = (old.cpu, nprocs);
    // a thread hands its refuted jobs to the checkpoint
    let flush = |buf: &mut Vec<usize>, bs: &mut Sums, long: (f64, usize)| {
        if buf.is_empty() {
            return;
        }
        let mut g = state.lock().unwrap();
        if long.0 > g.long_s {
            g.long_s = long.0;
            g.long_j = long.1;
        }
        let line = format!("J {} | {} | {:.1} {:.1} ;\n", ck_jobs(buf), bs.text(), cpu_seconds(), t3.elapsed().as_secs_f64());
        g.file.write_all(line.as_bytes()).expect("cannot write the checkpoint");
        g.sums.add(bs);
        g.ndone += buf.len();
        buf.clear();
        *bs = Sums::default();
        if g.last_progress.elapsed().as_secs_f64() >= 10.0 {
            g.last_progress = Instant::now();
            let mut all = old_sums;
            all.add(&g.sums);
            let _ = fs::write(
                &progress,
                format!(
                    "{} of {} jobs refuted ({} from the checkpoint of {} earlier processes); leaves {} nodes {}; this process: {:.0} s, CPU {:.0} s, its longest job {:.0} s; earlier processes: CPU {:.0} s\n",
                    nck + g.ndone,
                    n,
                    nck,
                    old_procs,
                    all.leaves,
                    all.nodes,
                    t3.elapsed().as_secs_f64(),
                    cpu_seconds(),
                    g.long_s,
                    old_cpu
                ),
            );
        }
    };
    std::thread::scope(|sc| {
        for _t in 0..threads {
            sc.spawn(|| {
                let Some(mut w) = BoxWorker::new(sh.clone()) else {
                    failed.store(true, Ordering::SeqCst);
                    return;
                };
                let mut buf: Vec<usize> = Vec::new();
                let mut bs = Sums::default();
                let mut last = Instant::now();
                let mut long: (f64, usize) = (0.0, 0);
                loop {
                    if failed.load(Ordering::SeqCst) {
                        break;
                    }
                    let j = next.fetch_add(1, Ordering::SeqCst);
                    if j >= n {
                        break;
                    }
                    if done0[j] {
                        continue;
                    }
                    let tj = Instant::now();
                    let (ok, stj) = w.run(j);
                    let dt = tj.elapsed().as_secs_f64();
                    if dt > long.0 {
                        long = (dt, j);
                    }
                    if !ok {
                        fail_job.store(j, Ordering::SeqCst);
                        failed.store(true, Ordering::SeqCst);
                        break;
                    }
                    buf.push(j);
                    bs.add_st(&stj);
                    if w.is_dead() {
                        // the worker refuted hard leaves with the larger node limit: a new one goes on
                        match BoxWorker::new(sh.clone()) {
                            Some(w2) => w = w2,
                            None => {
                                failed.store(true, Ordering::SeqCst);
                                break;
                            }
                        }
                    }
                    if last.elapsed().as_secs_f64() >= flush_secs || buf.len() >= 4096 {
                        flush(&mut buf, &mut bs, long);
                        last = Instant::now();
                    }
                }
                flush(&mut buf, &mut bs, long);
            });
        }
    });
    let g = state.into_inner().unwrap();
    let _ = g.file.sync_all();
    let mut all = old_sums;
    all.add(&g.sums);
    let t_all = t3.elapsed().as_secs_f64();
    if failed.load(Ordering::SeqCst) {
        let j = fail_job.load(Ordering::SeqCst);
        if j == usize::MAX {
            println!("box ({}, {}, {}): NOT proved: a worker could not be made ({:.1} s)", r1, r2, r3, t_all);
        } else {
            println!("box ({}, {}, {}): NOT proved: job {} is not refuted (a scheme, or over the node limit {}) ({:.1} s)", r1, r2, r3, j, hardmax, t_all);
        }
        std::process::exit(1);
    }
    let (ok, nmark) = sh.finish();
    println!(
        "jobs of this process: {}; the longest took {:.0} s on its thread (job {}); CPU time of this process {:.0} s",
        g.ndone,
        g.long_s,
        g.long_j,
        cpu_seconds()
    );
    println!(
        "verified search on {} threads (split {}, {} jobs): nodes {} leaves {} check value {:016x}; {} refuted, {} SATISFIABLE, {} over the node limit; {} kernel nodes; hard lists of {} refuted with the node limit {}",
        threads,
        split,
        n,
        top_nodes.wrapping_add(all.nodes).wrapping_sub(n as u64),
        all.leaves,
        all.hash,
        all.unsat,
        all.sat,
        all.abort,
        all.kn_nodes,
        all.hard,
        hardmax
    );
    let what = "with the capacities of the kept table, no decomposition of <3,3,3> into 22 terms with distinct first factors has at most these numbers of first factors of rank one, two and three";
    if ok && nmark == 0 {
        println!("box ({}, {}, {}): PROVED: {} ({:.1} s)", r1, r2, r3, what, t_all);
        let _ = fs::remove_file(ck);
    } else if ok {
        println!(
            "box ({}, {}, {}): PROVED WITH A CHECKPOINT: {} of {} jobs rest on the record of {} earlier processes of this box (CPU {:.0} s); with them, {} ({:.1} s)",
            r1, r2, r3, nmark, n, old_procs, old_cpu, what, t_all
        );
        // the checkpoint in its short form stays: it is the record that this proof rests on
        if let Ok(text) = fs::read_to_string(ck) {
            if let Ok(r) = ck_read(&text, &header, n) {
                let tmp = format!("{}.tmp", ck);
                if fs::write(&tmp, r.text(&header)).is_ok() {
                    let _ = fs::rename(&tmp, ck);
                }
            }
        }
    } else {
        println!("box ({}, {}, {}): NOT proved: a job has no flag ({:.1} s)", r1, r2, r3, t_all);
    }
    let _ = fs::remove_file(&progress);
    std::process::exit(if ok { 0 } else { 1 });
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut threads = 1usize;
    let mut split = 5usize;
    let mut split2 = 0usize;
    let mut maxnodes = 1_000_000u64;
    let mut hardmax = 2_000_000_000u64;
    let mut round_robin = false;
    let mut types = true;
    let mut ck_path: Option<String> = None;
    let mut flush_secs = 60.0f64;
    let mut pos: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("bad --threads");
            }
            "--split" => {
                i += 1;
                split = args[i].parse().expect("bad --split");
            }
            "--split2" => {
                i += 1;
                split2 = args[i].parse().expect("bad --split2");
            }
            "--maxnodes" => {
                i += 1;
                maxnodes = args[i].parse().expect("bad --maxnodes");
            }
            "--hardmax" => {
                i += 1;
                hardmax = args[i].parse().expect("bad --hardmax");
            }
            "--ck" => {
                i += 1;
                ck_path = Some(args[i].clone());
            }
            "--flush" => {
                i += 1;
                flush_secs = args[i].parse().expect("bad --flush");
            }
            "--round-robin" => round_robin = true,
            "--no-types" => types = false,
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() == 2 && pos[0] == "cover" {
        let boxes: Vec<(u8, u8, u8)> = pos[1]
            .split(';')
            .filter(|s| !s.is_empty())
            .map(|s| {
                let v: Vec<u8> = s.split(',').map(|t| t.trim().parse().expect("a box is r1,r2,r3")).collect();
                assert!(v.len() == 3, "a box is r1,r2,r3");
                (v[0], v[1], v[2])
            })
            .collect();
        let ok = cover_check(&boxes, types);
        println!(
            "cover: {} boxes {:?}{}: {}",
            boxes.len(),
            boxes,
            if types { ", without the types that Tomar's Corollary 4.6 excludes" } else { ", every type" },
            if ok { "HOLD every open type of 22 matrices" } else { "do NOT hold every open type" }
        );
        std::process::exit(if ok { 0 } else { 1 });
    }
    if pos.len() != 5 || pos[0] != "box" {
        eprintln!("usage: main_v box ROOT R1 R2 R3 [--threads N] [--split D] [--split2 D2] [--maxnodes N] [--hardmax N] [--round-robin] [--ck FILE [--flush SECONDS]] | main_v cover BOXES [--no-types]");
        std::process::exit(2);
    }
    let root = pos[1].clone();
    let (r1, r2, r3): (u8, u8, u8) = (pos[2].parse().expect("R1"), pos[3].parse().expect("R2"), pos[4].parse().expect("R3"));
    if split2 == 0 {
        split2 = split + 4;
    }
    let trows = mm3_rows();
    // the group: a -> P a Q and a -> P a^T Q for the 168 x 168 pairs of invertible matrices
    let t0 = Instant::now();
    let inv = inverses();
    let gl: Vec<u16> = (0..512u16).filter(|&a| inv[a as usize] != 0).collect();
    let mut syms: Vec<SymW> = Vec::with_capacity(2 * gl.len() * gl.len());
    for tr in [false, true] {
        for &p in gl.iter() {
            for &q in gl.iter() {
                syms.push(sym_of(&inv, tr, p, q));
            }
        }
    }
    let ng = syms.len();
    let Some(st) = SymTab::new(&trows, syms) else {
        println!("box: a group element failed the verified check of a symmetry of <3,3,3>");
        std::process::exit(1);
    };
    println!("group: {} elements, each a symmetry of <3,3,3> with a one-to-one map on the first factors ({:.1} s)", ng, t0.elapsed().as_secs_f64());
    // the kept table
    let t1 = Instant::now();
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
    println!("kept table: {} rows ({:.1} s to read)", rows.len(), t1.elapsed().as_secs_f64());
    // the order of the labels: rank three, two, one, and by the number (label l is the matrix l + 1)
    let mut order: Vec<usize> = Vec::with_capacity(511);
    for r in [3usize, 2, 1] {
        for x in 1..512u16 {
            if rank3(x) == r {
                order.push(x as usize - 1);
            }
        }
    }
    // for each group element of the model: the symmetry whose lift it is (the first in the list)
    let t2 = Instant::now();
    let gp: Vec<usize> = {
        let Some((ip, _vecs, _sel)) = ip0_make(&rows, &caps, &st, r1, r2, r3) else {
            println!("box: the verified construction of the IP refused the kept table or the group");
            std::process::exit(1);
        };
        let Some(b) = build(&ip, &order) else {
            println!("box: the verified build refused the IP");
            std::process::exit(1);
        };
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
        println!(
            "model: {} elements, {} of {} rows can bind, {} group elements act (identity and repeats left out) ({:.1} s)",
            nx,
            b.md.rows.len(),
            ip.rows.len(),
            b.md.ng,
            t2.elapsed().as_secs_f64()
        );
        (0..b.md.ng).map(|g| *lifts.get(&b.md.gperm[g * nx..(g + 1) * nx]).expect("a group element of the model is no lift")).collect()
    };
    if let Some(ck) = ck_path {
        run_ck(&trows, &st, &rows, &caps, (r1, r2, r3), &order, &gp, maxnodes, split, split2, threads.max(1), hardmax, &ck, flush_secs);
    }
    // the theorem of the box
    let heavy: Vec<bool> = Vec::new();
    let t3 = Instant::now();
    let (ok, rep) = box_prove(&trows, &st, &rows, &caps, r1, r2, r3, &order, &gp, maxnodes, split, &heavy, split2, threads.max(1), round_robin, hardmax);
    let t_all = t3.elapsed().as_secs_f64();
    if rep.stage == 0 {
        println!("box: the verified construction or build refused the IP");
        std::process::exit(2);
    }
    if rep.stage == 1 {
        println!("box: the verified leaf setup refused the IP");
        std::process::exit(2);
    }
    if rep.stage == 2 {
        println!(
            "box: the target or a value is not that of the zero subspace, or a group element failed its check: {} of {} passed",
            rep.n_ok, rep.ng
        );
        std::process::exit(2);
    }
    println!("group of the model: {} elements, {} passed the verified check with witnesses for the 514 selected rows", rep.ng, rep.n_ok);
    let s = &rep.st;
    if rep.threaded {
        println!(
            "verified search on {} threads{} (split {}, {} jobs): nodes {} leaves {} check value {:016x}; {} refuted, {} SATISFIABLE, {} over the node limit; {} kernel nodes; hard lists of {} refuted with the node limit {}",
            threads,
            if round_robin { ", round robin" } else { "" },
            split,
            rep.njobs,
            s.nodes.wrapping_sub(rep.njobs as u64),
            s.leaves,
            s.hash,
            s.unsat,
            s.sat,
            s.abort,
            s.kn_nodes,
            s.hard,
            hardmax
        );
    } else {
        println!(
            "verified search on one thread: {} refuted, {} SATISFIABLE, {} over the node limit; {} kernel nodes; hard list of {} refuted with the node limit {}",
            s.unsat, s.sat, s.abort, s.kn_nodes, s.hard, hardmax
        );
    }
    println!(
        "box ({}, {}, {}): {} ({:.1} s)",
        r1,
        r2,
        r3,
        if ok {
            "PROVED: with the capacities of the kept table, no decomposition of <3,3,3> into 22 terms with distinct first factors has at most these numbers of first factors of rank one, two and three"
        } else {
            "NOT proved"
        },
        t_all
    );
    std::process::exit(if ok { 0 } else { 1 });
}
