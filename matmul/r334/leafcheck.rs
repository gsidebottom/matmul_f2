// leafcheck: the leaf checks of a plane raise, on a stream of leaves, while the search runs.
//
// A leaf of the profile search (lp/lineenum9vrf.cc) is a list of first factors; the raise holds when no leaf has a
// completion to a decomposition of T mod S.  leafcheck reads the leaves as the search writes them and gives every leaf
// the verdict of csolve --pairsym (the completion search of ccore.rs, with the same tree):
//   - the root node on the CPU: most leaves end there (a term without a candidate pair);
//   - with --gpu, the children of the root go to the GPU in batches (lcgpu.rs: the dead-node test, one node per GPU
//     thread); the children that are not dead, and everything below them, are searched on the CPU;
//   - without --gpu, the whole search of a leaf runs on the CPU.
// The stream may hold marker lines "#S <text>" (the search writes one when a job is done, after the job's leaves):
// leafcheck appends <text> to the state file only when every leaf before the marker has its verdict.  So a job is
// recorded as done only with all its leaves checked, and a stopped run resumes without a leaf file.
//
// usage: leafcheck TARGET [--raw SEEDED_TSV CLASS] [--in FILE] [--threads W] [--gpu] [--state FILE] [--sat FILE]
//                  [--stopfile FILE] [--timelimit S] [--maxnodes N] [--batch N] [--blockbytes N] [--alivemax N]
//                  [--nopairsym] [--gauge] [--levels 2|3] [--gpugauge]
//        leafcheck TARGET --gputest INSTANCES     (every child of every root: the GPU's answer against the CPU's)
//   TARGET: lines "x y z" (T mod S).  Leaves: lines "tag: v1 .. vR" (coset coordinates), or with --raw lines of
//   9-bit labels as the search writes them (sorted and converted as leafq.py does).  --in: a file (default: standard
//   input).  --sat FILE: the leaves with a completion, each with its checked B and C; --stopfile FILE: created when a
//   leaf has a completion (the DRAINFILE of the search).  --timelimit, --maxnodes: the limits of one leaf on the CPU.
//   --batch: the nodes a worker collects for one request to the GPU (default 65536).  --blockbytes: the size of the
//   blocks of the stream that the workers take (default 1 MB, or what has come when the block is 2 s old; a block is
//   judged by one worker).  --alivemax N: a leaf with more than N children of the root that are not dead has the rest
//   of them searched on the CPU alone (default: no such limit; 256 was the rule of the first version).  Prints the
//   counts at the end, and on the error output a line every 30 s and at the end the CPU time and the peak memory of
//   the process.
//   --gauge: the rule of ccore.rs for the terms with one first factor (their second factors in reduced echelon form).
//   It holds only when no decomposition of T mod S has fewer terms than the leaves have, as in a raise from a proved
//   bound; the GPU keeps its test, which ends no node that the rule keeps.
//   --levels 3 (default 2): the children of the second level that the GPU does not end are expanded on the CPU, as
//   the first level was, and their children go to the GPU too; the search on the CPU starts one level lower.  The
//   tree and the node counts are the same.  --gpugauge (with --gauge only): the GPU's test uses the rule too, so it
//   ends the nodes that the rule ends on the CPU.  Both were made for the costly leaves of class 619 (2026-12-24:
//   6.02, 3.23 and 3.03 CPU-seconds on 64 of them for two levels, three levels, and three levels with --gpugauge).
// build: rustc --edition 2021 -O -C target-cpu=native leafcheck.rs -o leafcheck   (ccore.rs and lcgpu.rs in the same folder)
//        On a system without Apple's Metal (Linux) the same line builds a checker without the GPU part: lcgpu_none.rs
//        stands in for lcgpu.rs, and --gpu prints a line and checks every leaf on the CPU.  (--cfg nogpu: the same on macOS.)
mod ccore;
// the GPU part: Apple's Metal on macOS; elsewhere, or with --cfg nogpu, a stand-in without a GPU (all on the CPU)
#[cfg(all(target_os = "macos", not(nogpu)))]
mod lcgpu;
#[cfg(not(all(target_os = "macos", not(nogpu))))]
#[path = "lcgpu_none.rs"]
mod lcgpu;
use ccore::*;
use lcgpu::{LSTRIDE, NSTRIDE};
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::sync::{mpsc, Arc, Mutex};

// the CPU time (user, system; seconds) and the peak memory (bytes) of this process, for the record of a run
#[repr(C)]
struct TimeVal { sec: i64, usec: i32 }
#[repr(C)]
struct RUsage { utime: TimeVal, stime: TimeVal, maxrss: i64, rest: [i64; 13] }
extern "C" { fn getrusage(who: i32, r: *mut RUsage) -> i32; }
fn cpu_usage() -> (f64, f64, i64) {
    let mut r: RUsage = unsafe { std::mem::zeroed() };
    unsafe { getrusage(0, &mut r); }
    // ru_maxrss: bytes on macOS, kilobytes on Linux
    (r.utime.sec as f64 + r.utime.usec as f64 * 1e-6, r.stime.sec as f64 + r.stime.usec as f64 * 1e-6, if cfg!(target_os = "macos") { r.maxrss } else { r.maxrss << 10 })
}

// the quotient map of leafq.py for a class of seeded334.tsv: reduce by the class's reduced echelon basis, then keep
// the non-pivot bits in order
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

#[derive(Clone, Copy, Default)]
struct Counts { leaves: u64, hyper: u64, root_dead: u64, hard: u64, unsat: u64, sat: u64, abort: u64, nodes: u64,
                gpu_nodes: u64, gpu_dead: u64, gpu_undecided: u64, cpu_children: u64, gpu3_nodes: u64 }
impl Counts {
    fn add(&mut self, o: &Counts) {
        self.leaves += o.leaves; self.hyper += o.hyper; self.root_dead += o.root_dead; self.hard += o.hard; self.unsat += o.unsat; self.sat += o.sat;
        self.abort += o.abort; self.nodes += o.nodes; self.gpu_nodes += o.gpu_nodes; self.gpu_dead += o.gpu_dead; self.gpu_undecided += o.gpu_undecided; self.cpu_children += o.cpu_children; self.gpu3_nodes += o.gpu3_nodes;
    }
}

struct GpuReq { leaves: Vec<u8>, nodes: Vec<u32>, depth: usize, reply: mpsc::Sender<Vec<u8>> }

// the GPU service: one thread owns the device; it joins the requests that wait into one dispatch
fn gpu_service(mut gpu: lcgpu::Gpu, rx: mpsc::Receiver<GpuReq>, stat: Arc<Mutex<(f64, f64, u64, u64)>>) {
    lcgpu::raise_thread_priority();
    let (mut leaves, mut nodes): (Vec<u8>, Vec<u32>) = (Vec::new(), Vec::new());
    let mut out = vec![0u8; gpu.cap_nodes];
    let mut held: Option<GpuReq> = None;
    loop {
        let first = match held.take() { Some(r) => r, None => match rx.recv() { Ok(r) => r, Err(_) => break } };
        let mut reqs = vec![first];
        let mut n = reqs[0].nodes.len() / NSTRIDE;
        let depth = reqs[0].depth; let mut leaves_n = reqs[0].leaves.len() / LSTRIDE;
        while let Ok(r) = rx.try_recv() {
            if r.depth != depth || n + r.nodes.len() / NSTRIDE > gpu.cap_nodes || leaves_n + r.leaves.len() / LSTRIDE > gpu.cap_leaves { held = Some(r); break; }
            leaves_n += r.leaves.len() / LSTRIDE;
            n += r.nodes.len() / NSTRIDE; reqs.push(r);
        }
        leaves.clear(); nodes.clear();
        for r in reqs.iter() {
            let base = (leaves.len() / LSTRIDE) as u32;
            leaves.extend_from_slice(&r.leaves);
            for k in 0..r.nodes.len() / NSTRIDE { nodes.push(r.nodes[k * NSTRIDE] + base); nodes.extend_from_slice(&r.nodes[k * NSTRIDE + 1..(k + 1) * NSTRIDE]); }
        }
        if n <= gpu.cap_nodes { gpu.run(&leaves, &nodes, depth, &mut out[..n]).expect("the GPU dispatch failed"); }
        else {
            // one request with more nodes than a dispatch takes (it came alone): in pieces
            if out.len() < n { out.resize(n, 0); }
            let cap = gpu.cap_nodes; let mut off = 0;
            while off < n { let k = (n - off).min(cap); gpu.run(&leaves, &nodes[off * NSTRIDE..(off + k) * NSTRIDE], depth, &mut out[off..off + k]).expect("the GPU dispatch failed"); off += k; }
        }
        let mut off = 0;
        for r in reqs.into_iter() { let k = r.nodes.len() / NSTRIDE; let _ = r.reply.send(out[off..off + k].to_vec()); off += k; }
        *stat.lock().unwrap() = (gpu.gpu_secs, gpu.wall_secs, gpu.dispatches, gpu.nodes_done);
    }
}

// a leaf for the GPU: its first factors, the number of terms, and u_X at the root
fn leaf_record(cs: &[usize], u: &[u32], out: &mut Vec<u8>) {
    let n = out.len(); out.resize(n + LSTRIDE, 0);
    for (i, &v) in cs.iter().enumerate() { out[n + i] = v as u8; }
    out[n + 32] = cs.len() as u8;
    for x in 1..64 { out[n + 32 + x] = u[x] as u8; }
}

// what a node on the GPU counts against the time limit of its leaf (the GPU tests about a million nodes a second)
const GPU_NODE_SECS: f64 = 1e-6;

#[inline] fn pack(l: usize, b: u16, c: u16) -> u32 { ((l as u32) << 24) | ((b as u32) << 12) | c as u32 }

struct Pend { cs: Vec<usize>, raw: String, l: usize, kids: Vec<(u16, u16)>, found: bool, aborted: bool, secs: f64, nodes: u64 }
struct Pend2 { leaf: usize, b: u16, c: u16, l2: usize, kids: Vec<(u16, u16)> }
struct Pend3 { leaf: usize, b: u16, c: u16, l2: usize, b2: u16, c2: u16, l3: usize, kids: Vec<(u16, u16)> }

struct Worker<'a> {
    s: Solver<'a>, gpu: Option<mpsc::Sender<GpuReq>>, batch: usize, tlim: f64, maxnodes: u64,   // the limits of a leaf
    alive_max: usize, levels: usize,
    pend: Vec<Pend>, gl: Vec<u8>, gn: Vec<u32>, kids: Vec<(u16, u16)>,
    c: Counts, sat: Vec<String>, open: Vec<String>,
}

impl<'a> Worker<'a> {
    fn sat_line(&self, raw: &str, cs: &[usize]) -> String {
        let s = &self.s;
        let mut line = format!("SAT {} | cosets {} | verified {} | B", raw, cs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "), s.verified() as u8);
        for l in 0..s.r { line.push_str(&format!(" {}", s.bb[l])); }
        line.push_str(" C"); for l in 0..s.r { line.push_str(&format!(" {}", s.cc[l])); }
        line
    }

    // the search below a node on the CPU; false when the leaf is settled (a completion, or over the limit)
    fn cpu_below(&mut self, p: &mut Pend, path: &[(usize, u16, u16)]) -> bool {
        // The time limit of the leaf, tested before every subtree: the solver tests its limit only at every 1,024th
        // node of one call, so a leaf whose subtrees are all smaller ran on without a limit (2026-12-25: a leaf of the
        // point search of class 708 held the checker for over seven minutes at a limit of 300 s).
        if p.secs > self.tlim { p.aborted = true; self.open.push(p.raw.clone()); return false; }
        self.s.nodes = 0; self.s.t0 = std::time::Instant::now();
        self.s.tlim = (self.tlim - p.secs).max(0.0); self.s.maxnodes = self.maxnodes.saturating_sub(p.nodes).max(1);
        self.s.solve_at(path);
        self.c.nodes += self.s.nodes; p.nodes += self.s.nodes; p.secs += self.s.t0.elapsed().as_secs_f64();
        if self.s.found { p.found = true; let l = self.sat_line(&p.raw, &p.cs); self.sat.push(l); return false; }
        if self.s.aborted { p.aborted = true; self.s.aborted = false; self.open.push(p.raw.clone()); return false; }
        true
    }

    // one leaf: cs its first factors (coset coordinates), raw its line
    fn leaf(&mut self, cs: &[usize], raw: &str) {
        self.c.leaves += 1;
        if !self.s.begin(cs) { self.c.hyper += 1; return; }
        let mut kids = std::mem::take(&mut self.kids);
        match self.s.root_expand(&mut kids) {
            None => { self.c.root_dead += 1; self.c.nodes += 1; }
            Some(l) => {
                self.c.hard += 1; self.c.nodes += 1;
                let mut p = Pend { cs: cs.to_vec(), raw: raw.to_string(), l, kids: vec![], found: false, aborted: false, secs: 0.0, nodes: 0 };
                if self.gpu.is_none() || cs.len() <= 4 || cs.len() > 32 || kids.is_empty() || self.s.xl != 64 {
                    // the whole search on the CPU
                    for &(b, c) in kids.iter() { if !self.cpu_below(&mut p, &[(l, b, c)]) { break; } }
                    if p.found { self.c.sat += 1; } else if p.aborted { self.c.abort += 1; } else { self.c.unsat += 1; }
                } else {
                    let li = (self.gl.len() / LSTRIDE) as u32;
                    leaf_record(cs, &self.s.u, &mut self.gl);
                    for &(b, c) in kids.iter() { self.gn.extend_from_slice(&[li, pack(l, b, c), 0, 0]); }
                    p.kids = kids.clone(); p.secs += kids.len() as f64 * GPU_NODE_SECS;
                    self.pend.push(p);
                }
            }
        }
        self.kids = kids;
        if self.gn.len() / NSTRIDE >= self.batch { self.flush(); }
    }

    fn ask(&mut self, leaves: Vec<u8>, nodes: Vec<u32>, depth: usize) -> Vec<u8> {
        let (tx, rx) = mpsc::channel();
        let n = nodes.len() / NSTRIDE;
        self.gpu.as_ref().unwrap().send(GpuReq { leaves, nodes, depth, reply: tx }).expect("the GPU service is gone");
        let out = rx.recv().expect("no answer from the GPU service");
        assert_eq!(out.len(), n);
        self.c.gpu_nodes += n as u64;
        out
    }

    // the children that wait: the GPU's answers; the children that are not dead are expanded on the CPU and their
    // children go to the GPU in turn (flush2, in pieces of four batches); what is not dead there is searched on the
    // CPU.  The children of a leaf are taken in the order of the depth-first search and a piece is finished before
    // the next child is expanded, so the lists stay small and a completion ends its leaf early.  A child with more
    // children than a batch holds is searched on the CPU alone, depth first, as csolve does.  The first version sent
    // every child after the 256th that is not dead to the CPU as well (--alivemax 256); the leaves with the most
    // nodes are wide at the second level (1,300 children of the root that are not dead, 600 children each, 99.6% of
    // them dead), so they are the GPU's best case: 41 s to 15 s on four such leaves of plane 658.  A node on the GPU
    // counts GPU_NODE_SECS against the time limit of its leaf.
    fn flush(&mut self) {
        let alive_max = self.alive_max;
        if self.pend.is_empty() { return; }
        let (gl, gn) = (std::mem::take(&mut self.gl), std::mem::take(&mut self.gn));
        let out = self.ask(gl, gn, 1);
        let mut pend = std::mem::take(&mut self.pend);
        let (mut gl2, mut gn2): (Vec<u8>, Vec<u32>) = (vec![], vec![]);
        let mut pend2: Vec<Pend2> = vec![];
        let mut kids2: Vec<(u16, u16)> = vec![];
        let mut k = 0;
        for pi in 0..pend.len() {
            let mut li2 = u32::MAX; let mut alive = 0usize;
            for ki in 0..pend[pi].kids.len() {
                let (b, c) = pend[pi].kids[ki];
                let a = out[k]; k += 1;
                if a == 0 { self.c.gpu_dead += 1; self.c.nodes += 1; continue; }
                if a == 2 { self.c.gpu_undecided += 1; }
                if pend[pi].found || pend[pi].aborted { continue; }
                if pend[pi].secs > self.tlim { pend[pi].aborted = true; let r = pend[pi].raw.clone(); self.open.push(r); continue; }
                alive += 1;
                let ok = self.s.begin(&pend[pi].cs); debug_assert!(ok);
                let l = pend[pi].l;
                if alive > alive_max { self.c.cpu_children += 1; self.cpu_below(&mut pend[pi], &[(l, b, c)]); continue; }
                self.s.nodes = 0;
                let t = std::time::Instant::now();
                let e = self.s.expand_at(&[(l, b, c)], a == 1, &mut kids2);
                self.c.nodes += 1; self.c.cpu_children += 1; pend[pi].nodes += 1; pend[pi].secs += t.elapsed().as_secs_f64();
                if let Some(l2) = e {
                    if kids2.is_empty() { continue; }
                    if kids2.len() > self.batch {
                        // a node with this many children is not typical either: the search below it on the CPU, depth
                        // first (it counts the node again)
                        self.c.nodes -= 1; pend[pi].nodes -= 1;
                        self.cpu_below(&mut pend[pi], &[(l, b, c)]);
                        continue;
                    }
                    if li2 == u32::MAX { li2 = (gl2.len() / LSTRIDE) as u32; leaf_record(&pend[pi].cs, &self.s.u, &mut gl2); }
                    for &(b2, c2) in kids2.iter() { gn2.extend_from_slice(&[li2, pack(l, b, c), pack(l2, b2, c2), 0]); }
                    pend2.push(Pend2 { leaf: pi, b, c, l2, kids: kids2.clone() }); pend[pi].secs += kids2.len() as f64 * GPU_NODE_SECS;
                    if gn2.len() / NSTRIDE >= 4 * self.batch {
                        self.flush2(&mut pend, std::mem::take(&mut gl2), std::mem::take(&mut gn2), std::mem::take(&mut pend2));
                        li2 = u32::MAX;
                    }
                }
            }
        }
        self.flush2(&mut pend, gl2, gn2, pend2);
        for p in pend.iter() { if p.found { self.c.sat += 1; } else if p.aborted { self.c.abort += 1; } else { self.c.unsat += 1; } }
    }

    // the second level: the GPU's answers for the children of the expanded nodes.  --levels 2: the search below those
    // not dead on the CPU.  --levels 3: those not dead are expanded on the CPU as the first level was, and their
    // children go to the GPU in turn (flush3, in pieces of four batches); a node with more children than a batch
    // holds is searched on the CPU alone.  The nodes are counted as the search on the CPU counts them.
    fn flush2(&mut self, pend: &mut Vec<Pend>, gl2: Vec<u8>, gn2: Vec<u32>, pend2: Vec<Pend2>) {
        if pend2.is_empty() { return; }
        let out2 = self.ask(gl2, gn2, 2);
        let l3on = self.levels >= 3;
        let (mut gl3, mut gn3): (Vec<u8>, Vec<u32>) = (vec![], vec![]);
        let mut pend3: Vec<Pend3> = vec![];
        let mut kids3: Vec<(u16, u16)> = vec![];
        let mut k = 0;
        for q in pend2.iter() {
            let pi = q.leaf;
            let mut begun = false; let mut li3 = u32::MAX;
            for &(b2, c2) in q.kids.iter() {
                let a = out2[k]; k += 1;
                if a == 0 { self.c.gpu_dead += 1; self.c.nodes += 1; continue; }
                if a == 2 { self.c.gpu_undecided += 1; }
                if pend[pi].found || pend[pi].aborted { continue; }
                if !begun { let ok = self.s.begin(&pend[pi].cs); debug_assert!(ok); begun = true; li3 = u32::MAX; }
                let l = pend[pi].l;
                let path2 = [(l, q.b, q.c), (q.l2, b2, c2)];
                if !l3on { self.cpu_below(&mut pend[pi], &path2); continue; }
                if pend[pi].secs > self.tlim { pend[pi].aborted = true; let r = pend[pi].raw.clone(); self.open.push(r); continue; }
                self.s.nodes = 0;
                let t = std::time::Instant::now();
                let e = self.s.expand_at(&path2, a == 1, &mut kids3);
                self.c.nodes += 1; self.c.cpu_children += 1; pend[pi].nodes += 1; pend[pi].secs += t.elapsed().as_secs_f64();
                if let Some(l3) = e {
                    if kids3.is_empty() { continue; }
                    if kids3.len() > self.batch {
                        self.c.nodes -= 1; pend[pi].nodes -= 1;
                        self.cpu_below(&mut pend[pi], &path2);
                        continue;
                    }
                    if li3 == u32::MAX { li3 = (gl3.len() / LSTRIDE) as u32; leaf_record(&pend[pi].cs, &self.s.u, &mut gl3); }
                    for &(b3, c3) in kids3.iter() { gn3.extend_from_slice(&[li3, pack(l, q.b, q.c), pack(q.l2, b2, c2), pack(l3, b3, c3)]); }
                    pend3.push(Pend3 { leaf: pi, b: q.b, c: q.c, l2: q.l2, b2, c2, l3, kids: kids3.clone() }); pend[pi].secs += kids3.len() as f64 * GPU_NODE_SECS;
                    if gn3.len() / NSTRIDE >= 4 * self.batch {
                        // flush3 moves the solver to other leaves: this leaf begins again at its next node
                        self.flush3(pend, std::mem::take(&mut gl3), std::mem::take(&mut gn3), std::mem::take(&mut pend3));
                        begun = false;
                    }
                }
            }
        }
        self.flush3(pend, gl3, gn3, pend3);
    }

    // the third level: the GPU's answers for the children of the expanded nodes of the second level; the search below
    // those not dead on the CPU
    fn flush3(&mut self, pend: &mut Vec<Pend>, gl3: Vec<u8>, gn3: Vec<u32>, pend3: Vec<Pend3>) {
        if pend3.is_empty() { return; }
        let out3 = self.ask(gl3, gn3, 3);
        self.c.gpu3_nodes += out3.len() as u64;
        let mut k = 0; let mut cur = usize::MAX;
        for q in pend3.iter() {
            for &(b3, c3) in q.kids.iter() {
                let a = out3[k]; k += 1;
                if a == 0 { self.c.gpu_dead += 1; self.c.nodes += 1; continue; }
                if a == 2 { self.c.gpu_undecided += 1; }
                let p = &mut pend[q.leaf];
                if p.found || p.aborted { continue; }
                if cur != q.leaf { let ok = self.s.begin(&p.cs); debug_assert!(ok); cur = q.leaf; }
                let l = p.l;
                self.cpu_below(p, &[(l, q.b, q.c), (q.l2, q.b2, q.c2), (q.l3, b3, c3)]);
            }
        }
    }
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
    let (mut th, mut tlim, mut maxnodes, mut pairsym, mut use_gpu, mut batch) = (1usize, 1e30f64, u64::MAX, true, false, 1usize << 16);
    let mut gauge = false;
    let mut alive_max = usize::MAX;
    let mut levels = 2usize;
    let mut gpugauge = false;
    let mut blockbytes = 1usize << 20;
    let (mut raw, mut input, mut state, mut satf, mut stopf, mut gputest): (Option<(String, usize)>, Option<String>, Option<String>, Option<String>, Option<String>, Option<String>) = (None, None, None, None, None, None);
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { i += 1; th = args[i].parse().unwrap(); }
            "--timelimit" => { i += 1; tlim = args[i].parse().unwrap(); }
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            "--batch" => { i += 1; batch = args[i].parse().unwrap(); }
            "--alivemax" => { i += 1; alive_max = args[i].parse().unwrap(); }
            "--gpugauge" => { gpugauge = true; }
            "--levels" => { i += 1; levels = args[i].parse().unwrap(); assert!(levels == 2 || levels == 3, "--levels 2 or 3"); }
            "--blockbytes" => { i += 1; blockbytes = args[i].parse().unwrap(); }
            "--nopairsym" => { pairsym = false; }
            "--gauge" => { gauge = true; }
            "--gpu" => { use_gpu = true; }
            "--raw" => { raw = Some((args[i + 1].clone(), args[i + 2].parse().unwrap())); i += 2; }
            "--in" => { i += 1; input = Some(args[i].clone()); }
            "--state" => { i += 1; state = Some(args[i].clone()); }
            "--sat" => { i += 1; satf = Some(args[i].clone()); }
            "--stopfile" => { i += 1; stopf = Some(args[i].clone()); }
            "--gputest" => { i += 1; gputest = Some(args[i].clone()); }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 1 { eprintln!("usage: leafcheck TARGET [--raw SEEDED_TSV CLASS] [--in FILE] [--threads W] [--gpu] [--state FILE] [--sat FILE] [--stopfile FILE] [--timelimit S] [--maxnodes N] [--batch N] [--nopairsym] | leafcheck TARGET --gputest INSTANCES"); std::process::exit(2); }
    let t0 = std::time::Instant::now();
    let cl = setup(&std::fs::read_to_string(&pos[0]).unwrap());
    eprintln!("target: XLT {}, GL4 symmetry {}; setup {:.2}s", cl.xlt, if cl.usesym { "on" } else { "off" }, t0.elapsed().as_secs_f64());

    if let Some(f) = gputest {
        // every child of every root, and every child of the children that are not dead: the GPU's answer against the CPU's
        assert!(cl.xlt == 64, "the GPU kernel is for classes with 64 functionals");
        let mut gpu = lcgpu::Gpu::new(&cl.tx, &cl.txt, &cl.rank, 1 << 20).expect("no GPU");
        gpu.gauge = gauge && gpugauge;
        eprintln!("GPU: {}{}", gpu.name(), if gpu.gauge { ", with the gauge in the kernel" } else { "" });
        let txt = std::fs::read_to_string(&f).unwrap();
        let mut s = Solver::new(&cl, maxnodes, tlim, pairsym); s.set_gauge(gauge);
        // per depth (1, 2, 3): the leaf records, the nodes, the CPU's answers
        let mut gl: [Vec<u8>; 3] = [vec![], vec![], vec![]]; let mut gn: [Vec<u32>; 3] = [vec![], vec![], vec![]]; let mut cpu: [Vec<u8>; 3] = [vec![], vec![], vec![]];
        let (mut v, mut kids, mut kids2, mut kids3) = (vec![], vec![], vec![], vec![]);
        let (mut leaves, mut hard) = (0u64, 0u64);
        let mut cpu_secs = [0f64; 3]; let mut gpu_secs = [0f64; 3];
        // n, dead on the CPU, dead on the GPU, GPU dead but CPU not, CPU dead but GPU says not dead, undecided
        let mut st = [[0u64; 6]; 3];
        let mut run = |d: usize, gl: &mut Vec<u8>, gn: &mut Vec<u32>, cpu: &mut Vec<u8>, gpu: &mut lcgpu::Gpu| {
            let k = gn.len() / NSTRIDE; if k == 0 { return; }
            let mut out = vec![0u8; k];
            let g0 = gpu.gpu_secs;
            // in pieces of the GPU's capacity, as gpu_service does: one leaf with a completion can have more nodes at
            // the third level than the buffers hold (the classes 595 and 610: the assertion of Gpu::run stopped the test)
            let cap = gpu.cap_nodes; let mut off = 0usize;
            while off < k { let m = (k - off).min(cap); gpu.run(gl, &gn[off * NSTRIDE..(off + m) * NSTRIDE], d + 1, &mut out[off..off + m]).expect("the GPU dispatch failed"); off += m; }
            gpu_secs[d] += gpu.gpu_secs - g0;
            for j in 0..k {
                st[d][0] += 1; if cpu[j] == 1 { st[d][1] += 1; }
                match out[j] { 0 => { st[d][2] += 1; if cpu[j] == 0 { st[d][3] += 1; } } 1 => { if cpu[j] == 1 { st[d][4] += 1; } } _ => { st[d][5] += 1; } }
            }
            gl.clear(); gn.clear(); cpu.clear();
        };
        for ln in txt.lines() {
            let body = match ln.find(':') { Some(p) => &ln[p + 1..], None => ln };
            parse_nums(body, &mut v); if v.is_empty() { continue; }
            leaves += 1;
            if !s.begin(&v) || s.xl != 64 || v.len() <= 4 || v.len() > 32 { continue; }
            if let Some(l) = s.root_expand(&mut kids) {
                hard += 1;
                let li = (gl[0].len() / LSTRIDE) as u32; leaf_record(&v, &s.u, &mut gl[0]);
                let mut li2 = u32::MAX; let mut li3 = u32::MAX;
                for &(b, c) in kids.iter() {
                    let tc = std::time::Instant::now();
                    let dead = s.dead_at(&[(l, b, c)]);
                    cpu_secs[0] += tc.elapsed().as_secs_f64();
                    cpu[0].push(dead as u8); gn[0].extend_from_slice(&[li, pack(l, b, c), 0, 0]);
                    if dead { continue; }
                    if let Some(l2) = s.expand_at(&[(l, b, c)], true, &mut kids2) {
                        if kids2.is_empty() { continue; }
                        if li2 == u32::MAX { li2 = (gl[1].len() / LSTRIDE) as u32; leaf_record(&v, &s.u, &mut gl[1]); }
                        for &(b2, c2) in kids2.iter() {
                            let tc = std::time::Instant::now();
                            let dead2 = s.dead_at(&[(l, b, c), (l2, b2, c2)]);
                            cpu_secs[1] += tc.elapsed().as_secs_f64();
                            cpu[1].push(dead2 as u8); gn[1].extend_from_slice(&[li2, pack(l, b, c), pack(l2, b2, c2), 0]);
                            if dead2 { continue; }
                            // the third level, as leafcheck --levels 3 sends it
                            let path2 = [(l, b, c), (l2, b2, c2)];
                            if let Some(l3) = s.expand_at(&path2, true, &mut kids3) {
                                if kids3.is_empty() { continue; }
                                if li3 == u32::MAX { li3 = (gl[2].len() / LSTRIDE) as u32; leaf_record(&v, &s.u, &mut gl[2]); }
                                for &(b3, c3) in kids3.iter() {
                                    let tc = std::time::Instant::now();
                                    let dead3 = s.dead_at(&[(l, b, c), (l2, b2, c2), (l3, b3, c3)]);
                                    cpu_secs[2] += tc.elapsed().as_secs_f64();
                                    cpu[2].push(dead3 as u8); gn[2].extend_from_slice(&[li3, pack(l, b, c), pack(l2, b2, c2), pack(l3, b3, c3)]);
                                }
                            }
                        }
                    }
                }
                for d in 0..3 { if gn[d].len() / NSTRIDE >= batch { let (a, b, c) = (&mut gl[d], &mut gn[d], &mut cpu[d]); run(d, a, b, c, &mut gpu); } }
            }
        }
        for d in 0..3 { let (a, b, c) = (&mut gl[d], &mut gn[d], &mut cpu[d]); run(d, a, b, c, &mut gpu); }
        println!("leaves {}, with children {}", leaves, hard);
        let mut wrong = 0;
        for d in 0..3 {
            let x = st[d]; wrong += x[3];
            println!("depth {}: nodes {}: dead on the CPU {}, dead on the GPU {}, undecided on the GPU {}; GPU dead but CPU not {} (must be 0), CPU dead but GPU not {}; CPU {:.2} s ({:.2} us a node), GPU {:.2} s ({:.3} us a node, {:.0} nodes a second)",
                     d + 1, x[0], x[1], x[2], x[5], x[3], x[4], cpu_secs[d], cpu_secs[d] / x[0].max(1) as f64 * 1e6, gpu_secs[d], gpu_secs[d] / x[0].max(1) as f64 * 1e6, x[0] as f64 / gpu_secs[d].max(1e-9));
        }
        std::process::exit(if wrong == 0 { 0 } else { 1 });
    }

    let lq: Option<Vec<usize>> = raw.as_ref().map(|(s, c)| quotient_map(s, *c));
    let gpu_tx: Option<mpsc::Sender<GpuReq>>; let gstat = Arc::new(Mutex::new((0f64, 0f64, 0u64, 0u64)));
    let mut gpu_thread = None;
    if use_gpu && cl.xlt != 64 { eprintln!("the GPU kernel is for classes with 64 functionals (this target has {}): all on the CPU", cl.xlt); use_gpu = false; }
    if use_gpu {
        match lcgpu::Gpu::new(&cl.tx, &cl.txt, &cl.rank, (batch * 16).max(1 << 16)) {
            Ok(mut gpu) => {
                gpu.gauge = gauge && gpugauge;
                eprintln!("GPU: {}{}", gpu.name(), if gpu.gauge { ", with the gauge in the kernel" } else { "" });
                let (tx, rx) = mpsc::channel::<GpuReq>();
                let st = gstat.clone();
                gpu_thread = Some(std::thread::spawn(move || gpu_service(gpu, rx, st)));
                gpu_tx = Some(tx);
            }
            Err(e) => { eprintln!("no GPU ({}): all on the CPU", e); use_gpu = false; gpu_tx = None; }
        }
    } else { gpu_tx = None; }

    // the reader cuts the stream into blocks of whole lines; the workers judge the blocks; the results come back to
    // this thread, which writes the markers of a block when it and every block before it are done
    let (btx, brx) = mpsc::sync_channel::<(u64, Vec<u8>)>(2 * th.max(1));
    let brx = Arc::new(Mutex::new(brx));
    let (rtx, rrx) = mpsc::channel::<(u64, Counts, Vec<String>, Vec<String>, Vec<String>)>();
    let reader = std::thread::spawn(move || {
        let mut rd: Box<dyn Read + Send> = match input { Some(f) if f != "-" => Box::new(std::fs::File::open(&f).expect("cannot open the input")), _ => Box::new(std::io::stdin()) };
        let mut carry: Vec<u8> = Vec::new(); let mut id = 0u64;
        let mut buf = vec![0u8; blockbytes.min(1 << 20).max(256)];
        let mut since = std::time::Instant::now();      // when the block in the making got its first bytes
        loop {
            let n = rd.read(&mut buf).expect("read error");
            if n == 0 { break; }
            if carry.is_empty() { since = std::time::Instant::now(); }
            carry.extend_from_slice(&buf[..n]);
            // a block goes on when it is full, or when it is 2 s old (a slow stream: the point searches write a few
            // lines a second, and their state lines must not wait for a megabyte)
            if carry.len() < blockbytes && since.elapsed().as_secs_f64() < 2.0 { continue; }
            if let Some(p) = carry.iter().rposition(|&c| c == b'\n') {
                let rest = carry.split_off(p + 1);
                if btx.send((id, std::mem::replace(&mut carry, rest))).is_err() { return; }
                id += 1; since = std::time::Instant::now();
            }
        }
        if !carry.is_empty() { let _ = btx.send((id, carry)); }
    });
    let mut total = Counts::default();
    let (mut satn, mut openn) = (0usize, 0usize);
    std::thread::scope(|sc| {
        for _ in 0..th.max(1) {
            let (brx, rtx, cl, lq, gtx) = (brx.clone(), rtx.clone(), &cl, &lq, gpu_tx.clone());
            sc.spawn(move || {
                let mut s0 = Solver::new(cl, maxnodes, tlim, pairsym); s0.set_gauge(gauge);
                let mut w = Worker { s: s0, gpu: gtx, batch, tlim, maxnodes, alive_max, levels, pend: vec![], gl: vec![], gn: vec![], kids: vec![], c: Counts::default(), sat: vec![], open: vec![] };
                let (mut v, mut cs): (Vec<usize>, Vec<usize>) = (vec![], vec![]);
                loop {
                    let got = brx.lock().unwrap().recv();
                    let (id, block) = match got { Ok(x) => x, Err(_) => break };
                    let mut markers: Vec<String> = vec![];
                    let text = std::str::from_utf8(&block).expect("the stream is not text");
                    for ln in text.lines() {
                        if ln.starts_with("#S ") { markers.push(ln[3..].to_string()); continue; }
                        if ln.starts_with('#') || ln.trim().is_empty() { continue; }
                        match lq {
                            Some(q) => { parse_nums(ln, &mut v); v.sort_unstable(); cs.clear(); cs.extend(v.iter().map(|&x| q[x])); }
                            None => { let body = match ln.find(':') { Some(p) => &ln[p + 1..], None => ln }; parse_nums(body, &mut cs); }
                        }
                        w.leaf(&cs, ln);
                    }
                    if w.gpu.is_some() { w.flush(); }
                    let c = std::mem::take(&mut w.c);
                    if rtx.send((id, c, markers, std::mem::take(&mut w.sat), std::mem::take(&mut w.open))).is_err() { break; }
                }
            });
        }
        drop(rtx);
        let mut statef = state.as_ref().map(|f| std::fs::OpenOptions::new().create(true).append(true).open(f).expect("cannot open the state file"));
        let mut satw = satf.as_ref().map(|f| std::fs::OpenOptions::new().create(true).append(true).open(f).expect("cannot open the file of completions"));
        let mut waiting: BTreeMap<u64, Vec<String>> = BTreeMap::new();
        let mut next = 0u64; let mut last = std::time::Instant::now();
        for (id, c, markers, sat, open) in rrx.iter() {
            total.add(&c);
            for l in sat.iter() {
                satn += 1;
                if let Some(w) = satw.as_mut() { writeln!(w, "{}", l).unwrap(); w.flush().unwrap(); }
                eprintln!("{}", l);
                if let Some(f) = stopf.as_ref() { let _ = std::fs::File::create(f); }
            }
            for l in open.iter() { openn += 1; if let Some(w) = satw.as_mut() { writeln!(w, "ABORT {}", l).unwrap(); w.flush().unwrap(); } }
            waiting.insert(id, markers);
            while let Some(m) = waiting.remove(&next) {
                if let Some(w) = statef.as_mut() { if !m.is_empty() { for l in m.iter() { writeln!(w, "{}", l).unwrap(); } w.flush().unwrap(); } }
                next += 1;
            }
            if last.elapsed().as_secs_f64() >= 30.0 {
                last = std::time::Instant::now();
                eprintln!("t={:.0}s leaves {} root {} passed on {} (UNSAT {} SAT {} ABORT {}) nodes {} gpu {} blocks {}", t0.elapsed().as_secs_f64(), total.leaves, total.root_dead, total.hard, total.unsat, total.sat, total.abort, total.nodes, total.gpu_nodes, next);
            }
        }
        assert!(waiting.is_empty(), "blocks are missing");
    });
    reader.join().unwrap();
    drop(gpu_tx);
    if let Some(h) = gpu_thread { h.join().unwrap(); }
    let dt = t0.elapsed().as_secs_f64();
    let g = *gstat.lock().unwrap();
    println!("leaves {}: hyperplane fail {}, refuted at the root {}, passed on {} (UNSAT {}, SAT {}, ABORT {}); nodes {}; {:.2}s on {} threads{}{}",
             total.leaves, total.hyper, total.root_dead, total.hard, total.unsat, total.sat, total.abort, total.nodes, dt, th,
             if use_gpu { format!("; GPU: children {} (dead {}, undecided {}), searched on the CPU {}; {:.2} s on the GPU in {} dispatches ({:.2} s with the copies)", total.gpu_nodes, total.gpu_dead, total.gpu_undecided, total.cpu_children, g.0, g.2, g.1) + &(if levels >= 3 { format!("; --levels 3: {} of the children at the third level", total.gpu3_nodes) } else { String::new() }) } else { String::new() },
             if gauge { "; with --gauge" } else { "" });
    let _ = (satn, openn);
    let (cu, cs, rss) = cpu_usage();
    eprintln!("end t={:.0}s: CPU time {:.2} s user and {:.2} s system on {} threads; peak memory {} MB", dt, cu, cs, th, rss >> 20);
    println!("FINAL {}", if total.sat > 0 { "SAT" } else if total.abort > 0 { "OPEN" } else { "UNSAT" });
}
