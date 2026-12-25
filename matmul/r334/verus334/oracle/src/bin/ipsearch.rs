//! ipsearch: the verified profile search (`mm334_verified::ip_dfs`) on jobs of an IP file of Tomar's `mkipS9`.
//! A driver of stage S3: it is not verified, and it builds the model of the IP itself (the verified builder comes
//! with the raise, stage S4).
//!
//!   ipsearch IP_FILE FRONTIER_FILE JOBS_FILE [--out LEAVES] [--state STATE] [--oracle lp|scan|none]
//!            [--lp MIN MAX] [--lpadd N] [--look K] [--noinherit] [--warmlp] [--sibk K]
//!
//! FRONTIER_FILE: lines "j v1,v2,.." (job j is the prefix of the labels with the vectors v1 v2 .., as
//! `lineenum9vrf` writes its jobs; a line "j" alone is the empty prefix, the whole search).  JOBS_FILE: the numbers of the jobs to run.  LEAVES: one line a leaf, the vectors of its labels
//! (as `lineenum9vrf --out`).  STATE: one line a job, "job nodes leaves".
//! --oracle: lp (default; `lpo.rs`: lookahead and LP), scan (`scan.rs`: every row at every node, no LP), none (no
//! cut: the search visits every sequence).  --lp, --lpadd, --look: as the options of lineenum9vrf (defaults 1 20,
//! 10, 7).
#![forbid(unsafe_code)]

use mm334_oracle::ipfile::read_ip;
use mm334_oracle::lpo::{LpOpt, LpOracle};
use mm334_oracle::scan::Scan;
use mm334_verified::ip_bits::{i_and, i_set, MSet};
use mm334_verified::ip_canon::IpCanon;
use mm334_verified::ip_dfs::{IpDfs, IpOracle, LeafOut, OutSink};
use mm334_verified::ip_spec::IpModel;
use std::io::Write;

fn bit(m: &MSet, i: usize) -> bool {
    (m[i >> 6] >> (i & 63)) & 1 == 1
}

/// The leaves as lines of the vectors of their labels.
struct Writer {
    w: Option<std::io::BufWriter<std::fs::File>>,
    elab: Vec<usize>,
    vecs: Vec<u32>,
}

impl LeafOut for Writer {
    fn out(&mut self, set: &Vec<u16>) {
        if let Some(w) = self.w.as_mut() {
            let s: Vec<String> = set.iter().map(|&e| self.vecs[self.elab[e as usize]].to_string()).collect();
            writeln!(w, "{}", s.join(" ")).unwrap();
        }
    }
}

struct Tot {
    nodes: u64,
    leaves: u64,
    used: u64,
    rej: u64,
    drop: u64,
}

/// One job: the prefix is replayed (the oracle is told each step), then the search runs below it.
fn run_job<O: IpOracle>(md: &IpModel, orc: &mut O, sink: &mut OutSink<Writer>, pre: &[usize], tot: &mut Tot, start: &mut dyn FnMut(&mut O)) -> (u64, u64) {
    let mut s = IpDfs::new(md.r);
    let mut cn = IpCanon::new(md);
    let mut pool = md.pool0;
    let n0 = sink.n;
    let mut ok = true;
    let mut entered = 0;
    for (d, &u) in pre.iter().enumerate() {
        if !bit(&pool, u) || !cn.canon_child(md, &s.set, d, u) {
            ok = false;
            break;
        }
        s.set.push(u as u16);
        i_set(&mut cn.fm, u);
        pool = i_and(&pool, &md.above[u]);
        orc.enter(d, u, &pool);
        entered += 1;
    }
    if ok {
        start(orc);
        s.dfs(md, &mut cn, orc, sink, &pool);
    }
    for d in (0..entered).rev() {
        orc.leave(d, pre[d]);
    }
    tot.nodes += s.nodes;
    tot.leaves += sink.n - n0;
    tot.used += s.used;
    tot.rej += s.rej;
    tot.drop += s.ndrop;
    (s.nodes, sink.n - n0)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = Vec::new();
    let (mut outp, mut statep, mut which) = (None, None, "lp".to_string());
    let mut opt = LpOpt { lpmin: 1, lpmax: 20, lpadd: 10, look: 7, inherit: true, warm: false, sibk: 4, freex: false, warmx: false, wxi: 1e-8, wtau: 0.5, inhtau: -1.0, skipx: false, hotx: 0, sepw: false, sepstop: 0, devex: false };
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                outp = Some(args[i].clone());
            }
            "--state" => {
                i += 1;
                statep = Some(args[i].clone());
            }
            "--oracle" => {
                i += 1;
                which = args[i].clone();
            }
            "--lp" => {
                opt.lpmin = args[i + 1].parse().unwrap();
                opt.lpmax = args[i + 2].parse().unwrap();
                i += 2;
            }
            "--lpadd" => {
                i += 1;
                opt.lpadd = args[i].parse().unwrap();
            }
            "--look" => {
                i += 1;
                opt.look = args[i].parse().unwrap();
            }
            "--noinherit" => opt.inherit = false,
            "--freex" => opt.freex = true,
            "--warmx" => opt.warmx = true,
            "--skipx" => opt.skipx = true,
            "--sepw" => opt.sepw = true,
            "--devex" => opt.devex = true,
            "--sepstop" => {
                i += 1;
                opt.sepstop = args[i].parse().unwrap();
            }
            "--wtau" => {
                i += 1;
                opt.wtau = args[i].parse().unwrap();
            }
            "--point" => {
                // the settings of ../../../run_plane4.sh for a point IP (beside the tuned settings): HOTX=1024,
                // WTAU=0.1, WDEVEX=1, SEPSTOP=40, --lpadd 40, --look 8
                opt.hotx = 1024;
                opt.wtau = 0.1;
                opt.devex = true;
                opt.sepw = true;
                opt.sepstop = 40;
                opt.lpadd = 40;
                opt.look = 8;
            }
            "--hotx" => {
                i += 1;
                opt.hotx = args[i].parse().unwrap();
            }
            "--inhtau" => {
                i += 1;
                opt.inhtau = args[i].parse().unwrap();
            }
            "--tuned" => {
                // the settings of ../../../run_plane4.sh: WARMX=1 WXI=1e-8 FREEX=1 INHTAU=0.5
                opt.warmx = true;
                opt.freex = true;
                opt.inhtau = 0.5;
                opt.skipx = true;
            }
            "--warmlp" => opt.warm = true,
            "--sibk" => {
                i += 1;
                opt.sibk = args[i].parse().unwrap();
            }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 3 {
        eprintln!("usage: ipsearch IP_FILE FRONTIER_FILE JOBS_FILE [--out LEAVES] [--state STATE] [--oracle lp|scan|none] [--lp MIN MAX] [--lpadd N] [--look K] [--noinherit]");
        std::process::exit(2);
    }
    let ip = read_ip(&pos[0]);
    let md = ip.model();
    eprintln!("R {} labels {} elements {} rows {} group elements {}; oracle {}", ip.r, ip.vecs.len(), md.nx, md.rows.len(), md.ng, which);
    let mut front: std::collections::HashMap<usize, Vec<usize>> = std::collections::HashMap::new();
    for ln in std::fs::read_to_string(&pos[1]).expect("the frontier file").lines() {
        let f: Vec<&str> = ln.split_whitespace().collect();
        if f.len() == 2 {
            front.insert(f[0].parse().unwrap(), f[1].split(',').map(|x| x.parse().unwrap()).collect());
        } else if f.len() == 1 {
            front.insert(f[0].parse().unwrap(), Vec::new());
        }
    }
    let lab_of_vec: std::collections::HashMap<usize, usize> = ip.vecs.iter().enumerate().map(|(l, &v)| (v as usize, l)).collect();
    let jobs: Vec<usize> = std::fs::read_to_string(&pos[2]).expect("the job list").split_whitespace().map(|x| x.parse().unwrap()).collect();
    let w = outp.map(|p| std::io::BufWriter::new(std::fs::File::create(p).unwrap()));
    let mut sink = OutSink { w: Writer { w, elab: ip.elab.clone(), vecs: ip.vecs.clone() }, n: 0, seen: vstd::prelude::Ghost::assume_new() };
    let mut st = statep.map(|p| std::io::BufWriter::new(std::fs::File::create(p).unwrap()));
    let mut lpo = LpOracle::new(&ip, opt);
    let mut scan = Scan::new(&md.rows, &md.cap, md.nx, ip.r, which == "none");
    let t0 = std::time::Instant::now();
    let mut tot = Tot { nodes: 0, leaves: 0, used: 0, rej: 0, drop: 0 };
    for &j in jobs.iter() {
        let labs: Vec<usize> = front.get(&j).expect("the job is in the frontier file").iter().map(|v| *lab_of_vec.get(v).expect("a vector of the job is a label")).collect();
        // the elements of the prefix: the k-th time a label comes, its copy k
        let mut pre: Vec<usize> = Vec::new();
        let mut seen = vec![0usize; ip.vecs.len()];
        let mut ok = true;
        for &l in labs.iter() {
            if seen[l] >= ip.ub[l] {
                ok = false;
                break;
            }
            pre.push(ip.first_el[l] + seen[l]);
            seen[l] += 1;
        }
        let (n, l) = if !ok {
            (0, 0)
        } else if which == "lp" {
            run_job(&md, &mut lpo, &mut sink, &pre, &mut tot, &mut |o: &mut LpOracle| o.job_start())
        } else {
            run_job(&md, &mut scan, &mut sink, &pre, &mut tot, &mut |_o: &mut Scan| {})
        };
        if let Some(f) = st.as_mut() {
            writeln!(f, "{} {} {}", j, n, l).unwrap();
        }
    }
    if let Some(w) = sink.w.w.as_mut() {
        w.flush().unwrap();
    }
    if let Some(f) = st.as_mut() {
        f.flush().unwrap();
    }
    println!(
        "jobs {} nodes {} leaves {} dropped {} cuts used {} cuts that failed their check {} seconds {:.1}",
        jobs.len(),
        tot.nodes,
        tot.leaves,
        tot.drop,
        tot.used,
        tot.rej,
        t0.elapsed().as_secs_f64()
    );
    if which == "lp" {
        eprintln!("oracle: {:?}", lpo.stat);
        if std::env::var("DEPTHS").is_ok() {
            eprint!("{}", lpo.depth_report());
        }
    }
}
