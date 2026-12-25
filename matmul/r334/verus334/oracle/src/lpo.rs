//! The LP oracle of the profile search: the bounds of `lp/lineenum9vrf.cc` (Tomar's search with our changes), given
//! to the verified search as cuts that it checks (`IpOracle` of the verified crate).
//!
//! The oracle keeps its own picture of the node, over labels as his search does: the count of every row, the rows
//! that became full, and from the open elements that the search shows it the number u_l of open copies of each
//! label.  At a node it answers, call by call:
//! 1. the rows that became full with the last element (kind 3: their elements leave the open set);
//! 2. his lookahead over the rows of dimension `look` and more: with need = rem - (cap - count), a row whose open
//!    weight outside it is below its need ends the node (kind 1); otherwise the row whose need reaches furthest down
//!    bounds the next label (kind 2);
//! 3. his LP bound (depths lpmin to lpmax): max sum x_l, 0 <= x_l <= u_l, sum of x over a row <= cap - count, with
//!    the rows taken by separation, starting from the rows of the dual of the parent.  A value below rem ends the
//!    node, and the dual goes to the search as the proof (kind 4).  At a node that stays, the dual of the final LP
//!    gives his fixing step and his required label (kind 4 with the elements to drop and the element to take);
//! 4. after a fixing step, the lookahead again.
//! The search checks every one of these.  A cut that it rejects is counted there (`rej`); none should be.
//!
//! This first version solves every LP from scratch (`packlp.rs`), and its lookahead is one pass over the active
//! rows at every node; his warm starts, kept duals of siblings, skip test and slack bookkeeping are not ported yet.

use crate::ipfile::{Ip, LMask};
use crate::packlp::{PackLp, WarmLp, SLK};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use crate::planes::{ripple_add_at, rows_eq, rows_ge, sum_gt, word_plus_gt, word_s2_gt, word_sum_gt, Planes, NP, NS};
use mm334_verified::ip_bits::MSet;
use mm334_verified::ip_dfs::{CutBuf, IpOracle};

const SCI: i64 = 1 << 30;
const NOEL: u32 = u32::MAX;
/// A slack bound that says nothing.

#[derive(Clone, Copy)]
pub struct LpOpt {
    pub lpmin: usize,
    pub lpmax: usize,
    pub lpadd: usize,
    pub look: usize,
    pub inherit: bool,
    pub warm: bool,
    pub sibk: usize,
    /// The free child (FREEX of ../../lp/lineenum9vrf.cc): when the final LP point of the parent has a unit on the
    /// child's label and nothing on the labels below it, the child's LP cannot end the child and is not solved.
    pub freex: bool,
    /// The warm LP (WARMX of ../../lp/lineenum9vrf.cc): a child starts from the final dictionary of its parent's LP
    /// and runs a dual simplex that stops as soon as the objective is below the open slots.  wxi: the size of the
    /// perturbation of the zero reduced costs; wtau: a row with a basic slack above it leaves the child's dictionary.
    pub warmx: bool,
    pub wxi: f64,
    pub wtau: f64,
    /// A child takes from its parent's final cold LP only the rows with a slack of at most inhtau (negative: all).
    pub inhtau: f64,
    /// The skip test (SKIPX=2 of ../../lp/lineenum9vrf.cc): when a dual ended a child at its own node, the same dual
    /// is tried at the parent for the elements above the child's label; when it shows that they cannot fill the open
    /// slots, the later children are not visited.
    pub skipx: bool,
    /// The hot rows (HOTX of ../../lp/lineenum9vrf.cc): a warm LP looks first at the `hotx` rows that entered LPs of
    /// its depth last and at the rows that the child dropped from its parent's dictionary for their slack; the pass
    /// over all rows runs only in a round in which none of these is violated.  0: off.
    pub hotx: usize,
    /// The separation pass word by word: only the rows whose room is below the sum of the point are counted.
    pub sepw: bool,
    /// SEPSTOP of ../../lp/lineenum9vrf.cc (with sepw; 0: off): the pass of a warm LP scans the rows in blocks of
    /// 4,096 from a moving start and ends after the block in which `sepstop` violated rows have been found; the next
    /// pass goes on from the next block.  A pass that finds none has scanned every row.
    pub sepstop: usize,
    /// The Devex rule in the dual simplex of the warm LP.
    pub devex: bool,
}

#[derive(Default, Clone, Copy, Debug)]
pub struct LpStat {
    pub nodes: u64,
    pub full: u64,
    pub look_kill: u64,
    pub look_cut: u64,
    pub lp_nodes: u64,
    pub lp_solves: u64,
    pub lp_warm: u64,
    pub lp_warm_fail: u64,
    pub lp_pivots: u64,
    pub lp_kill: u64,
    pub par_kill: u64,
    pub sib_kill: u64,
    pub lp_fix: u64,
    pub lp_req: u64,
    pub lp_fail: u64,
    pub lp_free: u64,
    pub w_calls: u64,
    pub w_kills: u64,
    pub w_kept: u64,
    pub w_fallback: u64,
    pub w_pivots: u64,
    pub w_retry: u64,
    /// The lookahead: calls, rows passed by their bound, rows with a count over the labels from the bound on, rows
    /// with their exact slack.
    pub la_calls: u64,
    pub la_rows: u64,
    pub la_whi: u64,
    pub la_full: u64,
    /// The skip test after an ended child: tests, and tests that ended the later children.
    pub sk_tests: u64,
    pub sk_ok: u64,
    /// The skip test at the entry of a kept node: tests, and how they were decided (the open weight, the dual of
    /// the node, a dual of an earlier skip test, a dual that ended a node of the depth or of the next depth).
    pub se_tests: u64,
    pub se_w: u64,
    pub se_own: u64,
    pub se_ring: u64,
    pub se_sib: u64,
    /// The separation pass: calls, rows whose bound was above their room, rows found violated.
    pub sep_calls: u64,
    pub sep_cand: u64,
    pub sep_viol: u64,
    /// The hot rows: scans, scans that found a violated row, rows looked at.
    pub hot_calls: u64,
    pub hot_hits: u64,
    pub hot_rows: u64,
    /// The spill: the jobs that this oracle asked to spill.
    pub spills: u64,
    /// The separation pass word by word: words with a row whose room is below the sum of the point, and such rows.
    pub sep_words: u64,
    pub sep_tight: u64,
}

/// What the oracles of one raise share for the spill: the round in the high 32 bits and the number of threads that
/// have no job left in that round in the low 32 bits.
pub struct SpillShared {
    pub state: AtomicU64,
}

impl SpillShared {
    pub fn new() -> Arc<SpillShared> {
        Arc::new(SpillShared { state: AtomicU64::new(0) })
    }
}

pub struct LpOracle {
    opt: LpOpt,
    r: usize,
    nl: usize,
    /// The number of 64-bit words that the labels fill (1 for a plane IP of 63 labels).
    nwl: usize,
    nx: usize,
    kmax: usize,
    elab: Vec<u16>,
    first_el: Vec<u16>,
    ub: Vec<u8>,
    lm: Vec<LMask>,
    cap: Vec<i32>,
    /// Per label: the rows with it, as a bitmap of the rows.
    lb: Vec<Vec<u64>>,
    /// The capacities of the rows by bit planes.
    capp: Planes,
    // the prefix
    /// The number of elements of the prefix in every row, by bit planes.
    cnt: Planes,
    full_at: Vec<Vec<u32>>,
    /// Per depth: the lookahead rows with a need of 1 or more, as arrays: the row, its need, and its mask word by word
    /// (amask[d][q][j] is word q of the mask of the j-th row of depth d).  The need of a row is the number of open
    /// slots minus its room: so many elements outside the row every solution below the node has.  `acc`: scratch.
    arow: Vec<Vec<u32>>,
    aneed: Vec<Vec<i16>>,
    amask: Vec<Vec<Vec<u64>>>,
    acc: Vec<u16>,
    /// Per depth: the row that gave the bound of the lookahead at the last call (u32::MAX: none).
    la_prev: Vec<u32>,
    /// The dual that ended the last node at its own node, and the depth of that node (usize::MAX: none since the
    /// last step down).
    lks: Vec<u32>,
    lky: Vec<i64>,
    lk_d: usize,
    /// The search has come back, to the node of depth after_d, from the child with the element after_u, which a dual
    /// ended (usize::MAX: no).  `skip_round`: the search has come back from a child and has not gone down again, so
    /// a call of `cut` is a call between two children and not the entry of a node.
    after_d: usize,
    after_u: usize,
    skip_round: bool,
    /// suf[p]: the labels from p on.  cumw: scratch of the lookahead.
    suf: Vec<LMask>,
    cumw: Vec<i64>,
    scan_full: bool,
    // the node
    ph: u8,
    pend: Vec<u32>,
    seen: MSet,
    seen_ok: bool,
    u: Vec<u8>,
    sk: Vec<LMask>,
    wtot: i64,
    // the LP
    lp: PackLp,
    col_of: Vec<u16>,
    lab_of: Vec<u16>,
    cu: Vec<f64>,
    wr: Vec<u32>,
    in_w: Vec<bool>,
    lp_rows: Vec<Vec<u16>>,
    lp_b: Vec<f64>,
    x: Vec<f64>,
    y: Vec<f64>,
    xl: Vec<f64>,
    viol: Vec<(f64, u32)>,
    sup: Vec<LMask>,
    tl: Vec<i64>,
    dsup: Vec<Vec<u32>>,
    dy: Vec<Vec<i64>>,
    dvalid: Vec<bool>,
    /// The final LP point of the node of each depth, by label, and the label of the element that led to each depth.
    xs: Vec<Vec<f64>>,
    xval: Vec<bool>,
    last_lab: Vec<u16>,
    /// The final dictionary of the LP of the node of each depth, and scratch of the warm LP.
    wslot: Vec<WarmLp>,
    wpos_b: Vec<i32>,
    wpos_n: Vec<i32>,
    wlabs: Vec<u16>,
    /// The masks of the rows word by word (sw[q][i] is word q of row i), and a count a row of the separation pass.
    sw: Vec<Vec<u64>>,
    /// The separation pass: the units of the point in every row by bit planes, and the bitmap of the rows whose
    /// units are above their room.
    accp: Planes,
    candb: Vec<u64>,
    units: Vec<u16>,
    wlab: Vec<(u16, u8)>,
    sep_start: usize,
    /// The spill: the state shared by the oracles of the raise (None: never spill), the round, whether this thread
    /// said it has no job left in the round, the nodes of the present job, and the nodes a job must have before it
    /// may spill.
    /// Per depth: the nodes, those that the lookahead ended, those that reached the LP, those that the LP kept.
    pub dn: Vec<[u64; 4]>,
    spill_sh: Option<Arc<SpillShared>>,
    sp_round: u64,
    idle_marked: bool,
    job_nodes: u64,
    spill_min: u64,
    /// The hot rows: per depth a ring of rows, its size and its head; per row the depths whose ring holds it (a bit
    /// a depth); per depth the rows that the child dropped from its parent's dictionary.
    hot: Vec<Vec<u32>>,
    hot_n: Vec<usize>,
    hot_h: Vec<usize>,
    hot_in: Vec<u64>,
    wdrop: Vec<Vec<u32>>,
    // per depth: the rows of the final LP of the node (the first rows of the LPs of its children)
    wrd: Vec<Vec<u32>>,
    // per depth: the last duals that ended a node there (his --sibk), as a ring
    ks: Vec<Vec<Vec<u32>>>,
    ky: Vec<Vec<Vec<i64>>>,
    kn: Vec<usize>,
    kh: Vec<usize>,
    /// Per depth: the last four duals that ended the later children of a node of that depth (the skip test).
    sks: Vec<Vec<Vec<u32>>>,
    sky: Vec<Vec<Vec<i64>>>,
    skn: Vec<usize>,
    skh: Vec<usize>,
    pub stat: LpStat,
}

/// The exact value of a dual (rows, weights) at a node: the sum of Y (cap - count), plus for every label with
/// open copies u and T < SC the amount u (SC - T), where T is the sum of the weights of the rows with the label.
/// T of every label goes to tl.
#[allow(clippy::too_many_arguments)]
fn cert_val(rows: &[u32], ys: &[i64], cap: &[i32], cnt: &Planes, lm: &[LMask], s0: &LMask, u: &[u8], tl: &mut [i64]) -> i64 {
    for t in tl.iter_mut() {
        *t = 0;
    }
    let mut b = 0i64;
    for (k, &row) in rows.iter().enumerate() {
        let i = row as usize;
        let y = ys[k];
        b += y * (cap[i] - cnt.get(i)) as i64;
        for (w, &word) in lm[i].iter().enumerate() {
            let mut bits = word & s0[w];
            while bits != 0 {
                let l = 64 * w + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                tl[l] += y;
            }
        }
    }
    for l in 0..u.len() {
        if u[l] > 0 && tl[l] < SCI {
            b += u[l] as i64 * (SCI - tl[l]);
        }
    }
    b
}

/// The value of a dual at a node for the solutions whose next label is lmin at least: as `cert_val`, with the
/// labels below lmin left out.
#[allow(clippy::too_many_arguments)]
fn cert_val_from(rows: &[u32], ys: &[i64], cap: &[i32], cnt: &Planes, lm: &[LMask], s0: &LMask, u: &[u8], tl: &mut [i64], lmin: usize) -> i64 {
    for t in tl.iter_mut() {
        *t = 0;
    }
    let mut b = 0i64;
    for (k, &row) in rows.iter().enumerate() {
        let i = row as usize;
        let y = ys[k];
        b += y * (cap[i] - cnt.get(i)) as i64;
        for (w, &word) in lm[i].iter().enumerate() {
            let mut bits = word & s0[w];
            while bits != 0 {
                let l = 64 * w + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                tl[l] += y;
            }
        }
    }
    for l in lmin..u.len() {
        if u[l] > 0 && tl[l] < SCI {
            b += u[l] as i64 * (SCI - tl[l]);
        }
    }
    b
}

#[inline]
fn lbit(m: &LMask, l: usize) -> bool {
    (m[l >> 6] >> (l & 63)) & 1 == 1
}

impl LpOracle {
    pub fn new(ip: &Ip, opt: LpOpt) -> LpOracle {
        let nl = ip.vecs.len();
        let nx = ip.nx();
        let nr = ip.rows_lab.len();
        let r = ip.r;
        let lm: Vec<LMask> = (0..nr).map(|i| ip.lmask(i)).collect();
        // the capacities as the model of the search has them
        let cap: Vec<i32> = ip.rows_lab.iter().map(|x| x.1.clamp(1, 255) as i32).collect();
        let nwr = (nr + 63) / 64;
        let mut lb: Vec<Vec<u64>> = vec![vec![0u64; nwr]; nl];
        for (i, row) in ip.rows_lab.iter().enumerate() {
            for &l in row.0.iter() {
                lb[l][i >> 6] |= 1u64 << (i & 63);
            }
        }
        let capp = Planes::from_vals(&cap);
        let kmax = ip.ub.iter().copied().max().unwrap_or(0).max(1);
        let nwl0 = (nl + 63) / 64;
        let mut arow: Vec<Vec<u32>> = vec![Vec::new(); r + 2];
        let mut aneed: Vec<Vec<i16>> = vec![Vec::new(); r + 2];
        let mut amask: Vec<Vec<Vec<u64>>> = vec![vec![Vec::new(); nwl0]; r + 2];
        for i in 0..nr {
            if ip.rows_lab[i].2 >= opt.look && (r as i32) - cap[i] >= 1 {
                arow[0].push(i as u32);
                aneed[0].push((r as i32 - cap[i]) as i16);
                for q in 0..nwl0 {
                    amask[0][q].push(lm[i][q]);
                }
            }
        }
        LpOracle {
            opt,
            r,
            nl,
            nwl: (nl + 63) / 64,
            nx,
            kmax,
            elab: ip.elab.iter().map(|&l| l as u16).collect(),
            first_el: ip.first_el.iter().map(|&e| e as u16).collect(),
            ub: ip.ub.iter().map(|&u| u as u8).collect(),
            lm,
            cap,
            lb,
            capp,
            cnt: Planes::new(nr),
            full_at: vec![Vec::new(); r + 2],
            arow,
            aneed,
            amask,
            acc: Vec::new(),
            la_prev: vec![u32::MAX; r + 2],
            lks: Vec::new(),
            lky: Vec::new(),
            lk_d: usize::MAX,
            after_d: usize::MAX,
            after_u: 0,
            skip_round: false,
            suf: {
                let mut v = vec![[0u64; 4]; nl + 1];
                for p in (0..nl).rev() {
                    v[p] = v[p + 1];
                    v[p][p >> 6] |= 1u64 << (p & 63);
                }
                v
            },
            cumw: vec![0; nl + 1],
            scan_full: true,
            ph: 0,
            pend: Vec::new(),
            seen: [0u64; mm334_verified::ip_bits::IW],
            seen_ok: false,
            u: vec![0; nl],
            sk: vec![[0u64; 4]; kmax],
            wtot: 0,
            lp: PackLp::new(),
            col_of: vec![0; nl],
            lab_of: Vec::new(),
            cu: Vec::new(),
            wr: Vec::new(),
            in_w: vec![false; nr],
            lp_rows: Vec::new(),
            lp_b: Vec::new(),
            x: Vec::new(),
            y: Vec::new(),
            xl: vec![0.0; nl],
            viol: Vec::new(),
            sup: vec![[0u64; 4]; kmax],
            tl: vec![0; nl],
            dsup: vec![Vec::new(); r + 2],
            dy: vec![Vec::new(); r + 2],
            dvalid: vec![false; r + 2],
            xs: vec![vec![0.0; nl]; r + 2],
            xval: vec![false; r + 2],
            last_lab: vec![0; r + 2],
            wslot: (0..r + 2)
                .map(|_| {
                    let mut w = WarmLp::default();
                    w.devex = opt.devex;
                    w
                })
                .collect(),
            wpos_b: vec![-1; nl],
            wpos_n: vec![-1; nl],
            wlabs: Vec::new(),
            sw: (0..4).map(|q| (0..nr).map(|i| ip.lmask(i)[q]).collect()).collect(),
            accp: Planes::new(nr),
            candb: vec![0; nwr],
            units: Vec::new(),
            wlab: Vec::new(),
            sep_start: 0,
            dn: vec![[0u64; 4]; r + 2],
            spill_sh: None,
            sp_round: 0,
            idle_marked: false,
            job_nodes: 0,
            spill_min: u64::MAX,
            hot: vec![Vec::new(); r + 2],
            hot_n: vec![0; r + 2],
            hot_h: vec![0; r + 2],
            hot_in: if opt.hotx > 0 { vec![0; nr] } else { Vec::new() },
            wdrop: vec![Vec::new(); r + 2],
            wrd: vec![Vec::new(); r + 2],
            ks: vec![vec![Vec::new(); opt.sibk.max(1)]; r + 2],
            ky: vec![vec![Vec::new(); opt.sibk.max(1)]; r + 2],
            kn: vec![0; r + 2],
            kh: vec![0; r + 2],
            sks: vec![vec![Vec::new(); 4]; r + 2],
            sky: vec![vec![Vec::new(); 4]; r + 2],
            skn: vec![0; r + 2],
            skh: vec![0; r + 2],
            stat: LpStat::default(),
        }
    }

    /// The counts by depth, a line each: depth, nodes, ended by the lookahead, reached the LP, kept by the LP.
    pub fn depth_report(&self) -> String {
        let mut out = String::new();
        for (d, c) in self.dn.iter().enumerate() {
            if c[0] > 0 {
                out.push_str(&format!("depth {} nodes {} lookahead-ended {} at-LP {} LP-kept {}\n", d, c[0], c[1], c[2], c[3]));
            }
        }
        out
    }

    /// The spill: this oracle asks its search to spill a job that has at least min_nodes nodes, when another oracle
    /// of `sh` has no job left in the round.
    pub fn set_spill(&mut self, sh: Arc<SpillShared>, min_nodes: u64) {
        self.spill_sh = Some(sh);
        self.spill_min = min_nodes;
    }

    /// A job starts at the node of the present prefix: every row that is full counts as new there.
    pub fn job_start(&mut self) {
        self.job_nodes = 0;
        self.scan_full = true;
        self.seen_ok = false;
        self.skip_round = false;
        self.after_d = usize::MAX;
        self.lk_d = usize::MAX;
        // no LP of this job has run on the path: no parent's dictionary and no parent's point
        for w in self.wslot.iter_mut() {
            w.valid = false;
        }
        for x in self.xval.iter_mut() {
            *x = false;
        }
    }

    /// The open copies of each label, from the open elements.
    fn load_pool(&mut self, pool: &MSet) {
        if self.seen_ok && self.seen == *pool {
            return;
        }
        self.seen = *pool;
        self.seen_ok = true;
        for x in self.u.iter_mut() {
            *x = 0;
        }
        let mut tot = 0i64;
        for (w, &word) in pool.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let e = 64 * w + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if e < self.nx {
                    self.u[self.elab[e] as usize] += 1;
                    tot += 1;
                }
            }
        }
        self.wtot = tot;
        for k in 0..self.kmax {
            let mut m = [0u64; 4];
            for l in 0..self.nl {
                if self.u[l] as usize > k {
                    m[l >> 6] |= 1u64 << (l & 63);
                }
            }
            self.sk[k] = m;
        }
    }

    /// The open weight outside row i.
    #[inline]
    fn wout(&self, i: usize) -> i64 {
        let m = &self.lm[i];
        let mut w = 0i64;
        for k in 0..self.kmax {
            let s = &self.sk[k];
            for q in 0..self.nwl {
                w += (s[q] & !m[q]).count_ones() as i64;
            }
        }
        w
    }

    /// The greatest label p such that the open weight of the labels from p on outside row i is at least need.
    fn topk(&self, i: usize, need: i64) -> Option<usize> {
        let m = &self.lm[i];
        let mut acc = 0i64;
        for w in (0..self.nwl).rev() {
            let mut ws = 0i64;
            for k in 0..self.kmax {
                ws += (self.sk[k][w] & !m[w]).count_ones() as i64;
            }
            if acc + ws < need {
                acc += ws;
                continue;
            }
            // the greatest bit p of this word with acc + (weight of the bits from p on) >= need
            let (mut lo, mut hi) = (0u32, 63u32);
            while lo < hi {
                let mid = (lo + hi + 1) / 2;
                let mut s = acc;
                for k in 0..self.kmax {
                    s += ((self.sk[k][w] & !m[w]) >> mid).count_ones() as i64;
                }
                if s >= need {
                    lo = mid;
                } else {
                    hi = mid - 1;
                }
            }
            return Some(64 * w + lo as usize);
        }
        None
    }

    /// The lookahead at the node: a row that ends it (kind 1), or the row that bounds the next label most (kind 2).
    /// The next label is at most the label of the element hi - 1.  A row lowers that bound, or ends the node, only
    /// when its open weight outside it from the bound on is below its need.  The row that gave the bound at the last
    /// call of this depth is tried first; then that weight is computed for all rows in one pass over the arrays of
    /// the depth (as prep of ../../lp/lineenum9vrf.cc), from the bound so far on, and the few rows below their need
    /// get their exact bound (`topk`).
    fn lookahead(&mut self, d: usize, hi: usize) -> (u8, u32, u32) {
        let nl = self.nl;
        let nwl = self.nwl;
        let kmax = self.kmax;
        let n = self.arow[d].len();
        self.stat.la_calls += 1;
        self.stat.la_rows += n as u64;
        if n == 0 {
            return (0, 0, 0);
        }
        // the bound from hi: the label of the element hi - 1
        let cur0 = if hi >= 1 && hi <= self.nx { self.elab[hi - 1] as usize } else { nl - 1 };
        let mut cur = cur0;
        let mut best_row = 0u32;
        // the row of the last call: its need is the number of open slots minus its room
        let pr = self.la_prev[d];
        if pr != u32::MAX {
            let i = pr as usize;
            let need = (self.r - d) as i64 - ((self.cap[i] - self.cnt.get(i))) as i64;
            if need >= 1 {
                if let Some(p) = self.topk(i, need) {
                    if p < cur {
                        cur = p;
                        best_row = pr;
                    }
                }
            }
        }
        // the open weight outside every row, from the bound on
        self.acc.clear();
        self.acc.resize(n, 0);
        let sf0 = self.suf[cur];
        let cur1 = cur;
        for q in 0..nwl {
            let mq = &self.amask[d][q];
            for k in 0..kmax {
                let sq = self.sk[k][q] & sf0[q];
                if sq == 0 {
                    continue;
                }
                for (a, &m) in self.acc.iter_mut().zip(mq.iter()) {
                    *a += (sq & !m).count_ones() as u16;
                }
            }
        }
        for idx in 0..n {
            let need = self.aneed[d][idx];
            if self.acc[idx] as i16 >= need {
                continue;
            }
            self.stat.la_whi += 1;
            let row = self.arow[d][idx];
            let i = row as usize;
            let need = need as i64;
            if cur < cur1 {
                // the bound has fallen since the pass: the weight from the new bound on
                let sf = &self.suf[cur];
                let mut whi = 0i64;
                for q in 0..nwl {
                    let o = !self.sw[q][i] & sf[q];
                    for k in 0..kmax {
                        whi += (self.sk[k][q] & o).count_ones() as i64;
                    }
                }
                if whi >= need {
                    continue;
                }
            }
            self.stat.la_full += 1;
            let slack = self.wout(i) - need;
            if slack < 0 {
                self.stat.look_kill += 1;
                self.la_prev[d] = row;
                return (1, row, 0);
            }
            if let Some(p) = self.topk(i, need) {
                if p < cur {
                    cur = p;
                    best_row = row;
                }
            }
        }
        if cur < cur0 {
            self.la_prev[d] = best_row;
            // the next label is at most cur: the next element is at most its last copy
            let l = cur;
            if self.ub[l] > 0 {
                let ue = self.first_el[l] as usize + self.ub[l] as usize - 1;
                if ue + 1 < hi {
                    self.stat.look_cut += 1;
                    return (2, best_row, ue as u32);
                }
            }
        }
        (0, 0, 0)
    }

    /// The exact value of the dual of depth d at the node, with T of every label in tl.
    fn cert_b(&mut self, d: usize) -> i64 {
        cert_val(&self.dsup[d], &self.dy[d], &self.cap, &self.cnt, &self.lm, &self.sk[0], &self.u, &mut self.tl)
    }

    /// Keeps the dual of depth d, which ended a node, for the next nodes of that depth.
    fn sib_rec(&mut self, d: usize) {
        if self.opt.sibk == 0 {
            return;
        }
        let j = self.kh[d];
        self.ks[d][j].clear();
        self.ky[d][j].clear();
        for k in 0..self.dsup[d].len() {
            let (a, b) = (self.dsup[d][k], self.dy[d][k]);
            self.ks[d][j].push(a);
            self.ky[d][j].push(b);
        }
        self.kh[d] = (j + 1) % self.opt.sibk;
        if self.kn[d] < self.opt.sibk {
            self.kn[d] += 1;
        }
    }

    /// The LP of the node.  0: nothing to say.  1: a dual in cb that ends the node.  2: a dual in cb with elements
    /// to drop (cb.fx) or an element that every solution has (the second value).
    fn lp_node(&mut self, d: usize, rem: i64, pool: &MSet, hi: usize, cb: &mut CutBuf) -> (u8, u32) {
        self.stat.lp_nodes += 1;
        cb.dr.clear();
        cb.dy.clear();
        cb.fx.clear();
        self.dvalid[d] = false;
        self.xval[d] = false;
        if self.wtot < rem {
            // not enough open elements: the empty dual shows it
            self.stat.lp_kill += 1;
            return (1, NOEL);
        }
        // the free child: the parent's point minus one unit of the child's label is feasible here
        if self.opt.freex && d > 0 && self.xval[d - 1] {
            let pos = self.last_lab[d] as usize;
            let free = {
                let xp = &self.xs[d - 1];
                xp[pos] >= 1.0 - 1e-9 && xp[..pos].iter().sum::<f64>() <= 1e-9
            };
            if free {
                self.stat.lp_free += 1;
                let (lo, hi2) = self.xs.split_at_mut(d);
                hi2[0].copy_from_slice(&lo[d - 1]);
                hi2[0][pos] -= 1.0;
                if hi2[0][pos] < 1e-9 {
                    hi2[0][pos] = 0.0;
                }
                self.xval[d] = true;
                let (lo, hi2) = self.wrd.split_at_mut(d);
                hi2[0].clear();
                hi2[0].extend_from_slice(&lo[d - 1]);
                if self.opt.warmx && self.wslot[d - 1].valid {
                    // the parent's dictionary with the child's data: its point is the parent's minus one unit
                    self.warm_child(d);
                    let w = &mut self.wslot[d];
                    let mut okw = true;
                    for i in 0..w.m {
                        if !(w.cur[i] >= -1e-7 && (w.ubb[i] >= 1e299 || w.cur[i] <= w.ubb[i] + 1e-7)) {
                            okw = false;
                            break;
                        }
                    }
                    w.valid = okw;
                } else {
                    self.wslot[d].valid = false;
                }
                if !self.dvalid[d - 1] {
                    return (0, NOEL);
                }
                let (lo, hi2) = self.dsup.split_at_mut(d);
                hi2[0].clear();
                hi2[0].extend_from_slice(&lo[d - 1]);
                let (lo, hi2) = self.dy.split_at_mut(d);
                hi2[0].clear();
                hi2[0].extend_from_slice(&lo[d - 1]);
                self.dvalid[d] = true;
                return self.fix_step(d, rem, pool, hi, cb);
            }
        }
        // the dual of the parent's LP may end this node
        if d > 0 && self.dvalid[d - 1] {
            let b = cert_val(&self.dsup[d - 1], &self.dy[d - 1], &self.cap, &self.cnt, &self.lm, &self.sk[0], &self.u, &mut self.tl);
            if b < rem * SCI {
                self.stat.par_kill += 1;
                for k in 0..self.dsup[d - 1].len() {
                    cb.dr.push(self.dsup[d - 1][k]);
                    cb.dy.push(self.dy[d - 1][k] as u64);
                }
                return (1, NOEL);
            }
        }
        // the duals that ended other nodes of this depth, the latest first: one of them may end this node
        for i in 0..self.kn[d] {
            let j = (self.kh[d] + self.opt.sibk - 1 - i) % self.opt.sibk;
            let b = cert_val(&self.ks[d][j], &self.ky[d][j], &self.cap, &self.cnt, &self.lm, &self.sk[0], &self.u, &mut self.tl);
            if b < rem * SCI {
                self.stat.sib_kill += 1;
                for k in 0..self.ks[d][j].len() {
                    cb.dr.push(self.ks[d][j][k]);
                    cb.dy.push(self.ky[d][j][k] as u64);
                }
                return (1, NOEL);
            }
        }
        self.wslot[d].valid = false;
        if self.opt.warmx && d > 0 && self.wslot[d - 1].valid {
            let st = self.lp_warm(d, rem, cb);
            if st == 1 {
                return (1, NOEL);
            }
            if st == 0 {
                if !self.dvalid[d] {
                    return (0, NOEL);
                }
                return self.fix_step(d, rem, pool, hi, cb);
            }
            // trouble: the LP is solved cold
            self.stat.w_fallback += 1;
            self.dvalid[d] = false;
            self.xval[d] = false;
            self.wslot[d].valid = false;
            cb.dr.clear();
            cb.dy.clear();
        }
        // the columns: the labels with an open copy
        self.lab_of.clear();
        self.cu.clear();
        for l in 0..self.nl {
            if self.u[l] > 0 {
                self.col_of[l] = self.lab_of.len() as u16;
                self.lab_of.push(l as u16);
                self.cu.push(self.u[l] as f64);
            }
        }
        let nc = self.lab_of.len();
        // the first rows: those of the dual of the parent, then (inherit) all rows of the parent's final LP; a
        // row whose room covers its open copies is left out
        for &i in self.wr.iter() {
            self.in_w[i as usize] = false;
        }
        self.wr.clear();
        if d > 0 && self.dvalid[d - 1] {
            for pass in 0..2 {
                if pass == 1 && !self.opt.inherit {
                    break;
                }
                let n = if pass == 0 { self.dsup[d - 1].len() } else { self.wrd[d - 1].len() };
                for k in 0..n {
                    let i = if pass == 0 { self.dsup[d - 1][k] } else { self.wrd[d - 1][k] };
                    let iu = i as usize;
                    if self.in_w[iu] {
                        continue;
                    }
                    let mut w = 0i32;
                    for kk in 0..self.kmax {
                        for q in 0..self.nwl {
                            w += (self.lm[iu][q] & self.sk[kk][q]).count_ones() as i32;
                        }
                    }
                    if (self.cap[iu] - self.cnt.get(iu)) < w {
                        self.in_w[iu] = true;
                        self.wr.push(i);
                    }
                }
            }
        }
        let mut round = 0;
        let mut in_lp = 0usize;
        loop {
            round += 1;
            if round > 200 {
                self.stat.lp_fail += 1;
                return (0, NOEL);
            }
            let nw = self.wr.len();
            while self.lp_rows.len() < nw {
                self.lp_rows.push(Vec::new());
            }
            self.lp_b.truncate(in_lp);
            for k in in_lp..nw {
                let i = self.wr[k] as usize;
                self.lp_rows[k].clear();
                self.lp_b.push(((self.cap[i] - self.cnt.get(i))) as f64);
                for (w, &word) in self.lm[i].iter().enumerate() {
                    let mut bits = word & self.sk[0][w];
                    while bits != 0 {
                        let l = 64 * w + bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        self.lp_rows[k].push(self.col_of[l]);
                    }
                }
            }
            // after the first round: the new rows on the last basis, and the dual simplex (his --warmlp)
            let mut solved = false;
            if round > 1 && self.opt.warm {
                for k in in_lp..nw {
                    self.lp.add_row(&self.lp_rows[k], self.lp_b[k]);
                }
                self.lp.iters = 0;
                solved = self.lp.dual_simplex(4 * (nc + nw));
                self.stat.lp_warm += 1;
                if !solved {
                    self.stat.lp_warm_fail += 1;
                }
            }
            if !solved {
                self.stat.lp_solves += 1;
                if !self.lp.solve(nc, &self.lp_rows, nw, &self.lp_b, &self.cu) {
                    self.stat.lp_fail += 1;
                    return (0, NOEL);
                }
            }
            in_lp = nw;
            self.stat.lp_pivots += self.lp.iters as u64;
            let obj = self.lp.z;
            self.lp.primal(&mut self.x);
            self.lp.duals(&mut self.y);
            // the dual in integers: floor(y SC)
            self.dsup[d].clear();
            self.dy[d].clear();
            let mut big = false;
            for k in 0..nw {
                if !(self.y[k] > 0.0) {
                    continue;
                }
                let yd = self.y[k] * SCI as f64;
                if !(yd < 1e12) {
                    big = true;
                    continue;
                }
                let yi = yd.floor() as i64;
                if yi > 0 {
                    self.dsup[d].push(self.wr[k]);
                    self.dy[d].push(yi);
                }
            }
            if obj < rem as f64 - 1e-7 {
                if !big && self.cert_b(d) < rem * SCI {
                    self.stat.lp_kill += 1;
                    for k in 0..self.dsup[d].len() {
                        cb.dr.push(self.dsup[d][k]);
                        cb.dy.push(self.dy[d][k] as u64);
                    }
                    self.sib_rec(d);
                    return (1, NOEL);
                }
                self.stat.lp_fail += 1;
                return (0, NOEL);
            }
            // separation: the rows that the point violates
            for l in 0..self.nl {
                self.xl[l] = 0.0;
            }
            for j in 0..nc {
                let xv = self.x[j];
                if xv > 1e-9 {
                    self.xl[self.lab_of[j] as usize] = xv;
                }
            }
            let sx = self.point_masks();
            self.sep_scan(sx);
            if self.viol.is_empty() {
                if big {
                    return (0, NOEL);
                }
                self.dvalid[d] = true;
                // the rows for the LPs of the children: all, or those with a small slack at the optimum
                self.wrd[d].clear();
                for k in 0..nw {
                    let keep = self.opt.inhtau < 0.0 || {
                        let mut a = 0.0;
                        for &j in self.lp_rows[k].iter() {
                            a += self.x[j as usize];
                        }
                        self.lp_b[k] - a <= self.opt.inhtau
                    };
                    if keep {
                        let i = self.wr[k];
                        self.wrd[d].push(i);
                    }
                }
                self.xs[d].copy_from_slice(&self.xl);
                self.xval[d] = true;
                if self.opt.warmx && self.lp.m == nw {
                    let (lp, lab_of, wr) = (&self.lp, &self.lab_of, &self.wr);
                    self.wslot[d].from_pack(lp, lab_of, wr);
                }
                break;
            }
            if self.viol.len() > self.opt.lpadd {
                let k = self.opt.lpadd;
                self.viol.select_nth_unstable_by(k, |a, b| b.0.partial_cmp(&a.0).unwrap());
                self.viol.truncate(k);
            }
            for k in 0..self.viol.len() {
                let i = self.viol[k].1;
                self.in_w[i as usize] = true;
                self.wr.push(i);
            }
        }
        self.fix_step(d, rem, pool, hi, cb)
    }

    /// The masks of the labels with more than 0, 1, .. units of the point xl, and the sum of the point.
    fn point_masks(&mut self) -> f64 {
        let mut sx = 0.0;
        for m in self.sup.iter_mut() {
            *m = [0u64; 4];
        }
        for l in 0..self.nl {
            let xv = self.xl[l];
            if xv > 1e-9 {
                sx += xv;
                for k in 0..self.kmax {
                    if xv > k as f64 + 1e-9 {
                        self.sup[k][l >> 6] |= 1u64 << (l & 63);
                    }
                }
            } else {
                self.xl[l] = 0.0;
            }
        }
        sx
    }

    /// The separation pass: the rows outside the LP that the point xl violates, with their violation, into `viol`.
    /// In two steps.  First, for all rows at once, the number of units of the point that the row holds (a label with
    /// x above k has k + 1 units or more): the bitmap of the rows of every such label is added, by bit planes, and
    /// the rows whose units are above their room come out as a bitmap (as sepScanBits of
    /// ../../lp/lineenum9vrf.cc).  Then the few rows of that bitmap: a second bound in halves, and the exact load.
    fn sep_scan(&mut self, sx: f64) {
        if self.opt.sepw {
            self.sep_scan_w(sx, false);
            return;
        }
        self.stat.sep_calls += 1;
        self.viol.clear();
        let thr = sx - 1e-7;
        // the units, and the masks hm[k] of the labels with more than k + 1/2
        self.accp.zero();
        let mut hm = [[0u64; 4]; 8];
        let kh = self.kmax.min(8);
        for l in 0..self.nl {
            let xv = self.xl[l];
            if xv > 0.0 {
                for k in 0..self.kmax {
                    if xv > k as f64 + 1e-9 {
                        self.accp.add_bits(&self.lb[l]);
                    }
                }
                for (k, h) in hm.iter_mut().enumerate().take(kh) {
                    if xv > k as f64 + 0.5 + 1e-10 {
                        h[l >> 6] |= 1u64 << (l & 63);
                    }
                }
            }
        }
        sum_gt(&self.accp, &self.cnt, &self.capp, &mut self.candb);
        for w in 0..self.candb.len() {
            let mut bits = self.candb[w];
            while bits != 0 {
                let i = 64 * w + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if i >= self.lm.len() || self.in_w[i] {
                    continue;
                }
                let b = self.cap[i] - self.cnt.get(i);
                if b as f64 >= thr {
                    continue;
                }
                let m = &self.lm[i];
                let mut half = 0u32;
                for h in hm.iter().take(kh) {
                    for q in 0..self.nwl {
                        half += (m[q] & h[q]).count_ones();
                    }
                }
                if self.accp.get(i) + half as i32 <= 2 * b {
                    continue;
                }
                self.stat.sep_cand += 1;
                let mut a = 0.0;
                for (wq, &word) in m.iter().enumerate().take(self.nwl) {
                    let mut lbits = word & self.sup[0][wq];
                    while lbits != 0 {
                        let l = 64 * wq + lbits.trailing_zeros() as usize;
                        lbits &= lbits - 1;
                        a += self.xl[l];
                    }
                }
                if a > b as f64 + 1e-7 {
                    self.stat.sep_viol += 1;
                    self.viol.push((a - b as f64, i as u32));
                }
            }
        }
    }

    /// The separation pass by blocks of 4,096 rows (SEPT of ../../lp/lineenum9vrf.cc).  The load of a row at the
    /// point x is at most half the sum over its labels of the weight w(l) = #{k: x_l > k} + #{k: x_l > k + 1/2}.  For
    /// 64 rows at a time that sum is added up by bit planes, each label once with its weight, and compared with twice
    /// the room of the row; only the rows above it get their exact load.  Only rows with a room below the sum of the
    /// point are counted.  With `may_stop` and `sepstop`, the pass starts at a moving block and ends after the block
    /// in which `sepstop` violated rows were found.  The rows found are those of `sep_scan`.
    fn sep_scan_w(&mut self, sx: f64, may_stop: bool) {
        self.stat.sep_calls += 1;
        self.viol.clear();
        let thr = sx - 1e-7;
        // a row can be violated only when its room is below thr: room <= tc - 1, that is count + tc > cap
        let tc = if thr <= 0.0 { 0u32 } else { thr.ceil().min(300.0) as u32 };
        // the labels of the point with their weights
        self.wlab.clear();
        for l in 0..self.nl {
            let xv = self.xl[l];
            if xv > 0.0 {
                let mut w = 0u8;
                for k in 0..self.kmax {
                    if xv > k as f64 + 1e-9 {
                        w += 1;
                    }
                    if xv > k as f64 + 0.5 + 1e-10 {
                        w += 1;
                    }
                }
                if w > 0 {
                    self.wlab.push((l as u16, w));
                }
            }
        }
        let nr = self.lm.len();
        let nw = self.cnt.nw;
        // blocks of 64 words from a moving start, when the pass may stop early
        let stp = may_stop && self.opt.sepstop > 0 && nw > 64;
        let nb = (nw + 63) / 64;
        let b0 = if stp && self.sep_start < nb { self.sep_start } else { 0 };
        let mut tight = [0u64; 64];
        let mut ps = [[0u64; NS]; 64];
        for kb in 0..nb {
            let blk = (b0 + kb) % nb;
            let w0 = 64 * blk;
            let w1 = (w0 + 64).min(nw);
            let bw = w1 - w0;
            let mut any = 0u64;
            for k in 0..bw {
                let w = w0 + k;
                let t = word_plus_gt(&self.cnt.d[w * NP..w * NP + NP], &self.capp.d[w * NP..w * NP + NP], tc);
                tight[k] = t;
                any |= t;
                ps[k] = [0u64; NS];
            }
            if any != 0 {
                for &(l, wt) in self.wlab.iter() {
                    let lw = &self.lb[l as usize][w0..w1];
                    for k in 0..bw {
                        let c = lw[k] & tight[k];
                        if c == 0 {
                            continue;
                        }
                        let mut wt2 = wt;
                        let mut j = 0;
                        while wt2 != 0 {
                            if wt2 & 1 == 1 {
                                ripple_add_at(&mut ps[k], c, j);
                            }
                            wt2 >>= 1;
                            j += 1;
                        }
                    }
                }
                for k in 0..bw {
                    if tight[k] == 0 {
                        continue;
                    }
                    let w = w0 + k;
                    self.stat.sep_words += 1;
                    let mut bits = word_s2_gt(&ps[k], &self.cnt.d[w * NP..w * NP + NP], &self.capp.d[w * NP..w * NP + NP]) & tight[k];
                    while bits != 0 {
                        let sh = bits.trailing_zeros() as usize;
                        let i = 64 * w + sh;
                        bits &= bits - 1;
                        if i >= nr || self.in_w[i] {
                            continue;
                        }
                        let b = self.cap[i] - self.cnt.get(i);
                        if b as f64 >= thr {
                            continue;
                        }
                        self.stat.sep_cand += 1;
                        let a = self.load_of(i);
                        if a > b as f64 + 1e-7 {
                            self.stat.sep_viol += 1;
                            self.viol.push((a - b as f64, i as u32));
                        }
                    }
                }
            }
            if stp && self.viol.len() >= self.opt.sepstop {
                self.sep_start = (blk + 1) % nb;
                return;
            }
        }
    }

    /// The exact load of row i at the point xl.
    #[inline]
    fn load_of(&self, i: usize) -> f64 {
        let m = &self.lm[i];
        let mut a = 0.0;
        for (wq, &word) in m.iter().enumerate().take(self.nwl) {
            let mut lbits = word & self.sup[0][wq];
            while lbits != 0 {
                let l = 64 * wq + lbits.trailing_zeros() as usize;
                lbits &= lbits - 1;
                a += self.xl[l];
            }
        }
        a
    }

    /// Row r entered an LP of depth d: it goes into the ring of that depth.
    fn hot_add(&mut self, d: usize, r: u32) {
        let n = self.opt.hotx;
        if n == 0 || d >= 64 {
            return;
        }
        let bit = 1u64 << d;
        if self.hot_in[r as usize] & bit != 0 {
            return;
        }
        if self.hot[d].len() < n {
            self.hot[d].resize(n, 0);
        }
        let h = self.hot_h[d];
        if self.hot_n[d] == n {
            let old = self.hot[d][h] as usize;
            self.hot_in[old] &= !bit;
        } else {
            self.hot_n[d] += 1;
        }
        self.hot[d][h] = r;
        self.hot_in[r as usize] |= bit;
        self.hot_h[d] = (h + 1) % n;
    }

    /// The hot rows of depth d that the point xl violates, into `viol`: the rows that the child dropped from its
    /// parent's dictionary, then the ring.
    fn hot_scan(&mut self, d: usize, sx: f64) {
        self.stat.hot_calls += 1;
        let thr = sx - 1e-7;
        for k in 0..self.wdrop[d].len() {
            let r = self.wdrop[d][k];
            let i = r as usize;
            if self.in_w[i] {
                continue;
            }
            let b = self.cap[i] - self.cnt.get(i);
            if b as f64 >= thr {
                continue;
            }
            self.stat.hot_rows += 1;
            let a = self.load_of(i);
            if a > b as f64 + 1e-7 {
                self.viol.push((a - b as f64, r));
            }
        }
        let nd = self.viol.len();
        if d < 64 {
            for k in 0..self.hot_n[d] {
                let r = self.hot[d][k];
                let i = r as usize;
                if self.in_w[i] {
                    continue;
                }
                let b = self.cap[i] - self.cnt.get(i);
                if b as f64 >= thr {
                    continue;
                }
                self.stat.hot_rows += 1;
                let a = self.load_of(i);
                if a > b as f64 + 1e-7 && !self.viol[..nd].iter().any(|v| v.1 == r) {
                    self.viol.push((a - b as f64, r));
                }
            }
        }
        if !self.viol.is_empty() {
            self.stat.hot_hits += 1;
        }
    }

    /// Is the row not implied by the bounds of its labels: its room is below the open copies of its labels.
    fn nonred(&self, i: usize) -> bool {
        let mut w = 0i32;
        for kk in 0..self.kmax {
            for q in 0..self.nwl {
                w += (self.lm[i][q] & self.sk[kk][q]).count_ones() as i32;
            }
        }
        (self.cap[i] - self.cnt.get(i)) < w
    }

    /// The dictionary of the node of depth d from that of its parent: the parent's, with the child's data (warmChild
    /// of ../../lp/lineenum9vrf.cc).  One element of the label `last_lab[d]` was taken: the rows with it have one
    /// unit less room; the bounds of the labels are the open copies now; the labels without a copy leave, and so do
    /// the rows with a basic slack that is large or that the bounds imply.
    fn warm_child(&mut self, d: usize) {
        let pos = self.last_lab[d] as usize;
        self.wdrop[d].clear();
        let (lo, hi) = self.wslot.split_at_mut(d);
        let w = &mut hi[0];
        w.copy_from(&lo[d - 1]);
        let has = |i: u32| (self.lm[(i - SLK) as usize][pos >> 6] >> (pos & 63)) & 1 == 1;
        for j in 0..w.n {
            let v = w.nv[j];
            if v < SLK {
                w.col_set_ub(j, self.u[v as usize] as f64);
            } else if has(v) {
                w.col_rhs(j, -1.0);
            }
        }
        for i in 0..w.m {
            let v = w.b[i];
            if v < SLK {
                w.ubb[i] = self.u[v as usize] as f64;
            } else if has(v) {
                w.cur[i] -= 1.0;
            }
        }
        for j in (0..w.n).rev() {
            if w.nv[j] < SLK && w.ubn[j] == 0.0 {
                w.del_col(j);
            }
        }
        for i in (0..w.m).rev() {
            let v = w.b[i];
            if v >= SLK {
                let r = (v - SLK) as usize;
                let mut wsum = 0i32;
                for kk in 0..self.kmax {
                    for q in 0..self.nwl {
                        wsum += (self.lm[r][q] & self.sk[kk][q]).count_ones() as i32;
                    }
                }
                let nr = (self.cap[r] - self.cnt.get(r)) < wsum;
                if w.cur[i] > self.opt.wtau || !nr {
                    if nr && self.opt.hotx > 0 {
                        self.wdrop[d].push(r as u32);
                    }
                    w.del_row(i);
                }
            }
        }
    }

    /// The dual of the dictionary of depth d in integers, into dsup[d] and dy[d].  False: a weight is too large.
    fn warm_duals(&mut self, d: usize) -> bool {
        self.dsup[d].clear();
        self.dy[d].clear();
        let w = &self.wslot[d];
        let mut big = false;
        for j in 0..w.n {
            let v = w.nv[j];
            if v < SLK {
                continue;
            }
            let y = -w.d[j];
            if !(y > 0.0) {
                continue;
            }
            let yd = y * SCI as f64;
            if !(yd < 1e12) {
                big = true;
                continue;
            }
            let yi = yd.floor() as i64;
            if yi > 0 {
                self.dsup[d].push(v - SLK);
                self.dy[d].push(yi);
            }
        }
        !big
    }

    /// The LP of the node from the dictionary of its parent (lpWarm of ../../lp/lineenum9vrf.cc).  1: a dual ends the
    /// node (it is in cb); 0: the node stays (its dual, its point, its rows and its dictionary are kept); -1:
    /// trouble, the caller solves the LP cold.
    fn lp_warm(&mut self, d: usize, rem: i64, cb: &mut CutBuf) -> i32 {
        self.warm_child(d);
        self.wslot[d].valid = false;
        self.stat.w_calls += 1;
        let pos = self.last_lab[d] as u32;
        for &i in self.wr.iter() {
            self.in_w[i as usize] = false;
        }
        self.wr.clear();
        {
            let w = &self.wslot[d];
            for j in 0..w.n {
                if w.nv[j] >= SLK {
                    let r = w.nv[j] - SLK;
                    self.in_w[r as usize] = true;
                    self.wr.push(r);
                }
            }
            for i in 0..w.m {
                if w.b[i] >= SLK {
                    let r = w.b[i] - SLK;
                    self.in_w[r as usize] = true;
                    self.wr.push(r);
                }
            }
        }
        let wxi = self.opt.wxi;
        if wxi > 0.0 {
            self.wslot[d].perturb((d as u32) * 131 + pos, wxi);
        }
        let stop = rem as f64 - if wxi > 0.0 { 1000.0 * wxi } else { 1e-7 };
        for _round in 0..200 {
            let p0 = self.wslot[d].pivots;
            let lim = 4 * (self.wslot[d].n + self.wslot[d].m) + 50;
            let ok = self.wslot[d].dual_simplex(lim, stop);
            self.stat.w_pivots += self.wslot[d].pivots - p0;
            if !ok {
                return -1;
            }
            if self.wslot[d].stopped_early {
                if self.warm_duals(d) && self.cert_b(d) < rem * SCI {
                    self.stat.w_kills += 1;
                    for k in 0..self.dsup[d].len() {
                        cb.dr.push(self.dsup[d][k]);
                        cb.dy.push(self.dy[d][k] as u64);
                    }
                    self.sib_rec(d);
                    return 1;
                }
                // on to the optimum; the point decides below
                self.stat.w_retry += 1;
                let p0 = self.wslot[d].pivots;
                let lim = 4 * (self.wslot[d].n + self.wslot[d].m) + 50;
                let ok = self.wslot[d].dual_simplex(lim, -1e300);
                self.stat.w_pivots += self.wslot[d].pivots - p0;
                if !ok {
                    return -1;
                }
            }
            // a primal feasible optimum: the point by label
            for l in 0..self.nl {
                self.xl[l] = 0.0;
            }
            {
                let w = &self.wslot[d];
                for j in 0..w.n {
                    let v = w.nv[j];
                    if v < SLK && w.at_u[j] {
                        self.xl[v as usize] = w.ubn[j];
                    }
                }
                for i in 0..w.m {
                    let v = w.b[i];
                    if v < SLK {
                        self.xl[v as usize] = w.cur[i];
                    }
                }
            }
            let sx = self.point_masks();
            if (sx - self.wslot[d].z).abs() > (if wxi > 0.0 { 1e-4 } else { 1e-6 }) {
                return -1;
            }
            if sx < rem as f64 - 1e-7 {
                // feasible for the rows of the dictionary, but below the open slots
                if self.warm_duals(d) && self.cert_b(d) < rem * SCI {
                    self.stat.w_kills += 1;
                    for k in 0..self.dsup[d].len() {
                        cb.dr.push(self.dsup[d][k]);
                        cb.dy.push(self.dy[d][k] as u64);
                    }
                    self.sib_rec(d);
                    return 1;
                }
                return -1;
            }
            self.viol.clear();
            if self.opt.hotx > 0 {
                self.hot_scan(d, sx);
            }
            if self.viol.is_empty() {
                if self.opt.sepw {
                    self.sep_scan_w(sx, true);
                } else {
                    self.sep_scan(sx);
                }
            }
            if self.viol.is_empty() {
                self.dvalid[d] = self.warm_duals(d);
                self.xs[d].copy_from_slice(&self.xl);
                self.xval[d] = true;
                let (wr, wrd) = (&self.wr, &mut self.wrd[d]);
                wrd.clear();
                wrd.extend_from_slice(wr);
                self.wslot[d].valid = true;
                self.stat.w_kept += 1;
                return 0;
            }
            if self.viol.len() > self.opt.lpadd {
                let k = self.opt.lpadd;
                self.viol.select_nth_unstable_by(k, |a, b| b.0.partial_cmp(&a.0).unwrap());
                self.viol.truncate(k);
            }
            for l in 0..self.nl {
                self.wpos_b[l] = -1;
                self.wpos_n[l] = -1;
            }
            {
                let w = &self.wslot[d];
                for j in 0..w.n {
                    if w.nv[j] < SLK {
                        self.wpos_n[w.nv[j] as usize] = j as i32;
                    }
                }
                for i in 0..w.m {
                    if w.b[i] < SLK {
                        self.wpos_b[w.b[i] as usize] = i as i32;
                    }
                }
            }
            for k in 0..self.viol.len() {
                let r = self.viol[k].1;
                let ru = r as usize;
                self.in_w[ru] = true;
                self.wr.push(r);
                self.wlabs.clear();
                for (wi, &word) in self.lm[ru].iter().enumerate().take(self.nwl) {
                    let mut bits = word & self.sk[0][wi];
                    while bits != 0 {
                        let l = 64 * wi + bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        self.wlabs.push(l as u16);
                    }
                }
                let rhs = (self.cap[ru] - self.cnt.get(ru)) as f64;
                let (w, labs, pb, pn) = (&mut self.wslot[d], &self.wlabs, &self.wpos_b, &self.wpos_n);
                w.add_row(SLK + r, labs, rhs, pb, pn);
                self.hot_add(d, r);
            }
        }
        -1
    }

    /// The skip test at the entry of a kept node (skipAbove of ../../lp/lineenum9vrf.cc).  The LP point of the node
    /// starts at the label l1.  When a dual shows that the labels above l1 cannot fill the open slots, every
    /// solution takes a label up to l1 next: the answer is that bound (kind 5) with the dual.  Tried: the open
    /// weight above l1, the duals of earlier skip tests of this depth, and the last dual that ended a node of the
    /// next depth.  (The unverified search also tries the dual of the node and the other kept duals: here they
    /// decided 1 test in 10 of those that the others decided, for an evaluation each.)
    fn skip_entry(&mut self, d: usize, rem: i64, hi: usize, cb: &mut CutBuf) -> (u8, u32, u32) {
        let nl = self.nl;
        let lmax = if hi >= 1 && hi <= self.nx { self.elab[hi - 1] as usize } else { nl - 1 };
        let mut l1 = 0;
        while l1 < lmax && self.xs[d][l1] <= 1e-9 {
            l1 += 1;
        }
        if l1 >= lmax {
            return (0, 0, 0);
        }
        let mut wabove = 0i64;
        for l in l1 + 1..=lmax {
            wabove += self.u[l] as i64;
        }
        if wabove == 0 {
            return (0, 0, 0);
        }
        let ue = self.first_el[l1] as usize + self.ub[l1] as usize;
        if ue == 0 || ue >= hi {
            return (0, 0, 0);
        }
        let ue = ue - 1;
        self.stat.se_tests += 1;
        cb.dr.clear();
        cb.dy.clear();
        cb.fx.clear();
        let need = rem * SCI;
        // the open weight above l1 (all labels above it, not only those up to lmax: the bound of the dual counts them)
        let mut wall = 0i64;
        for l in l1 + 1..nl {
            wall += self.u[l] as i64;
        }
        if wall < rem {
            self.stat.se_w += 1;
            return (5, 0, ue as u32);
        }
        let lmin = l1 + 1;
        for i in 0..self.skn[d] {
            let j = (self.skh[d] + 4 - 1 - i) % 4;
            let b = cert_val_from(&self.sks[d][j], &self.sky[d][j], &self.cap, &self.cnt, &self.lm, &self.sk[0], &self.u, &mut self.tl, lmin);
            if b < need {
                self.stat.se_ring += 1;
                for k in 0..self.sks[d][j].len() {
                    cb.dr.push(self.sks[d][j][k]);
                    cb.dy.push(self.sky[d][j][k] as u64);
                }
                return (5, 0, ue as u32);
            }
        }
        let sibk = self.opt.sibk;
        for dd in [d + 1] {
            if sibk == 0 || dd >= self.ks.len() {
                continue;
            }
            for i in 0..self.kn[dd].min(1) {
                let j = (self.kh[dd] + sibk - 1 - i) % sibk;
                let b = cert_val_from(&self.ks[dd][j], &self.ky[dd][j], &self.cap, &self.cnt, &self.lm, &self.sk[0], &self.u, &mut self.tl, lmin);
                if b < need {
                    self.stat.se_sib += 1;
                    for k in 0..self.ks[dd][j].len() {
                        cb.dr.push(self.ks[dd][j][k]);
                        cb.dy.push(self.ky[dd][j][k] as u64);
                    }
                    if dd == d + 1 {
                        // kept for the next tests of this depth
                        let jj = self.skh[d];
                        let (ksd, kyd) = (self.ks[dd][j].clone(), self.ky[dd][j].clone());
                        self.sks[d][jj] = ksd;
                        self.sky[d][jj] = kyd;
                        self.skh[d] = (jj + 1) % 4;
                        if self.skn[d] < 4 {
                            self.skn[d] += 1;
                        }
                    }
                    return (5, 0, ue as u32);
                }
            }
        }
        (0, 0, 0)
    }

    /// The node stays: the fixing step and the required label from its dual (the dual of its final LP, or of its
    /// parent's for a free child).
    fn fix_step(&mut self, d: usize, rem: i64, pool: &MSet, hi: usize, cb: &mut CutBuf) -> (u8, u32) {
        let b = self.cert_b(d);
        let gap = b - rem * SCI;
        if gap < 0 {
            // the dual ends the node after all
            self.stat.lp_kill += 1;
            for k in 0..self.dsup[d].len() {
                cb.dr.push(self.dsup[d][k]);
                cb.dy.push(self.dy[d][k] as u64);
            }
            return (1, NOEL);
        }
        // his lpFix.  With T above SC a solution has at most km = gap / (T - SC) copies of the label: the open copies
        // from the km-th on are dropped.  With T below SC it has at least u - gap / (SC - T) copies: when that is 1 or
        // more, every solution has the first open copy, and the least such label bounds the next element.
        let mut req = NOEL;
        let mut req_done = false;
        for l in 0..self.nl {
            let ul = self.u[l] as i64;
            if ul == 0 {
                continue;
            }
            let t = self.tl[l];
            if t > SCI {
                let km = gap / (t - SCI);
                if km < ul {
                    let mut j = 0i64;
                    for e in self.first_el[l] as usize..self.first_el[l] as usize + self.ub[l] as usize {
                        if (pool[e >> 6] >> (e & 63)) & 1 == 1 {
                            if j >= km {
                                cb.fx.push(e as u16);
                            }
                            j += 1;
                        }
                    }
                }
            } else if t < SCI && !req_done && gap < ul * (SCI - t) {
                req_done = true;
                for e in self.first_el[l] as usize..self.first_el[l] as usize + self.ub[l] as usize {
                    if (pool[e >> 6] >> (e & 63)) & 1 == 1 {
                        if e + 1 < hi {
                            req = e as u32;
                        }
                        break;
                    }
                }
            }
        }
        if cb.fx.is_empty() && req == NOEL {
            return (0, NOEL);
        }
        if !cb.fx.is_empty() {
            self.stat.lp_fix += 1;
        }
        if req != NOEL {
            self.stat.lp_req += 1;
        }
        for k in 0..self.dsup[d].len() {
            cb.dr.push(self.dsup[d][k]);
            cb.dy.push(self.dy[d][k] as u64);
        }
        (2, req)
    }
}

impl IpOracle for LpOracle {
    fn enter(&mut self, d: usize, u: usize, _pool: &MSet) {
        self.ph = 0;
        self.seen_ok = false;
        self.lk_d = usize::MAX;
        self.after_d = usize::MAX;
        self.skip_round = false;
        if d + 1 >= self.r {
            // the last slot: a leaf needs nothing
            return;
        }
        let l = self.elab[u] as usize;
        self.last_lab[d + 1] = l as u16;
        self.xval[d + 1] = false;
        // one more element in every row with the label; the rows that are full now
        self.full_at[d + 1].clear();
        self.cnt.add_bits(&self.lb[l]);
        rows_eq(&self.cnt, &self.capp, &self.lb[l], &mut self.full_at[d + 1]);
        // the lookahead rows of the child: one slot less is open, one more element in the rows with l.  The slack
        // of a row at the child is at least its slack at the parent, plus 1, minus the open weight that goes (the need
        // falls by 1, or the new element is inside the row and its unit is not weight outside it)
        {
            let (rl, rh) = self.arow.split_at_mut(d + 1);
            let (nl_, nh) = self.aneed.split_at_mut(d + 1);
            let (ml, mh) = self.amask.split_at_mut(d + 1);
            let (srow, sneed, smask) = (&rl[d], &nl_[d], &ml[d]);
            let (drow, dneed, dmask) = (&mut rh[0], &mut nh[0], &mut mh[0]);
            let n = srow.len();
            drow.clear();
            drow.resize(n, 0);
            dneed.clear();
            dneed.resize(n, 0);
            // the needs first: the place of every row that stays
            let wl = &smask[l >> 6];
            let sh = l & 63;
            let mut j = 0usize;
            for idx in 0..n {
                let nd = sneed[idx] - 1 + ((wl[idx] >> sh) & 1) as i16;
                drow[j] = srow[idx];
                dneed[j] = nd;
                j += (nd >= 1) as usize;
            }
            drow.truncate(j);
            dneed.truncate(j);
            for q in 0..self.nwl {
                let (sm, dm) = (&smask[q], &mut dmask[q]);
                dm.clear();
                dm.resize(n, 0);
                let mut j2 = 0usize;
                for idx in 0..n {
                    let nd = sneed[idx] - 1 + ((wl[idx] >> sh) & 1) as i16;
                    dm[j2] = sm[idx];
                    j2 += (nd >= 1) as usize;
                }
                dm.truncate(j);
            }
        }
        self.dvalid[d + 1] = false;
    }

    fn leave(&mut self, d: usize, u: usize) {
        self.seen_ok = false;
        // every call of `cut` from now to the next step down is a call between two children of a node
        self.skip_round = true;
        // a dual ended the child at its own node: the next call at this depth may try it for the later children
        if self.opt.skipx && self.lk_d == d + 1 {
            self.after_d = d;
            self.after_u = u;
        } else {
            self.after_d = usize::MAX;
        }
        self.lk_d = usize::MAX;
        if d + 1 >= self.r {
            return;
        }
        let l = self.elab[u] as usize;
        self.cnt.sub_bits(&self.lb[l]);
    }

    fn cut(&mut self, set: &Vec<u16>, pool: &MSet, hi: usize, round: usize, cb: &mut CutBuf) -> (u8, u32, u32) {
        let d = set.len();
        let rem = (self.r - d) as i64;
        if round == 0 && self.after_d == d {
            // a call between two children, after a child that a dual ended
            self.after_d = usize::MAX;
            let l = self.elab[self.after_u] as usize;
            let ue = self.first_el[l] as usize + self.ub[l] as usize - 1;
            if ue + 1 >= hi {
                return (0, 0, 0);
            }
            self.load_pool(pool);
            self.stat.sk_tests += 1;
            let b = cert_val_from(&self.lks, &self.lky, &self.cap, &self.cnt, &self.lm, &self.sk[0], &self.u, &mut self.tl, l + 1);
            if b < rem * SCI {
                self.stat.sk_ok += 1;
                cb.dr.clear();
                cb.dy.clear();
                cb.fx.clear();
                for k in 0..self.lks.len() {
                    cb.dr.push(self.lks[k]);
                    cb.dy.push(self.lky[k] as u64);
                }
                let j = self.skh[d];
                self.sks[d][j].clear();
                self.sky[d][j].clear();
                self.sks[d][j].extend_from_slice(&self.lks);
                self.sky[d][j].extend_from_slice(&self.lky);
                self.skh[d] = (j + 1) % 4;
                if self.skn[d] < 4 {
                    self.skn[d] += 1;
                }
                return (5, 0, ue as u32);
            }
            return (0, 0, 0);
        }
        if self.skip_round {
            // a call between two children with nothing to try: the node was treated at its entry
            self.after_d = usize::MAX;
            return (0, 0, 0);
        }
        if round == 0 {
            self.stat.nodes += 1;
            self.job_nodes += 1;
            if d < self.dn.len() {
                self.dn[d][0] += 1;
            }
            self.ph = 0;
            self.pend.clear();
            if self.scan_full {
                self.scan_full = false;
                rows_ge(&self.cnt, &self.capp, self.lm.len(), &mut self.pend);
            } else {
                for k in 0..self.full_at[d].len() {
                    self.pend.push(self.full_at[d][k]);
                }
            }
        }
        self.load_pool(pool);
        if self.ph == 0 {
            while let Some(row) = self.pend.pop() {
                let m = &self.lm[row as usize];
                let s = &self.sk[0];
                if (m[0] & s[0]) | (m[1] & s[1]) | (m[2] & s[2]) | (m[3] & s[3]) != 0 {
                    self.stat.full += 1;
                    return (3, row, 0);
                }
            }
            self.ph = 1;
        }
        if rem <= 1 {
            return (0, 0, 0);
        }
        if self.ph == 1 {
            self.ph = 2;
            let c = self.lookahead(d, hi);
            if c.0 == 1 && d < self.dn.len() {
                self.dn[d][1] += 1;
            }
            if c.0 != 0 {
                return c;
            }
        }
        if self.ph == 2 {
            self.ph = 4;
            if d >= self.opt.lpmin && d <= self.opt.lpmax {
                if d < self.dn.len() {
                    self.dn[d][2] += 1;
                }
                let (kind, req) = self.lp_node(d, rem, pool, hi, cb);
                if kind != 1 && d < self.dn.len() {
                    self.dn[d][3] += 1;
                }
                if kind == 1 {
                    // the dual that ends this node, for the test at the parent
                    self.lks.clear();
                    self.lky.clear();
                    for k in 0..cb.dr.len() {
                        self.lks.push(cb.dr[k]);
                        self.lky.push(cb.dy[k] as i64);
                    }
                    self.lk_d = d;
                    return (4, 0, NOEL);
                }
                if kind == 2 {
                    if !cb.fx.is_empty() {
                        self.ph = 3;
                    }
                    return (4, 0, req);
                }
            }
        }
        if self.ph == 3 {
            // after a fixing step: the lookahead again
            self.ph = 4;
            let c = self.lookahead(d, hi);
            if c.0 != 0 {
                return c;
            }
        }
        if self.ph == 4 {
            self.ph = 5;
            if self.opt.skipx && self.xval[d] {
                let c = self.skip_entry(d, rem, hi, cb);
                if c.0 != 0 {
                    return c;
                }
            }
        }
        (0, 0, 0)
    }

    fn violated(&mut self, _set: &Vec<u16>) -> u32 {
        u32::MAX
    }

    fn start(&mut self, _set: &Vec<u16>, _pool: &MSet) {
        self.job_start();
    }

    fn spill(&mut self, d: usize) -> bool {
        // only a job that has run a while, and not near the leaves (the jobs that come back would be tiny)
        if self.job_nodes < self.spill_min || d + 3 > self.r {
            return false;
        }
        let Some(sh) = &self.spill_sh else {
            return false;
        };
        let v = sh.state.load(Ordering::Relaxed);
        let yes = (v >> 32) == self.sp_round && (v & 0xffff_ffff) > 0;
        if yes {
            self.stat.spills += 1;
        }
        yes
    }

    fn idle(&mut self) {
        if self.idle_marked {
            return;
        }
        self.idle_marked = true;
        if let Some(sh) = &self.spill_sh {
            let mut v = sh.state.load(Ordering::Relaxed);
            loop {
                let nv = if (v >> 32) == self.sp_round { v + 1 } else { (self.sp_round << 32) | 1 };
                match sh.state.compare_exchange_weak(v, nv, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => break,
                    Err(x) => v = x,
                }
            }
        }
    }

    fn begin(&mut self, round: usize) {
        // round + 1: the state starts at round 0 with no idle thread
        self.sp_round = round as u64 + 1;
        self.idle_marked = false;
    }
}
