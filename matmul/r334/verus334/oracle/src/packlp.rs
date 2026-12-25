//! The LP of a node: max sum x_j  s.t.  sum of x_j over the columns of row i <= b_i (b_i >= 0),  0 <= x_j <= u_j.
//!
//! A port of `PackLPF` of ../../lp/packlp_fast.h to safe Rust: `solve` (a bounded primal simplex on a dense
//! dictionary kept by columns), `add_row` and `dual_simplex` (a row more on the last basis, and the dual simplex that
//! makes it feasible again), `primal` and `duals`.  That file is our rewrite of packlp.h of the B334 search programs of
//! T. S. Tomar (https://github.com/tejasvi/rank444-f2, release v1.1, doi:10.5281/zenodo.23761132), Apache License
//! 2.0.  Nothing here is trusted: verified code checks every dual that comes from this solver.

const INF: f64 = 1e300;
const EPS: f64 = 1e-9;
const PIV: f64 = 1e-9;
const DPIV: f64 = 1e-7;

#[derive(Default)]
pub struct PackLp {
    pub n: usize,
    pub m: usize,
    ms: usize,
    a: Vec<f64>,
    cur: Vec<f64>,
    d: Vec<f64>,
    ubv: Vec<f64>,
    ubb: Vec<f64>,
    fcol: Vec<f64>,
    lim: Vec<f64>,
    b: Vec<usize>,
    nv: Vec<usize>,
    at_u: Vec<bool>,
    pub z: f64,
    pub iters: usize,
    rowbuf: Vec<f64>,
    pos_n: Vec<usize>,
    pos_b: Vec<usize>,
}

impl PackLp {
    pub fn new() -> PackLp {
        PackLp::default()
    }

    /// Solves the LP with n columns, the rows `rows[..m]` (lists of columns) with right sides b, and the upper
    /// bounds u.  False: no result (a negative right side, too many steps, or a pivot that is too small).
    pub fn solve(&mut self, n: usize, rows: &[Vec<u16>], m: usize, b: &[f64], u: &[f64]) -> bool {
        self.n = n;
        self.m = m;
        self.iters = 0;
        self.z = 0.0;
        self.ms = m + 16;
        let ms = self.ms;
        self.a.clear();
        self.a.resize(ms * n, 0.0);
        self.cur.clear();
        self.cur.resize(m, 0.0);
        self.d.clear();
        self.d.resize(n, 1.0);
        self.ubv.clear();
        self.ubv.resize(n + m, INF);
        self.ubb.clear();
        self.ubb.resize(m, INF);
        self.fcol.clear();
        self.fcol.resize(m, 0.0);
        self.lim.clear();
        self.lim.resize(m, 0.0);
        self.b.clear();
        self.b.resize(m, 0);
        self.nv.clear();
        self.nv.resize(n, 0);
        self.at_u.clear();
        self.at_u.resize(n, false);
        for j in 0..n {
            self.nv[j] = j;
            self.ubv[j] = u[j];
        }
        for i in 0..m {
            self.b[i] = n + i;
            self.cur[i] = b[i];
            if b[i] < -EPS {
                return false;
            }
            for &j in rows[i].iter() {
                self.a[j as usize * ms + i] = 1.0;
            }
        }
        let max_it = 50 * (n + m) + 100;
        let mut degen = 0usize;
        loop {
            self.iters += 1;
            if self.iters > max_it {
                return false;
            }
            let bland = degen > 50;
            let mut s = usize::MAX;
            let mut dir = 0i32;
            let mut best = 0.0f64;
            for j in 0..n {
                let dj = self.d[j];
                let dj_dir = if !self.at_u[j] && dj > EPS {
                    1
                } else if self.at_u[j] && dj < -EPS {
                    -1
                } else {
                    0
                };
                if dj_dir == 0 {
                    continue;
                }
                if bland {
                    if s == usize::MAX || self.nv[j] < self.nv[s] {
                        s = j;
                        dir = dj_dir;
                    }
                } else if dj.abs() > best {
                    best = dj.abs();
                    s = j;
                    dir = dj_dir;
                }
            }
            if s == usize::MAX {
                break;
            }
            let dirf = dir as f64;
            let ub_s = self.ubv[self.nv[s]];
            let mut tmax = if ub_s < INF { ub_s } else { INF };
            let mut r = usize::MAX;
            let mut to_upper = false;
            {
                // the ratio test in two passes: the limit of every row without a branch, then the scan in row order
                let col = &self.a[s * ms..s * ms + m];
                let (cur, ubb, lim) = (&self.cur[..m], &self.ubb[..m], &mut self.lim[..m]);
                for (((l, &a), &ci), &ubi) in lim.iter_mut().zip(col.iter()).zip(cur.iter()).zip(ubb.iter()) {
                    // most entries of a column are 0: the division only for a row that limits the step
                    let c = -a * dirf;
                    let v = if c < -PIV {
                        ci / (-c)
                    } else if c > PIV && ubi < INF {
                        (ubi - ci) / c
                    } else {
                        f64::INFINITY
                    };
                    *l = if v < 0.0 { 0.0 } else { v };
                }
                let bb = &self.b[..m];
                let mut hi = tmax + 1e-12;
                let mut i0 = 0;
                while i0 < m {
                    let i1 = (i0 + 8).min(m);
                    let mut mn = lim[i0];
                    for &v in lim[i0 + 1..i1].iter() {
                        mn = if v < mn { v } else { mn };
                    }
                    if mn <= hi {
                        for i in i0..i1 {
                            let lv = lim[i];
                            if lv < tmax - 1e-12 || (lv <= tmax + 1e-12 && r != usize::MAX && bb[i] < bb[r]) {
                                tmax = lv;
                                r = i;
                                to_upper = -col[i] * dirf > 0.0;
                                hi = tmax + 1e-12;
                            }
                        }
                    }
                    i0 = i1;
                }
            }
            if tmax >= INF {
                return false;
            }
            degen = if tmax <= 1e-12 { degen + 1 } else { 0 };
            {
                let col = &self.a[s * ms..s * ms + m];
                let step = dirf * tmax;
                for (c, &a) in self.cur[..m].iter_mut().zip(col.iter()) {
                    *c += -a * step;
                }
            }
            self.z += self.d[s] * dirf * tmax;
            let entering_val = (if self.at_u[s] { ub_s } else { 0.0 }) + dirf * tmax;
            if r == usize::MAX {
                self.at_u[s] = !self.at_u[s];
                continue;
            }
            let p = self.a[s * ms + r];
            if p.abs() < PIV {
                return false;
            }
            let inv = 1.0 / p;
            for j in 0..n {
                self.a[j * ms + r] *= inv;
            }
            self.fcol[..m].copy_from_slice(&self.a[s * ms..s * ms + m]);
            self.fcol[r] = 0.0;
            let fcol = &self.fcol[..m];
            for (j, col) in self.a.chunks_exact_mut(ms).enumerate().take(n) {
                if j == s {
                    continue;
                }
                let arj = col[r];
                if arj == 0.0 {
                    continue;
                }
                for (x, &f) in col[..m].iter_mut().zip(fcol.iter()) {
                    *x -= f * arj;
                }
                col[r] = arj;
            }
            {
                let col = &mut self.a[s * ms..s * ms + m];
                for (x, &f) in col.iter_mut().zip(fcol.iter()) {
                    *x = -f * inv;
                }
                col[r] = inv;
            }
            let ds = self.d[s];
            for (dj, col) in self.d[..n].iter_mut().zip(self.a.chunks_exact(ms)) {
                *dj -= ds * col[r];
            }
            self.d[s] = -ds * inv;
            let leaving = self.b[r];
            self.b[r] = self.nv[s];
            self.nv[s] = leaving;
            self.at_u[s] = to_upper;
            self.cur[r] = entering_val;
            self.ubb[r] = self.ubv[self.b[r]];
        }
        true
    }

    /// A row more (columns `cols`, right side `rhs`) on the dictionary of the last basis, with its slack basic.
    pub fn add_row(&mut self, cols: &[u16], rhs: f64) {
        let (n, m) = (self.n, self.m);
        if m == self.ms {
            // more room: a stride twice as large
            let ms2 = 2 * self.ms;
            let mut a2 = vec![0.0; ms2 * n];
            for j in 0..n {
                a2[j * ms2..j * ms2 + m].copy_from_slice(&self.a[j * self.ms..j * self.ms + m]);
            }
            self.a = a2;
            self.ms = ms2;
        }
        let ms = self.ms;
        self.pos_n.clear();
        self.pos_n.resize(n + m, usize::MAX);
        self.pos_b.clear();
        self.pos_b.resize(n + m, usize::MAX);
        for j in 0..n {
            self.pos_n[self.nv[j]] = j;
        }
        for i in 0..m {
            self.pos_b[self.b[i]] = i;
        }
        self.rowbuf.clear();
        self.rowbuf.resize(n, 0.0);
        let mut val = rhs;
        for &v in cols {
            let v = v as usize;
            let k = self.pos_n[v];
            if k != usize::MAX {
                self.rowbuf[k] += 1.0;
                if self.at_u[k] {
                    val -= self.ubv[v];
                }
            } else {
                let i = self.pos_b[v];
                val -= self.cur[i];
                for j in 0..n {
                    self.rowbuf[j] -= self.a[j * ms + i];
                }
            }
        }
        for j in 0..n {
            self.a[j * ms + m] = self.rowbuf[j];
        }
        self.cur.push(val);
        self.b.push(n + m);
        self.ubv.push(INF);
        self.ubb.push(INF);
        self.fcol.push(0.0);
        self.lim.push(0.0);
        self.m += 1;
    }

    /// The dual simplex from a basis that is dual feasible (after `add_row`).  False: no result.
    pub fn dual_simplex(&mut self, max_it: usize) -> bool {
        let n = self.n;
        let ms = self.ms;
        let mut it = 0usize;
        let mut degen = 0usize;
        loop {
            let m = self.m;
            it += 1;
            if it > max_it {
                return false;
            }
            let bland = degen > 20;
            let mut r = usize::MAX;
            let mut worst = 1e-9;
            let mut to_upper = false;
            for i in 0..m {
                let v = self.cur[i];
                let ub = self.ubb[i];
                let lo = v < -1e-9;
                let hi = ub < INF && v > ub + 1e-9;
                if !lo && !hi {
                    continue;
                }
                if bland {
                    if r == usize::MAX || self.b[i] < self.b[r] {
                        r = i;
                        to_upper = hi;
                    }
                    continue;
                }
                if lo && -v > worst {
                    worst = -v;
                    r = i;
                    to_upper = false;
                } else if hi && v - ub > worst {
                    worst = v - ub;
                    r = i;
                    to_upper = true;
                }
            }
            if r == usize::MAX {
                return true;
            }
            let mut s = usize::MAX;
            let mut best = INF;
            let mut sdir = 0.0f64;
            for j in 0..n {
                let dir = if self.at_u[j] { -1.0 } else { 1.0 };
                let arj = self.a[j * ms + r];
                let change = -arj * dir;
                if if to_upper { change < -DPIV } else { change > DPIV } {
                    let ratio = self.d[j].abs() / arj.abs();
                    if ratio < best - 1e-12 || (ratio <= best + 1e-12 && s != usize::MAX && self.nv[j] < self.nv[s]) {
                        best = ratio;
                        s = j;
                        sdir = dir;
                    }
                }
            }
            if s == usize::MAX {
                return false;
            }
            degen = if best <= 1e-12 { degen + 1 } else { 0 };
            let target = if to_upper { self.ubb[r] } else { 0.0 };
            let asr = self.a[s * ms + r];
            let tstep = (self.cur[r] - target) / (asr * sdir);
            if !(tstep >= 0.0) {
                return false;
            }
            for i in 0..m {
                self.cur[i] += -self.a[s * ms + i] * sdir * tstep;
            }
            self.z += self.d[s] * sdir * tstep;
            let ub_s = self.ubv[self.nv[s]];
            let entering_val = (if self.at_u[s] { ub_s } else { 0.0 }) + sdir * tstep;
            let p = asr;
            if p.abs() < PIV {
                return false;
            }
            let inv = 1.0 / p;
            for j in 0..n {
                self.a[j * ms + r] *= inv;
            }
            for i in 0..m {
                self.fcol[i] = self.a[s * ms + i];
            }
            self.fcol[r] = 0.0;
            for j in 0..n {
                if j == s {
                    continue;
                }
                let arj = self.a[j * ms + r];
                if arj == 0.0 {
                    continue;
                }
                let col = &mut self.a[j * ms..j * ms + m];
                for (x, f) in col.iter_mut().zip(self.fcol.iter()) {
                    *x -= f * arj;
                }
                col[r] = arj;
            }
            {
                let col = &mut self.a[s * ms..s * ms + m];
                for (x, f) in col.iter_mut().zip(self.fcol.iter()) {
                    *x = -f * inv;
                }
                col[r] = inv;
            }
            let ds = self.d[s];
            for j in 0..n {
                self.d[j] -= ds * self.a[j * ms + r];
            }
            self.d[s] = -ds * inv;
            let leaving = self.b[r];
            self.b[r] = self.nv[s];
            self.nv[s] = leaving;
            self.at_u[s] = to_upper;
            self.cur[r] = entering_val;
            self.ubb[r] = self.ubv[self.b[r]];
            self.iters += 1;
        }
    }

    /// The point of the last solve.
    pub fn primal(&self, x: &mut Vec<f64>) {
        x.clear();
        x.resize(self.n, 0.0);
        for j in 0..self.n {
            if self.nv[j] < self.n && self.at_u[j] {
                x[self.nv[j]] = self.ubv[self.nv[j]];
            }
        }
        for i in 0..self.m {
            if self.b[i] < self.n {
                x[self.b[i]] = self.cur[i];
            }
        }
    }

    /// The duals of the rows of the last solve.
    pub fn duals(&self, y: &mut Vec<f64>) {
        y.clear();
        y.resize(self.m, 0.0);
        for j in 0..self.n {
            if self.nv[j] >= self.n {
                let v = -self.d[j];
                y[self.nv[j] - self.n] = if v > 0.0 { v } else { 0.0 };
            }
        }
    }
}

/// The id of the slack of the search row r in a `WarmLp`: SLK + r.  A label l has the id l.
pub const SLK: u32 = 1 << 20;

/// A dictionary of a node LP that a child node starts from: a port of `WarmLP` of ../../lp/packlp_warm.h (our own
/// file there) to safe Rust.  The search solves the LP of a node, keeps the final dictionary, and for a child copies
/// it, applies the child's data (one label taken: the rows with it have one unit less room; upper bounds fall) and
/// runs a dual simplex.  The dictionary stays dual feasible under these changes, so every iterate gives a dual
/// bound, and the dual simplex may stop as soon as the objective is below the number of open slots.  Layout and
/// pivot as in `PackLp`: x_B[i] = cur[i] - sum_j a[j ms + i] (x_N[j] - val_N[j]).
#[derive(Default)]
pub struct WarmLp {
    pub n: usize,
    pub m: usize,
    ms: usize,
    ncap: usize,
    a: Vec<f64>,
    pub cur: Vec<f64>,
    pub ubb: Vec<f64>,
    pub d: Vec<f64>,
    pub ubn: Vec<f64>,
    pub b: Vec<u32>,
    pub nv: Vec<u32>,
    pub at_u: Vec<bool>,
    f: Vec<f64>,
    rbuf: Vec<f64>,
    pub z: f64,
    pub valid: bool,
    pub stopped_early: bool,
    /// The reason of the last false: 1 iterations, 2 no entering column, 3 step, 4 pivot.
    pub why: u8,
    pub pivots: u64,
    /// The Devex rule (WDEVEX of ../../lp/packlp_warm.h): the leaving row is the first row with the largest
    /// violation squared over its weight; the weights start at 1 in every call and follow the pivots.
    pub devex: bool,
    dw: Vec<f64>,
}

impl WarmLp {
    /// Capacity for n columns and m rows; the content is lost.
    fn room(&mut self, n: usize, m: usize) {
        if n > self.ncap || m > self.ms {
            self.ncap = self.ncap.max(n);
            self.ms = self.ms.max(m);
            self.a.clear();
            self.a.resize(self.ncap * self.ms, 0.0);
        }
        if self.cur.len() < self.ms {
            self.cur.resize(self.ms, 0.0);
            self.ubb.resize(self.ms, 0.0);
            self.b.resize(self.ms, 0);
            self.f.resize(self.ms, 0.0);
            self.dw.resize(self.ms, 1.0);
        }
        if self.d.len() < self.ncap {
            self.d.resize(self.ncap, 0.0);
            self.ubn.resize(self.ncap, 0.0);
            self.nv.resize(self.ncap, 0);
            self.at_u.resize(self.ncap, false);
            self.rbuf.resize(self.ncap, 0.0);
        }
    }

    /// More row capacity, content kept.
    fn grow_rows(&mut self) {
        let ms2 = self.m + 32;
        let mut a2 = vec![0.0; self.ncap * ms2];
        for j in 0..self.n {
            a2[j * ms2..j * ms2 + self.m].copy_from_slice(&self.a[j * self.ms..j * self.ms + self.m]);
        }
        self.a = a2;
        self.ms = ms2;
        self.cur.resize(ms2, 0.0);
        self.ubb.resize(ms2, 0.0);
        self.b.resize(ms2, 0);
        self.f.resize(ms2, 0.0);
        self.dw.resize(ms2, 1.0);
    }

    /// The final dictionary of a cold solve: lab_of[j] is the label of column j, row_id[i] the search row of LP row i.
    pub fn from_pack(&mut self, p: &PackLp, lab_of: &[u16], row_id: &[u32]) {
        self.room(p.n, p.m + 32);
        self.n = p.n;
        self.m = p.m;
        self.z = p.z;
        let id = |v: usize| if v < p.n { lab_of[v] as u32 } else { SLK + row_id[v - p.n] };
        for j in 0..p.n {
            self.a[j * self.ms..j * self.ms + p.m].copy_from_slice(&p.a[j * p.ms..j * p.ms + p.m]);
            let v = p.nv[j];
            self.nv[j] = id(v);
            self.ubn[j] = p.ubv[v];
            self.d[j] = p.d[j];
            self.at_u[j] = p.at_u[j];
        }
        for i in 0..p.m {
            let v = p.b[i];
            self.b[i] = id(v);
            self.ubb[i] = p.ubv[v];
            self.cur[i] = p.cur[i];
        }
        self.valid = true;
    }

    pub fn copy_from(&mut self, o: &WarmLp) {
        self.room(o.n, o.m + 32);
        self.n = o.n;
        self.m = o.m;
        self.z = o.z;
        for j in 0..o.n {
            self.a[j * self.ms..j * self.ms + o.m].copy_from_slice(&o.a[j * o.ms..j * o.ms + o.m]);
        }
        self.cur[..o.m].copy_from_slice(&o.cur[..o.m]);
        self.ubb[..o.m].copy_from_slice(&o.ubb[..o.m]);
        self.b[..o.m].copy_from_slice(&o.b[..o.m]);
        self.d[..o.n].copy_from_slice(&o.d[..o.n]);
        self.ubn[..o.n].copy_from_slice(&o.ubn[..o.n]);
        self.nv[..o.n].copy_from_slice(&o.nv[..o.n]);
        self.at_u[..o.n].copy_from_slice(&o.at_u[..o.n]);
        self.valid = o.valid;
    }

    /// The upper bound of the nonbasic variable of column j becomes u.
    pub fn col_set_ub(&mut self, j: usize, u: f64) {
        if self.at_u[j] {
            let dl = u - self.ubn[j];
            if dl != 0.0 {
                let (ms, m) = (self.ms, self.m);
                let aj = &self.a[j * ms..j * ms + m];
                for (c, &av) in self.cur[..m].iter_mut().zip(aj.iter()) {
                    *c -= av * dl;
                }
                self.z += self.d[j] * dl;
            }
            if u == 0.0 {
                self.at_u[j] = false;
            }
        }
        self.ubn[j] = u;
    }

    /// The row of the nonbasic slack of column j gets its right side changed by dl.
    pub fn col_rhs(&mut self, j: usize, dl: f64) {
        let (ms, m) = (self.ms, self.m);
        let aj = &self.a[j * ms..j * ms + m];
        for (c, &av) in self.cur[..m].iter_mut().zip(aj.iter()) {
            *c += av * dl;
        }
        self.z -= self.d[j] * dl;
    }

    /// Against dual degeneracy: every reduced cost that is zero moves by xi to 2 xi (by a hash of the variable and
    /// the seed) to the side that keeps the dictionary dual feasible.
    pub fn perturb(&mut self, seed: u32, xi: f64) {
        for j in 0..self.n {
            if self.d[j].abs() < 1e-12 {
                let mut h = self.nv[j].wrapping_mul(2654435761).wrapping_add(seed.wrapping_mul(40503));
                h ^= h >> 15;
                h = h.wrapping_mul(2246822519);
                h ^= h >> 13;
                let e = xi * (1.0 + (h & 0xffff) as f64 / 65536.0);
                if self.at_u[j] {
                    self.d[j] += e;
                    self.z += e * self.ubn[j];
                } else {
                    self.d[j] -= e;
                }
            }
        }
    }

    /// A nonbasic variable fixed at 0 leaves the dictionary.
    pub fn del_col(&mut self, j: usize) {
        let k = self.n - 1;
        if j != k {
            let (ms, m) = (self.ms, self.m);
            self.a.copy_within(k * ms..k * ms + m, j * ms);
            self.d[j] = self.d[k];
            self.ubn[j] = self.ubn[k];
            self.nv[j] = self.nv[k];
            self.at_u[j] = self.at_u[k];
        }
        self.n -= 1;
    }

    /// A row with a basic slack leaves the dictionary.
    pub fn del_row(&mut self, i: usize) {
        let k = self.m - 1;
        if i != k {
            for j in 0..self.n {
                self.a[j * self.ms + i] = self.a[j * self.ms + k];
            }
            self.cur[i] = self.cur[k];
            self.ubb[i] = self.ubb[k];
            self.b[i] = self.b[k];
        }
        self.m -= 1;
    }

    /// A new row, the sum of x over the labels `labs` at most rhs, with its slack (id) basic.  pos_b[l], pos_n[l]:
    /// the row or the column of label l, or -1.
    pub fn add_row(&mut self, id: u32, labs: &[u16], rhs: f64, pos_b: &[i32], pos_n: &[i32]) {
        if self.m == self.ms {
            self.grow_rows();
        }
        let (n, m, ms) = (self.n, self.m, self.ms);
        let mut val = rhs;
        for x in self.rbuf[..n].iter_mut() {
            *x = 0.0;
        }
        for &l in labs {
            let k = pos_n[l as usize];
            if k >= 0 {
                let k = k as usize;
                self.rbuf[k] += 1.0;
                if self.at_u[k] {
                    val -= self.ubn[k];
                }
            } else {
                let i = pos_b[l as usize];
                if i < 0 {
                    continue;
                }
                let i = i as usize;
                val -= self.cur[i];
                for j in 0..n {
                    self.rbuf[j] -= self.a[j * ms + i];
                }
            }
        }
        for j in 0..n {
            self.a[j * ms + m] = self.rbuf[j];
        }
        self.cur[m] = val;
        self.b[m] = id;
        self.ubb[m] = INF;
        self.m += 1;
    }

    /// The dual simplex from a dual feasible dictionary.  True: a primal feasible optimum, or (stopped_early) the
    /// objective is below stop_below.  False: `why` = 2 says that the LP has no feasible point; otherwise trouble.
    pub fn dual_simplex(&mut self, max_it: usize, stop_below: f64) -> bool {
        let mut it = 0usize;
        let mut degen = 0usize;
        self.why = 0;
        self.stopped_early = false;
        if self.devex {
            if self.dw.len() < self.ms {
                self.dw.resize(self.ms, 1.0);
            }
            for w in self.dw[..self.m].iter_mut() {
                *w = 1.0;
            }
        }
        if self.z < stop_below {
            self.stopped_early = true;
            return true;
        }
        loop {
            it += 1;
            if it > max_it {
                self.why = 1;
                return false;
            }
            let (n, m, ms) = (self.n, self.m, self.ms);
            let bland = degen > 20;
            let mut r = usize::MAX;
            let mut to_upper = false;
            if bland {
                // the infeasible basic variable with the least id
                for i in 0..m {
                    let v = self.cur[i];
                    let ub = self.ubb[i];
                    let lo = v < -1e-9;
                    let hi = ub < INF && v > ub + 1e-9;
                    if (lo || hi) && (r == usize::MAX || self.b[i] < self.b[r]) {
                        r = i;
                        to_upper = hi;
                    }
                }
            } else if self.devex {
                // the first row with the largest violation squared over its weight: v^2 / w > vb^2 / wb is compared as
                // v^2 wb > vb^2 w (the weights are at least 1), without a division
                let mut vb2 = 0.0;
                let mut wb = 1.0;
                for i in 0..m {
                    let c = self.cur[i];
                    let a = -c;
                    let b = c - self.ubb[i];
                    let v = if a > b { a } else { b };
                    if v > 1e-9 {
                        let v2 = v * v;
                        let w = self.dw[i];
                        if v2 * wb > vb2 * w {
                            vb2 = v2;
                            wb = w;
                            r = i;
                            to_upper = b > a;
                        }
                    }
                }
            } else {
                // the first row with the largest violation of a bound
                let mut mx = -INF;
                for (&c, &ub) in self.cur[..m].iter().zip(self.ubb[..m].iter()) {
                    let a = -c;
                    let b = c - ub;
                    let v = if a > b { a } else { b };
                    if v > mx {
                        mx = v;
                    }
                }
                if mx > 1e-9 {
                    for i in 0..m {
                        if -self.cur[i] == mx {
                            r = i;
                            to_upper = false;
                            break;
                        }
                        if self.cur[i] - self.ubb[i] == mx {
                            r = i;
                            to_upper = true;
                            break;
                        }
                    }
                }
            }
            if r == usize::MAX {
                return true;
            }
            // the ratio test in two passes: the ratio of every column (INF for one that cannot enter), then the
            // choice in the order of the columns
            let sgn = if to_upper { -1.0 } else { 1.0 };
            for j in 0..n {
                let arj = self.a[j * ms + r];
                let change = if self.at_u[j] { arj } else { -arj };
                let q = self.d[j].abs() / arj.abs();
                self.rbuf[j] = if sgn * change > DPIV { q } else { INF };
            }
            let mut s = usize::MAX;
            let mut best = INF;
            for j in 0..n {
                let ratio = self.rbuf[j];
                if ratio < best - 1e-12 || (ratio <= best + 1e-12 && s != usize::MAX && self.nv[j] < self.nv[s]) {
                    best = ratio;
                    s = j;
                }
            }
            if s == usize::MAX {
                self.why = 2;
                return false;
            }
            let sdir = if self.at_u[s] { -1.0 } else { 1.0 };
            degen = if best <= 1e-12 { degen + 1 } else { 0 };
            let target = if to_upper { self.ubb[r] } else { 0.0 };
            let asr = self.a[s * ms + r];
            let tstep = (self.cur[r] - target) / (asr * sdir);
            if !(tstep >= 0.0) {
                self.why = 3;
                return false;
            }
            {
                let as_ = &self.a[s * ms..s * ms + m];
                let k = sdir * tstep;
                for (c, &av) in self.cur[..m].iter_mut().zip(as_.iter()) {
                    *c += -av * k;
                }
            }
            self.z += self.d[s] * sdir * tstep;
            let entering_val = (if self.at_u[s] { self.ubn[s] } else { 0.0 }) + sdir * tstep;
            let p = asr;
            if p.abs() < 1e-9 {
                self.why = 4;
                return false;
            }
            let inv = 1.0 / p;
            for j in 0..n {
                self.a[j * ms + r] *= inv;
            }
            self.f[..m].copy_from_slice(&self.a[s * ms..s * ms + m]);
            self.f[r] = 0.0;
            rank1_update(&mut self.a, &self.f, n, m, ms, r, s);
            {
                let as_ = &mut self.a[s * ms..s * ms + m];
                for (x, &fv) in as_.iter_mut().zip(self.f[..m].iter()) {
                    *x = -fv * inv;
                }
                as_[r] = inv;
            }
            if self.devex {
                let wr = self.dw[r];
                for i in 0..m {
                    let al = self.f[i] * inv;
                    let x = al * al * wr;
                    if x > self.dw[i] {
                        self.dw[i] = x;
                    }
                }
                let y = wr * inv * inv;
                self.dw[r] = if y > 1.0 { y } else { 1.0 };
            }
            let ds = self.d[s];
            for j in 0..n {
                self.d[j] -= ds * self.a[j * ms + r];
            }
            self.d[s] = -ds * inv;
            let leaving = self.b[r];
            let leaving_ub = self.ubb[r];
            self.b[r] = self.nv[s];
            self.ubb[r] = self.ubn[s];
            self.cur[r] = entering_val;
            self.nv[s] = leaving;
            self.ubn[s] = leaving_ub;
            self.at_u[s] = to_upper;
            self.pivots += 1;
            if leaving < SLK && leaving_ub == 0.0 {
                // a label fixed at 0 that left the basis
                self.del_col(s);
            }
            if self.z < stop_below {
                self.stopped_early = true;
                return true;
            }
        }
    }
}

/// The update of the columns other than s by the pivot column f (the rank-one step of a pivot).
#[inline(never)]
fn rank1_update(a: &mut [f64], f: &[f64], n: usize, m: usize, ms: usize, r: usize, s: usize) {
    let f = &f[..m];
    for j in 0..n {
        if j == s {
            continue;
        }
        let aj = &mut a[j * ms..j * ms + m];
        let arj = aj[r];
        if arj == 0.0 {
            continue;
        }
        // a fused multiply-add (one rounding, one instruction), as the C++ of ../../lp/packlp_warm.h compiles to
        let na = -arj;
        for (x, &fv) in aj.iter_mut().zip(f.iter()) {
            *x = fv.mul_add(na, *x);
        }
        aj[r] = arj;
    }
}

