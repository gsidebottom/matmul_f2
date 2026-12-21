// packlp_fast.h (matmul_f2, 2026-12-20): PackLP of packlp.h, rewritten so that NEON runs it well.  packlp.h is a file of
// the B334 search programs of T. S. Tomar (https://github.com/tejasvi/rank444-f2, release v1.1, B334-search.zip, doi:10.5281/zenodo.23761132,
// enum/packlp.h, itself cpp/include/packlp.h of rank333-f2, doi:10.5281/zenodo.23236154), under the Apache License 2.0.
//   max sum_j x_j   s.t.   sum_{j in S_i} x_j <= b_i  (i < m, b_i >= 0),   0 <= x_j <= u_j.
// The node LPs of the plane searches have about 40 to 110 rows and 12 to 25 columns.  packlp.h keeps the dictionary by
// rows, so a pivot runs a loop of n (about 12) for each of the m rows, with a branch for each row.  Changes:
//  - the dictionary is kept by columns (stride ms): a pivot is n loops of length m without branches, and the ratio test
//    and the value update read one contiguous column; a column with a zero in the pivot row is left as it is;
//  - the ratio test in two passes: the limit of every row without branches, then packlp.h's scan in row order, which
//    skips a block of 8 rows whose least limit is above tmax + 1e-12 (no row of it could be taken).
// Each entry gets the same operations in the same order as in packlp.h, so z, x and the duals are the same up to the sign
// of a zero, and the pivot sequence is the same (lpb/bench_lp checks both on dumped node LPs).  Added: addRow and
// dualSimplex (warm starts, Bland's rule after 20 degenerate steps, pivots of at least 1e-7), verify (the result against
// the rows), startAtUpper (a dual-feasible start with every x_j at u_j), slacks.
#pragma once
#include <vector>
#include <cmath>
#include <cstring>
struct PackLPF {
  int n = 0, m = 0, ms = 0;       // ms: the stride of a column (room for rows that addRow appends)
  std::vector<double> a;          // column-major: a[j*ms+i] = entry of row i, nonbasic column j (packlp.h: a[i*n+j])
  std::vector<double> cur, d, ubv, ubB, fcol, lim_;   // ubB[i] = ubv[B[i]] (kept with B); lim_: the ratio test's limits
  std::vector<int> B, Nv;
  std::vector<char> atU;
  double z = 0;
  int iters = 0;
  long long flips = 0;   // bound flips over the life of the object (statistics)
  static constexpr double INF = 1e300, EPS = 1e-9, PIV = 1e-9, DPIV = 1e-7;
  bool solve(int n_, const std::vector<std::vector<int>>& rows, const std::vector<double>& b, const double* u, int maxIt = 0) {
    n = n_; m = (int)rows.size(); iters = 0; z = 0; ms = m + 16;
    a.assign((size_t)ms * n, 0.0); cur.assign(m, 0.0); d.assign(n, 1.0); ubv.assign(n + m, INF); ubB.assign(m, INF);
    fcol.resize(m); lim_.resize(m); B.resize(m); Nv.resize(n); atU.assign(n, 0);
    for (int j = 0; j < n; j++) { Nv[j] = j; ubv[j] = u[j]; }
    rmask_.assign(m, 0); rrhs_.assign(b.begin(), b.end());
    for (int i = 0; i < m; i++) { B[i] = n + i; cur[i] = b[i]; if (b[i] < -EPS) return false; for (int j : rows[i]) { a[(size_t)j * ms + i] = 1.0; if (j < 64) rmask_[i] |= 1ULL << j; } }
    if (maxIt <= 0) maxIt = 50 * (n + m) + 100;
    int degen = 0;
    double* A = a.data(); double* C = cur.data(); double* D = d.data(); double* UB = ubB.data(); double* F = fcol.data();
    while (true) {
      if (++iters > maxIt) return false;
      bool bland = degen > 50;
      int s = -1; int dir = 0; double best = 0;
      for (int j = 0; j < n; j++) {
        double dj = D[j]; int dj_dir = 0;
        if (!atU[j] && dj > EPS) dj_dir = 1; else if (atU[j] && dj < -EPS) dj_dir = -1;
        if (!dj_dir) continue;
        if (bland) { if (s < 0 || Nv[j] < Nv[s]) { s = j; dir = dj_dir; } }
        else if (std::fabs(dj) > best) { best = std::fabs(dj); s = j; dir = dj_dir; }
      }
      if (s < 0) break;
      double* as = A + (size_t)s * ms;
      double tmax = ubv[Nv[s]] < INF ? ubv[Nv[s]] : INF; int r = -1; bool toUpper = false;
      // the ratio test in two passes.  Pass 1 (no branches): the step limit of every row, +infinity for a row that does not
      // limit the step.  Pass 2: packlp.h's scan in row order, which takes a row when its limit is below tmax - 1e-12, or
      // within 1e-12 of tmax with a smaller variable index; a block of 8 rows whose least limit is above tmax + 1e-12 has no
      // row that the scan would take, so the scan skips it.
      double* LM = lim_.data();
      for (int i = 0; i < m; i++) {
        double c = -as[i] * dir;
        double ln = C[i] / (-c), lp = (UB[i] - C[i]) / c;
        double l = (c < -PIV) ? ln : ((c > PIV && UB[i] < INF) ? lp : HUGE_VAL);
        LM[i] = (l < 0) ? 0.0 : l;
      }
      double hi = tmax + 1e-12;
      for (int i0 = 0; i0 < m; i0 += 8) {
        int i1 = i0 + 8 < m ? i0 + 8 : m;
        double mn = LM[i0]; for (int i = i0 + 1; i < i1; i++) mn = LM[i] < mn ? LM[i] : mn;
        if (!(mn <= hi)) continue;
        for (int i = i0; i < i1; i++) {
          double lim = LM[i];
          if (lim < tmax - 1e-12 || (lim <= tmax + 1e-12 && r >= 0 && B[i] < B[r])) { tmax = lim; r = i; toUpper = (-as[i] * dir > 0); hi = tmax + 1e-12; }
        }
      }
      if (tmax >= INF) return false;
      degen = (tmax <= 1e-12) ? degen + 1 : 0;
      for (int i = 0; i < m; i++) C[i] += -as[i] * dir * tmax;
      z += D[s] * dir * tmax;
      double enteringVal = (atU[s] ? ubv[Nv[s]] : 0.0) + dir * tmax;
      if (r < 0) { atU[s] = !atU[s]; flips++; continue; }
      double p = as[r]; if (std::fabs(p) < PIV) return false;
      double leaveAtUpper = toUpper;
      double inv = 1.0 / p;
      // the pivot row r: packlp.h scales it by inv and puts inv at column s
      for (int j = 0; j < n; j++) A[(size_t)j * ms + r] *= inv;
      // the old column s without row r: the factors f of the other rows
      for (int i = 0; i < m; i++) F[i] = as[i];
      F[r] = 0.0;
      // every other column: a[i][j] -= f_i * ar[j] for i != r (row r gets -0 * ar[j], which leaves it as it is)
      // (a column with a zero in the pivot row is left as it is: packlp.h subtracts f_i * 0 from each entry)
      for (int j = 0; j < n; j++) {
        if (j == s) continue;
        double* aj = A + (size_t)j * ms; const double arj = aj[r];
        if (arj == 0) continue;
        for (int i = 0; i < m; i++) aj[i] -= F[i] * arj;
        aj[r] = arj;
      }
      // column s: packlp.h ends each row i != r with a[i][s] = -f * inv, and row r with a[r][s] = inv
      for (int i = 0; i < m; i++) as[i] = -F[i] * inv;
      as[r] = inv;
      double ds = D[s];
      for (int j = 0; j < n; j++) D[j] -= ds * A[(size_t)j * ms + r];
      D[s] = -ds * inv;
      int leaving = B[r]; B[r] = Nv[s]; Nv[s] = leaving; atU[s] = leaveAtUpper ? 1 : 0; C[r] = enteringVal;
      UB[r] = ubv[B[r]];
    }
    return true;
  }
  // warm starts (matmul_f2): addRow appends a row to the dictionary of the last basis with its slack basic (packlp_w.h's
  // addRow); dualSimplex restores primal feasibility from a dual-feasible basis, with the largest infeasibility leaving
  // and Bland's rule after a run of steps that leave the objective as it is (the dual simplex of packlp_w.h by columns).
  std::vector<double> rowbuf_; std::vector<int> posN_, posB_;
  std::vector<unsigned long long> rmask_; std::vector<double> rrhs_;   // each row's columns (n <= 64) and rhs, for verify()
  void addRow(const std::vector<int>& cols, double rhs) {
    if (m == ms) {   // more room: a stride twice as large
      int ms2 = 2 * ms; std::vector<double> a2((size_t)ms2 * n, 0.0);
      for (int j = 0; j < n; j++) std::memcpy(&a2[(size_t)j * ms2], &a[(size_t)j * ms], sizeof(double) * m);
      a.swap(a2); ms = ms2;
    }
    posN_.assign(n + m, -1); posB_.assign(n + m, -1);
    for (int j = 0; j < n; j++) posN_[Nv[j]] = j;
    for (int i = 0; i < m; i++) posB_[B[i]] = i;
    rowbuf_.assign(n, 0.0); double val = rhs;
    for (int v : cols) {
      int k = posN_[v];
      if (k >= 0) { rowbuf_[k] += 1.0; val -= atU[k] ? ubv[v] : 0.0; }
      else { int i = posB_[v]; val -= cur[i]; for (int j = 0; j < n; j++) rowbuf_[j] -= a[(size_t)j * ms + i]; }
    }
    for (int j = 0; j < n; j++) a[(size_t)j * ms + m] = rowbuf_[j];
    { unsigned long long mk = 0; for (int v : cols) if (v < 64) mk |= 1ULL << v; rmask_.push_back(mk); rrhs_.push_back(rhs); }
    cur.push_back(val); B.push_back(n + m); ubv.push_back(INF); ubB.push_back(INF); fcol.push_back(0.0); lim_.push_back(0.0); m++;
  }
  int why = 0;   // the reason of the last false: 1 iterations, 2 no entering column, 3 negative step, 4 small pivot
  bool stoppedEarly = false;   // dualSimplex ended because z fell below stopBelow (the duals then bound the LP below it)
  // a dual-feasible start without a solve: every x_j at its upper bound, the slacks basic (z = sum u, the slacks may be < 0)
  bool startAtUpper(int n_, const std::vector<std::vector<int>>& rows, const std::vector<double>& b, const double* u) {
    n = n_; m = (int)rows.size(); iters = 0; z = 0; ms = m + 16;
    a.assign((size_t)ms * n, 0.0); cur.assign(m, 0.0); d.assign(n, 1.0); ubv.assign(n + m, INF); ubB.assign(m, INF);
    fcol.resize(m); lim_.resize(m); B.resize(m); Nv.resize(n); atU.assign(n, 1);
    rmask_.assign(m, 0); rrhs_.assign(b.begin(), b.end());
    for (int j = 0; j < n; j++) { Nv[j] = j; ubv[j] = u[j]; z += u[j]; }
    for (int i = 0; i < m; i++) { B[i] = n + i; double v = b[i]; if (b[i] < -EPS) return false;
      for (int j : rows[i]) { a[(size_t)j * ms + i] = 1.0; if (j < 64) rmask_[i] |= 1ULL << j; v -= u[j]; } cur[i] = v; }
    return true;
  }
  bool dualSimplex(int maxIt = 0, double stopBelow = -1e300) {
    if (maxIt <= 0) maxIt = 50 * (n + m) + 100;
    int it = 0; why = 0; int degen = 0; stoppedEarly = false;
    double* C = cur.data(); double* D = d.data(); double* UB = ubB.data(); double* F = fcol.data();
    while (true) {
      if (++it > maxIt) { why = 1; return false; }
      bool bland = degen > 20;
      int r = -1; double worst = 1e-9; bool toUpper = false;
      for (int i = 0; i < m; i++) {
        double v = C[i]; double ub = UB[i];
        bool lo = v < -1e-9, hi = ub < INF && v > ub + 1e-9;
        if (!lo && !hi) continue;
        if (bland) { if (r < 0 || B[i] < B[r]) { r = i; toUpper = hi; } continue; }
        if (lo && -v > worst) { worst = -v; r = i; toUpper = false; }
        else if (hi && v - ub > worst) { worst = v - ub; r = i; toUpper = true; }
      }
      if (r < 0) return true;
      double* A = a.data();
      int s = -1; double best = INF; int sdir = 0;
      for (int j = 0; j < n; j++) {
        int dir = atU[j] ? -1 : 1; double arj = A[(size_t)j * ms + r];
        double change = -arj * dir;
        if (toUpper ? change < -DPIV : change > DPIV) {
          double ratio = std::fabs(D[j]) / std::fabs(arj);
          if (ratio < best - 1e-12 || (ratio <= best + 1e-12 && s >= 0 && Nv[j] < Nv[s])) { best = ratio; s = j; sdir = dir; }
        }
      }
      if (s < 0) { why = 2; return false; }
      degen = (best <= 1e-12) ? degen + 1 : 0;
      double* as = A + (size_t)s * ms;
      double target = toUpper ? UB[r] : 0.0;
      double tstep = (C[r] - target) / (as[r] * sdir);
      if (!(tstep >= 0)) { why = 3; return false; }
      for (int i = 0; i < m; i++) C[i] += -as[i] * sdir * tstep;
      z += D[s] * sdir * tstep;
      double enteringVal = (atU[s] ? ubv[Nv[s]] : 0.0) + sdir * tstep;
      double p = as[r]; if (std::fabs(p) < PIV) { why = 4; return false; }
      double inv = 1.0 / p;
      for (int j = 0; j < n; j++) A[(size_t)j * ms + r] *= inv;
      for (int i = 0; i < m; i++) F[i] = as[i];
      F[r] = 0.0;
      for (int j = 0; j < n; j++) {
        if (j == s) continue;
        double* aj = A + (size_t)j * ms; const double arj = aj[r];
        if (arj == 0) continue;
        for (int i = 0; i < m; i++) aj[i] -= F[i] * arj;
        aj[r] = arj;
      }
      for (int i = 0; i < m; i++) as[i] = -F[i] * inv;
      as[r] = inv;
      double ds = D[s];
      for (int j = 0; j < n; j++) D[j] -= ds * A[(size_t)j * ms + r];
      D[s] = -ds * inv;
      int leaving = B[r]; B[r] = Nv[s]; Nv[s] = leaving; atU[s] = toUpper ? 1 : 0; C[r] = enteringVal; UB[r] = ubv[B[r]];
      iters++;
      if (z < stopBelow) { stoppedEarly = true; return true; }
    }
  }
  // after a warm solve: does the basis give a primal point that meets every row and bound (tolerance tol), with z equal to
  // sum x, and reduced costs of optimal sign?  (n <= 64.)  A false sends the caller to a cold solve.
  bool verify(double tol = 1e-7) const {
    if (n > 64) return false;
    double x[64] = {0}; double sx = 0;
    for (int j = 0; j < n; j++) if (Nv[j] < n && atU[j]) x[Nv[j]] = ubv[Nv[j]];
    for (int i = 0; i < m; i++) if (B[i] < n) x[B[i]] = cur[i];
    for (int j = 0; j < n; j++) { if (x[j] < -tol || x[j] > ubv[j] + tol) return false; sx += x[j]; }
    if (std::fabs(sx - z) > tol * (1 + std::fabs(z))) return false;
    for (int i = 0; i < m; i++) { double act = 0; unsigned long long mk = rmask_[i]; while (mk) { int j = __builtin_ctzll(mk); mk &= mk - 1; act += x[j]; }
      if (act > rrhs_[i] + tol) return false; }
    for (int j = 0; j < n; j++) { double v = atU[j] ? -d[j] : d[j]; if (v > tol) return false; }
    return true;
  }
  // slack of each row after a successful solve (0 for a row whose slack is nonbasic)
  void slacks(std::vector<double>& sl) const {
    sl.assign(m, 0.0);
    for (int i = 0; i < m; i++) if (B[i] >= n) sl[B[i] - n] = cur[i];
  }
  void primal(std::vector<double>& x) const {
    x.assign(n, 0.0);
    for (int j = 0; j < n; j++) if (Nv[j] < n && atU[j]) x[Nv[j]] = ubv[Nv[j]];
    for (int i = 0; i < m; i++) if (B[i] < n) x[B[i]] = cur[i];
  }
  void duals(std::vector<double>& y) const {
    y.assign(m, 0.0);
    for (int j = 0; j < n; j++) if (Nv[j] >= n) { double v = -d[j]; y[Nv[j] - n] = v > 0 ? v : 0; }
  }
};
