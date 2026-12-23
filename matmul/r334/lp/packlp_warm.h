// packlp_warm.h (matmul_f2, 2026-12-21): a dictionary of a node LP that a child node starts from.
//   max sum_l x_l   s.t.   sum_{l in row r} x_l <= b_r,   0 <= x_l <= u_l
// (the node LPs of the profile search lineenum9vrf.cc).  The search solves the LP of a node, keeps the final dictionary
// (WarmLP, one a depth), and for a child copies it, applies the child's changes (one label taken: the rows with it have
// one unit less room, upper bounds fall, labels below it are fixed at 0) and runs a dual simplex.  The dictionary stays
// dual feasible under these changes, so every iterate gives a valid dual bound: the dual simplex stops as soon as the
// objective is below the number of open slots (the node is pruned; the search checks the dual exactly), or at a primal
// feasible optimum.  Layout and pivot as in packlp_fast.h (by columns); written for this repository.
// The leaving row is the first row with the largest violation of a bound (found with NEON); after 20 steps that leave
// the objective as it is, Bland's rule.  perturb() moves the zero reduced costs (see there).
// WDEVEX=1 (environment; default 0, 2026-12-23): the leaving row is the first row with the largest violation squared
// over its weight; the weights start at 1 in every call and follow the pivots by the rule of Devex (the weight of a
// row is at least the square of its entry in the pivot column over the pivot, times the weight of the pivot row).
// For the LPs of the point searches (about 180 rows and 50 columns) this takes about 30% fewer pivots.
// Variables have ids: a label l is the id l; the slack of the search row r is the id SLK + r.
#pragma once
#include <vector>
#include <cmath>
#include <cstring>
#include <cstdlib>
#include "packlp_fast.h"
#ifdef __ARM_NEON
#include <arm_neon.h>
#endif
static const int WDEVEX = getenv("WDEVEX") ? atoi(getenv("WDEVEX")) : 0;   // 1: the leaving row by Devex weights (see above)
struct WarmLP {
  static constexpr double INF = 1e300, DPIV = 1e-7;
  static constexpr int SLK = 1 << 20;
  int n = 0, m = 0, ms = 0, ncap = 0;   // columns, rows, the stride of a column (row capacity), column capacity
  std::vector<double> a;                // a[j*ms+i]: row i, nonbasic column j; x_B[i] = cur[i] - sum_j a[j*ms+i] (x_N[j] - val_N[j])
  std::vector<double> cur, ubB;         // by row: the value and the upper bound of the basic variable
  std::vector<double> d, ubN;           // by column: the reduced cost and the upper bound of the nonbasic variable
  std::vector<int> B, Nv;               // ids of the basic variable of a row, of the nonbasic variable of a column
  std::vector<char> atU;                // the nonbasic variable is at its upper bound
  std::vector<double> F, rbuf;          // scratch
  std::vector<double> dw;               // WDEVEX: the weights of the rows
  double z = 0;
  bool valid = false, stoppedEarly = false;
  int why = 0;                          // the reason of the last false: 1 iterations, 2 no entering column (LP infeasible), 3 step, 4 pivot
  long long pivots = 0;                 // dual pivots over the life of the object
  long long degenPivots = 0, blandPivots = 0;   // statistics: steps that leave the objective as it is; steps under Bland's rule
  int lastIt = 0;                       // the pivots of the last call

  void room(int n_, int m_) {           // capacity for n_ columns and m_ rows; the content is lost
    if (n_ > ncap || m_ > ms) { ncap = n_ > ncap ? n_ : ncap; ms = m_ > ms ? m_ : ms; a.assign((size_t)ncap * ms, 0.0); }
    if ((int)cur.size() < ms) { cur.resize(ms); ubB.resize(ms); B.resize(ms); F.resize(ms); }
    if ((int)d.size() < ncap) { d.resize(ncap); ubN.resize(ncap); Nv.resize(ncap); atU.resize(ncap); }
  }
  void growRows(int m_) {               // more row capacity, content kept
    int ms2 = m_ + 32; std::vector<double> a2((size_t)ncap * ms2, 0.0);
    for (int j = 0; j < n; j++) std::memcpy(&a2[(size_t)j * ms2], &a[(size_t)j * ms], sizeof(double) * m);
    a.swap(a2); ms = ms2; cur.resize(ms); ubB.resize(ms); B.resize(ms); F.resize(ms);
  }
  // the final dictionary of a cold solve: labOf[j] = the label of structural j, rowId[i] = the search row of LP row i
  void fromPack(const PackLPF& p, const int* labOf, const int* rowId) {
    room(p.n, p.m + 32); n = p.n; m = p.m; z = p.z;
    for (int j = 0; j < n; j++) {
      std::memcpy(&a[(size_t)j * ms], &p.a[(size_t)j * p.ms], sizeof(double) * m);
      int v = p.Nv[j]; Nv[j] = v < p.n ? labOf[v] : SLK + rowId[v - p.n]; ubN[j] = p.ubv[v]; d[j] = p.d[j]; atU[j] = p.atU[j];
    }
    for (int i = 0; i < m; i++) { int v = p.B[i]; B[i] = v < p.n ? labOf[v] : SLK + rowId[v - p.n]; ubB[i] = p.ubv[v]; cur[i] = p.cur[i]; }
    valid = true;
  }
  void copyFrom(const WarmLP& o) {
    room(o.n, o.m + 32); n = o.n; m = o.m; z = o.z;
    for (int j = 0; j < n; j++) std::memcpy(&a[(size_t)j * ms], &o.a[(size_t)j * o.ms], sizeof(double) * m);
    std::memcpy(cur.data(), o.cur.data(), sizeof(double) * m); std::memcpy(ubB.data(), o.ubB.data(), sizeof(double) * m);
    std::memcpy(B.data(), o.B.data(), sizeof(int) * m);
    std::memcpy(d.data(), o.d.data(), sizeof(double) * n); std::memcpy(ubN.data(), o.ubN.data(), sizeof(double) * n);
    std::memcpy(Nv.data(), o.Nv.data(), sizeof(int) * n); std::memcpy(atU.data(), o.atU.data(), n);
    valid = o.valid;
  }
  // changes of the data that keep the dictionary dual feasible
  void colSetUb(int j, double u) {      // the upper bound of the nonbasic variable of column j becomes u
    if (atU[j]) { double dl = u - ubN[j]; if (dl != 0) { const double* aj = &a[(size_t)j * ms]; for (int i = 0; i < m; i++) cur[i] -= aj[i] * dl; z += d[j] * dl; } if (u == 0) atU[j] = 0; }
    ubN[j] = u;
  }
  void colRhs(int j, double dl) {       // the row of the nonbasic slack of column j gets its right side changed by dl
    const double* aj = &a[(size_t)j * ms]; for (int i = 0; i < m; i++) cur[i] += aj[i] * dl; z -= d[j] * dl;
  }
  // Against dual degeneracy: every reduced cost that is zero moves by a small amount (xi to 2 xi, by a hash of the
  // variable and the seed) to the side that keeps the dictionary dual feasible.  This is a change of the cost of a
  // nonbasic variable, so nothing else in the dictionary moves.  Each dual pivot then lowers the objective strictly.
  // The duals of a perturbed dictionary are still nonnegative weights of rows: the search's exact check takes them as
  // they are (it holds for any weights), so the perturbation costs at most a failed check, never a wrong prune.
  void perturb(unsigned seed, double xi) {
    for (int j = 0; j < n; j++) if (std::fabs(d[j]) < 1e-12) {
      unsigned h = (unsigned)Nv[j] * 2654435761u + seed * 40503u; h ^= h >> 15; h *= 2246822519u; h ^= h >> 13;
      double e = xi * (1.0 + (double)(h & 0xffff) / 65536.0);
      if (atU[j]) { d[j] += e; z += e * ubN[j]; } else d[j] -= e;
    }
  }
  void delCol(int j) {                  // a nonbasic variable fixed at 0 leaves the dictionary
    int k = n - 1;
    if (j != k) { std::memcpy(&a[(size_t)j * ms], &a[(size_t)k * ms], sizeof(double) * m); d[j] = d[k]; ubN[j] = ubN[k]; Nv[j] = Nv[k]; atU[j] = atU[k]; }
    n--;
  }
  void delRow(int i) {                  // a row with a basic slack leaves the dictionary
    int k = m - 1;
    if (i != k) { for (int j = 0; j < n; j++) { double* aj = &a[(size_t)j * ms]; aj[i] = aj[k]; } cur[i] = cur[k]; ubB[i] = ubB[k]; B[i] = B[k]; }
    m--;
  }
  // a new row sum_{l in labs} x_l <= rhs with its slack (id) basic; posB[l], posN[l]: the row or column of label l, or -1
  void addRow(int id, const int* labs, int nl, double rhs, const int* posB, const int* posN) {
    if (m == ms) growRows(m);
    double val = rhs; if ((int)rbuf.size() < ncap) rbuf.resize(ncap);
    double* rb = rbuf.data(); for (int j = 0; j < n; j++) rb[j] = 0;
    for (int q = 0; q < nl; q++) { int l = labs[q]; int k = posN[l];
      if (k >= 0) { rb[k] += 1.0; val -= atU[k] ? ubN[k] : 0.0; }
      else { int i = posB[l]; if (i < 0) continue; val -= cur[i]; for (int j = 0; j < n; j++) rb[j] -= a[(size_t)j * ms + i]; } }
    for (int j = 0; j < n; j++) a[(size_t)j * ms + m] = rb[j];
    cur[m] = val; B[m] = id; ubB[m] = INF; m++;
  }
  // dual simplex from a dual feasible dictionary.  true: a primal feasible optimum, or (stoppedEarly) z < stopBelow.
  // false: why = 2 means that the LP has no feasible point (a row cannot be repaired); otherwise trouble.
  bool dualSimplex(int maxIt, double stopBelow) {
    int it = 0, degen = 0; why = 0; stoppedEarly = false; lastIt = 0;
    if (WDEVEX) { if ((int)dw.size() < ms) dw.resize(ms); for (int i = 0; i < m; i++) dw[i] = 1.0; }
    if (z < stopBelow) { stoppedEarly = true; return true; }
    while (true) {
      if (++it > maxIt) { why = 1; return false; }
      bool bland = degen > 20;
      int r = -1; bool toUpper = false;
      const double* C = cur.data(); const double* UB = ubB.data();
      if (bland) {   // the infeasible basic variable with the least id
        for (int i = 0; i < m; i++) {
          double v = C[i]; double ub = UB[i];
          bool lo = v < -1e-9, hi = ub < INF && v > ub + 1e-9;
          if ((lo || hi) && (r < 0 || B[i] < B[r])) { r = i; toUpper = hi; }
        }
      } else if (WDEVEX) {   // the first row with the largest violation squared over its weight
        const double* W = dw.data(); double* SCR = F.data(); double mx = 0; int i = 0;   // (F is free here: the pivot fills it later)
#ifdef __ARM_NEON
        float64x2_t vm = vdupq_n_f64(0); const float64x2_t eps = vdupq_n_f64(1e-9), zero = vdupq_n_f64(0);
        for (; i + 2 <= m; i += 2) { const float64x2_t c = vld1q_f64(C + i); const float64x2_t v = vmaxq_f64(vnegq_f64(c), vsubq_f64(c, vld1q_f64(UB + i)));
          const float64x2_t sc = vbslq_f64(vcgtq_f64(v, eps), vdivq_f64(vmulq_f64(v, v), vld1q_f64(W + i)), zero); vst1q_f64(SCR + i, sc); vm = vmaxq_f64(vm, sc); }
        mx = vmaxvq_f64(vm);
#endif
        for (; i < m; i++) { const double a = -C[i], b = C[i] - UB[i]; const double v = a > b ? a : b; const double sc = v > 1e-9 ? v * v / W[i] : 0.0; SCR[i] = sc; if (sc > mx) mx = sc; }
        if (mx > 0) for (i = 0; i < m; i++) if (SCR[i] == mx) { r = i; toUpper = (C[i] - UB[i]) > -C[i]; break; }
      } else {       // the first row with the largest violation of a bound: max(-cur, cur - ub) over the rows (ub = INF never wins)
        double mx = -INF; int i = 0;
#ifdef __ARM_NEON
        float64x2_t vm = vdupq_n_f64(-INF);
        for (; i + 2 <= m; i += 2) { float64x2_t c = vld1q_f64(C + i); vm = vmaxq_f64(vm, vmaxq_f64(vnegq_f64(c), vsubq_f64(c, vld1q_f64(UB + i)))); }
        mx = vmaxvq_f64(vm);
#endif
        for (; i < m; i++) { double a = -C[i], b = C[i] - UB[i]; double v = a > b ? a : b; if (v > mx) mx = v; }
        if (mx > 1e-9) for (i = 0; i < m; i++) { if (-C[i] == mx) { r = i; toUpper = false; break; } if (C[i] - UB[i] == mx) { r = i; toUpper = true; break; } }
      }
      if (r < 0) return true;
      double* A = a.data();
      int s = -1; double best = INF; int sdir = 0;
#ifdef RATIOBR
      for (int j = 0; j < n; j++) {
        int dir = atU[j] ? -1 : 1; double arj = A[(size_t)j * ms + r];
        double change = -arj * dir;
        if (toUpper ? change < -DPIV : change > DPIV) {
          double ratio = std::fabs(d[j]) / std::fabs(arj);
          if (ratio < best - 1e-12 || (ratio <= best + 1e-12 && s >= 0 && Nv[j] < Nv[s])) { best = ratio; s = j; sdir = dir; }
        }
      }
#else
      // The ratio test in two passes with the same arithmetic and the same choice (-DRATIOBR: the loop with a branch
      // per column, as before).  First the ratio of every column, INF for a column that cannot enter (no branch on
      // the data: which columns can enter is hard to predict); then the choice in the order of the columns.  A column
      // that can enter has |a| > DPIV and a finite ratio, and INF never passes either test once a column is chosen
      // (nor before: then s < 0 and INF < INF - 1e-12 is false).
      if ((int)rbuf.size() < ncap) rbuf.resize(ncap);
      double* rt = rbuf.data(); const double sgn = toUpper ? -1.0 : 1.0;
      for (int j = 0; j < n; j++) {
        const double arj = A[(size_t)j * ms + r]; const double change = atU[j] ? arj : -arj;
        const double q = std::fabs(d[j]) / std::fabs(arj);
        rt[j] = (sgn * change > DPIV) ? q : INF;
      }
      for (int j = 0; j < n; j++) {
        const double ratio = rt[j];
        if (ratio < best - 1e-12 || (ratio <= best + 1e-12 && s >= 0 && Nv[j] < Nv[s])) { best = ratio; s = j; sdir = atU[j] ? -1 : 1; }
      }
#endif
      if (s < 0) { why = 2; return false; }
      degen = (best <= 1e-12) ? degen + 1 : 0; if (best <= 1e-12) degenPivots++; if (bland) blandPivots++;
      double* as = A + (size_t)s * ms;
      double target = toUpper ? ubB[r] : 0.0;
      double tstep = (cur[r] - target) / (as[r] * sdir);
      if (!(tstep >= 0)) { why = 3; return false; }
      double* Cw = cur.data();
      for (int i = 0; i < m; i++) Cw[i] += -as[i] * sdir * tstep;
      z += d[s] * sdir * tstep;
      double enteringVal = (atU[s] ? ubN[s] : 0.0) + sdir * tstep;
      double p = as[r]; if (std::fabs(p) < 1e-9) { why = 4; return false; }
      double inv = 1.0 / p;
      for (int j = 0; j < n; j++) A[(size_t)j * ms + r] *= inv;
      double* Fp = F.data();
      for (int i = 0; i < m; i++) Fp[i] = as[i];
      Fp[r] = 0.0;
      for (int j = 0; j < n; j++) {
        if (j == s) continue;
        double* aj = A + (size_t)j * ms; const double arj = aj[r];
        if (arj == 0) continue;
        for (int i = 0; i < m; i++) aj[i] -= Fp[i] * arj;
        aj[r] = arj;
      }
      for (int i = 0; i < m; i++) as[i] = -Fp[i] * inv;
      as[r] = inv;
      if (WDEVEX) { double* W = dw.data(); const double wr = W[r]; int i = 0;
#ifdef __ARM_NEON
        const float64x2_t vi = vdupq_n_f64(inv), vw = vdupq_n_f64(wr);
        for (; i + 2 <= m; i += 2) { const float64x2_t al = vmulq_f64(vld1q_f64(Fp + i), vi); vst1q_f64(W + i, vmaxq_f64(vld1q_f64(W + i), vmulq_f64(vmulq_f64(al, al), vw))); }
#endif
        for (; i < m; i++) { const double al = Fp[i] * inv; const double x = al * al * wr; if (x > W[i]) W[i] = x; }
        const double y = wr * inv * inv; W[r] = y > 1.0 ? y : 1.0; }
      double ds = d[s];
      for (int j = 0; j < n; j++) d[j] -= ds * A[(size_t)j * ms + r];
      d[s] = -ds * inv;
      int leaving = B[r]; double leavingUb = ubB[r];
      B[r] = Nv[s]; ubB[r] = ubN[s]; cur[r] = enteringVal;
      Nv[s] = leaving; ubN[s] = leavingUb; atU[s] = toUpper ? 1 : 0;
      pivots++; lastIt = it;
      if (leaving < SLK && leavingUb == 0) delCol(s);   // a label fixed at 0 that left the basis
      if (z < stopBelow) { stoppedEarly = true; return true; }
    }
  }
};
