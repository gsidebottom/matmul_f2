// test_warm2.cc [TRIALS]: packlp_warm.h against cold solves (packlp_fast.h) on random chains that mimic the search.
// A random packing LP is solved cold and its dictionary goes to a WarmLP.  Then, several levels deep: a label pos with
// room is taken (the rows with it lose one unit, its upper bound falls by one, the labels below it are fixed at 0, some
// other bounds fall), the dual simplex runs to the optimum, and the objective is compared with a cold solve of the same
// data; then a few random rows are added and compared again.  Also: at every early stop (z below a threshold) the cold
// optimum must be below the same threshold (every iterate is a valid dual bound).
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <cmath>
#include "packlp_warm.h"
struct Data { int n; std::vector<double> u, b; std::vector<std::vector<int>> rows; };
static double cold(const Data& D, bool& ok) { PackLPF p; ok = p.solve(D.n, D.rows, D.b, D.u.data()); return p.z; }
static void positions(const WarmLP& W, int n, std::vector<int>& posB, std::vector<int>& posN) {
  posB.assign(n, -1); posN.assign(n, -1);
  for (int j = 0; j < W.n; j++) if (W.Nv[j] < WarmLP::SLK) posN[W.Nv[j]] = j;
  for (int i = 0; i < W.m; i++) if (W.B[i] < WarmLP::SLK) posB[W.B[i]] = i;
}
int main(int argc, char** argv) {
  int trials = argc > 1 ? atoi(argv[1]) : 5000; std::mt19937_64 rng(7);
  long long cmp = 0, bad = 0, fails = 0, piv = 0, coldPiv = 0, early = 0, earlyBad = 0, infeasible = 0, primalBad = 0;
  for (int t = 0; t < trials; t++) {
    Data D; D.n = 8 + rng() % 30; int m = 10 + rng() % 60; D.u.resize(D.n); for (auto& x : D.u) x = 1 + rng() % 3;
    D.rows.resize(m); D.b.resize(m);
    for (int i = 0; i < m; i++) { for (int j = 0; j < D.n; j++) if (rng() % 4 == 0) D.rows[i].push_back(j); D.b[i] = 1 + rng() % 8; }
    PackLPF p; if (!p.solve(D.n, D.rows, D.b, D.u.data())) continue;
    std::vector<int> lab(D.n), rid(m); for (int j = 0; j < D.n; j++) lab[j] = j; for (int i = 0; i < m; i++) rid[i] = i;
    WarmLP W; W.fromPack(p, lab.data(), rid.data());
    std::vector<int> posB, posN;
    for (int level = 0; level < 6; level++) {
      // a label with room
      int pos = -1; for (int tries = 0; tries < 50 && pos < 0; tries++) { int l = rng() % D.n; if (D.u[l] < 1) continue; bool room = true;
        for (size_t i = 0; i < D.rows.size() && room; i++) for (int c : D.rows[i]) if (c == l && D.b[i] < 1) room = false; if (room) pos = l; }
      if (pos < 0) break;
      std::vector<char> has(D.rows.size(), 0);
      for (size_t i = 0; i < D.rows.size(); i++) for (int c : D.rows[i]) if (c == pos) has[i] = 1;
      for (size_t i = 0; i < D.rows.size(); i++) if (has[i]) D.b[i] -= 1;
      for (int l = 0; l < D.n; l++) { if (l < pos) D.u[l] = 0; else if (l == pos) D.u[l] -= 1; else if (rng() % 6 == 0 && D.u[l] > 0) D.u[l] -= 1; }
      // the same changes on the dictionary
      for (int j = 0; j < W.n; j++) { int v = W.Nv[j]; if (v < WarmLP::SLK) W.colSetUb(j, D.u[v]); else if (has[v - WarmLP::SLK]) W.colRhs(j, -1.0); }
      for (int i = 0; i < W.m; i++) { int v = W.B[i]; if (v < WarmLP::SLK) W.ubB[i] = D.u[v]; else if (has[v - WarmLP::SLK]) W.cur[i] -= 1.0; }
      for (int j = W.n - 1; j >= 0; j--) if (W.Nv[j] < WarmLP::SLK && W.ubN[j] == 0) W.delCol(j);
      bool ok; double zc = cold(D, ok); if (!ok) { fails++; break; }
      { PackLPF q; q.solve(D.n, D.rows, D.b, D.u.data()); coldPiv += q.iters; }
      // early stop at a threshold between the bounds
      WarmLP E; E.copyFrom(W); double thr = std::floor(zc) + (rng() % 2 ? 1.0 : 0.0) - 1e-7;
      if (E.dualSimplex(400, thr) && E.stoppedEarly) { early++; if (!(zc < thr + 1e-7)) earlyBad++; }
      long long p0 = W.pivots;
      if (!W.dualSimplex(400, -WarmLP::INF)) { if (W.why == 2) infeasible++; else fails++; break; }
      piv += W.pivots - p0; cmp++;
      if (std::fabs(W.z - zc) > 1e-7) { if (++bad <= 5) printf("trial %d level %d: cold %.9f warm %.9f\n", t, level, zc, W.z); break; }
      for (int i = 0; i < W.m; i++) if (W.cur[i] < -1e-7 || (W.ubB[i] < WarmLP::INF && W.cur[i] > W.ubB[i] + 1e-7)) { primalBad++; break; }
      // a few new rows
      int add = rng() % 4; positions(W, D.n, posB, posN);
      for (int q = 0; q < add; q++) { std::vector<int> row; for (int j = 0; j < D.n; j++) if (rng() % 4 == 0) row.push_back(j); double rhs = rng() % 6;
        D.rows.push_back(row); D.b.push_back(rhs); W.addRow(WarmLP::SLK + (int)D.rows.size() - 1, row.data(), (int)row.size(), rhs, posB.data(), posN.data()); }
      if (add) { double zc2 = cold(D, ok); if (!ok) { fails++; break; }
        if (!W.dualSimplex(400, -WarmLP::INF)) { if (W.why == 2) infeasible++; else fails++; break; }
        cmp++; if (std::fabs(W.z - zc2) > 1e-7) { if (++bad <= 5) printf("trial %d level %d (rows): cold %.9f warm %.9f\n", t, level, zc2, W.z); break; } }
    }
  }
  printf("comparisons %lld: different optimum %lld, primal infeasible results %lld, fails %lld, LP infeasible %lld; early stops %lld (wrong %lld); dual pivots a child %.1f (cold %.1f)\n",
         cmp, bad, primalBad, fails, infeasible, early, earlyBad, (double)piv / std::max(1LL, cmp), (double)coldPiv / std::max(1LL, cmp));
  return bad || earlyBad || primalBad ? 1 : 0;
}
