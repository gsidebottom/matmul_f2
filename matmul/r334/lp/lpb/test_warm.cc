// test_warm.cc [FILE]: PackLPF's warm path (addRow + dualSimplex) against its cold solve: on random packing LPs, and on
// the dumped node LPs of FILE if given.  For each LP: the cold optimum with all rows, and the optimum after a cold solve
// with the first rows and the others added in batches.  Prints mismatches of the objective (1e-6), fails, and pivots.
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <cmath>
#include "packlp_fast.h"
struct LP { int n; std::vector<double> u, b; std::vector<std::vector<int>> rows; };
static int bad = 0, fails = 0, whyc[5] = {0}, verfails = 0, MODE = 0; static long long coldPiv = 0, warmPiv = 0, coldRe = 0, trials = 0;
static void one(const LP& lp, std::mt19937_64& rng) {
  int m = (int)lp.rows.size(); PackLPF cold; if (!cold.solve(lp.n, lp.rows, lp.b, lp.u.data())) return;
  int k = MODE ? std::max(1, m - 1 - (int)(rng() % 30)) : 1 + rng() % std::max(1, m / 2);
  std::vector<std::vector<int>> first(lp.rows.begin(), lp.rows.begin() + k); std::vector<double> bf(lp.b.begin(), lp.b.begin() + k);
  PackLPF w; if (!w.solve(lp.n, first, bf, lp.u.data())) return;
  trials++; coldPiv += cold.iters;
  for (int i = k; i < m; ) {
    int batch = 1 + rng() % 10; int i0 = i;
    for (int q = 0; q < batch && i < m; q++, i++) w.addRow(lp.rows[i], lp.b[i]);
    int it0 = w.iters;
    if (!w.dualSimplex()) { fails++; whyc[w.why]++; return; }
    if (!w.verify()) { verfails++; return; }
    warmPiv += w.iters - it0;
    // the cold solve of the same rows, for the pivot comparison
    std::vector<std::vector<int>> pre(lp.rows.begin(), lp.rows.begin() + i); std::vector<double> bp(lp.b.begin(), lp.b.begin() + i);
    PackLPF c2; c2.solve(lp.n, pre, bp, lp.u.data()); coldRe += c2.iters; (void)i0;
  }
  if (std::fabs(w.z - cold.z) > 1e-6) { if (++bad <= 5) {
    printf("mismatch: cold %.9f warm %.9f (n %d, m %d, first rows %d)\n", cold.z, w.z, lp.n, m, k);
    std::vector<double> x; w.primal(x); double sx = 0, worstRow = 0, worstBnd = 0; for (int j = 0; j < lp.n; j++) { sx += x[j]; worstBnd = std::max({worstBnd, -x[j], x[j] - lp.u[j]}); }
    for (int i = 0; i < m; i++) { double a = 0; for (int c : lp.rows[i]) a += x[c]; worstRow = std::max(worstRow, a - lp.b[i]); }
    double dinf = 0; int nbad = 0;
    for (int j = 0; j < w.n; j++) { double dj = w.d[j]; double v = w.atU[j] ? -dj : dj; if (v > 1e-9) { nbad++; dinf = std::max(dinf, v); } }
    printf("  warm: sum x %.9f, worst row excess %.3g, worst bound excess %.3g, dual infeasible columns %d (worst %.3g)\n", sx, worstRow, worstBnd, nbad, dinf);
  } }
}
int main(int argc, char** argv) {
  std::mt19937_64 rng(1); MODE = getenv("SEARCHLIKE") != nullptr;
  for (int t = 0; t < 20000; t++) {
    LP lp; lp.n = 10 + rng() % 30; int m = 10 + rng() % 120;
    lp.u.resize(lp.n); for (auto& x : lp.u) x = 1 + rng() % 3;
    lp.rows.resize(m); lp.b.resize(m);
    for (int i = 0; i < m; i++) { for (int j = 0; j < lp.n; j++) if (rng() % 4 == 0) lp.rows[i].push_back(j); lp.b[i] = rng() % 9; }
    one(lp, rng);
  }
  printf("random: %lld LPs, mismatches %d, dual fails %d (iterations %d, no entering %d, negative step %d, small pivot %d); dual pivots %lld vs cold re-solves %lld\n",
         trials, bad, fails, whyc[1], whyc[2], whyc[3], whyc[4], warmPiv, coldRe);
  if (argc > 1) {
    bad = fails = verfails = 0; for (int& x : whyc) x = 0; coldPiv = warmPiv = coldRe = trials = 0;
    FILE* f = fopen(argv[1], "r"); char tag[8];
    while (fscanf(f, "%7s", tag) == 1) {
      LP lp; size_t m; if (fscanf(f, "%d %zu", &lp.n, &m) != 2) break;
      lp.u.resize(lp.n); for (auto& x : lp.u) if (fscanf(f, "%lf", &x) != 1) return 3;
      lp.b.resize(m); lp.rows.resize(m);
      for (size_t i = 0; i < m; i++) { size_t k; if (fscanf(f, "%lf %zu", &lp.b[i], &k) != 2) return 3; lp.rows[i].resize(k); for (auto& c : lp.rows[i]) if (fscanf(f, "%d", &c) != 1) return 3; }
      if (m >= 2) one(lp, rng);
    }
    printf("dumped: %lld LPs, verify fails %d, mismatches %d, dual fails %d (iterations %d, no entering %d, negative step %d, small pivot %d); dual pivots %lld vs cold re-solves %lld\n",
           trials, verfails, bad, fails, whyc[1], whyc[2], whyc[3], whyc[4], warmPiv, coldRe);
  }
}
