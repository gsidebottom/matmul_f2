// test_dual.cc: PackLP's dual simplex (packlp_w.h) against its cold solve on random packing LPs like the node LPs of the
// profile search: max sum x_j, sum_{j in S_i} x_j <= b_i, 0 <= x_j <= u_j (u_j in 1..3, b_i in 0..8, |S_i| about n/4).
// For each LP: the optimum with all rows (cold), and the optimum after a cold solve with the first rows and the others
// added in batches with addRow + dualSimplex. Prints mismatches and the pivots of both.
// build: clang++ -O2 -std=c++17 test_dual.cc -o test_dual
#include <cstdio>
#include <random>
#include <vector>
#include <cmath>
#include "packlp_w.h"

int main(int argc, char** argv) {
  int trials = argc > 1 ? atoi(argv[1]) : 2000;
  std::mt19937_64 rng(1);
  long long coldPiv = 0, warmPiv = 0, coldTot = 0; int bad = 0, fails = 0, stalls = 0; int whyc[5] = {0};
  for (int t = 0; t < trials; t++) {
    int n = 20 + rng() % 44, m = 10 + rng() % 120;
    std::vector<std::vector<int>> rows(m); std::vector<double> b(m), u(n);
    for (int j = 0; j < n; j++) u[j] = 1 + rng() % 3;
    for (int i = 0; i < m; i++) { for (int j = 0; j < n; j++) if (rng() % 4 == 0) rows[i].push_back(j); b[i] = rng() % 9; }
    PackLP cold; if (!cold.solve(n, rows, b, u.data())) { fails++; continue; }
    coldPiv += cold.iters; coldTot++;
    int k = 1 + rng() % std::max(1, m / 3);
    std::vector<std::vector<int>> first(rows.begin(), rows.begin() + k); std::vector<double> bf(b.begin(), b.begin() + k);
    PackLP w; if (!w.solve(n, first, bf, u.data())) { fails++; continue; }
    long long piv = w.iters; bool ok = true;
    for (int i = k; i < m && ok; ) {
      int batch = 1 + rng() % 10;
      for (int q = 0; q < batch && i < m; q++, i++) w.addRow(rows[i], b[i]);
      int it0 = w.iters;
      if (!w.dualSimplex()) { ok = false; stalls++; whyc[w.why]++; }
      piv += w.iters - it0;
    }
    if (!ok) continue;
    warmPiv += piv;
    if (std::fabs(w.z - cold.z) > 1e-6) {
      bad++;
      if (bad <= 5) printf("trial %d: n %d m %d: cold %.6f warm %.6f\n", t, n, m, cold.z, w.z);
    }
  }
  printf("trials %d: cold solves %lld (%.1f pivots each); warm: %lld pivots in all (cold first part + dual), mismatches %d, dual fails %d, cold fails %d\n",
         trials, coldTot, (double)coldPiv / std::max(1LL, coldTot), warmPiv, bad, stalls, fails);
  printf("dual fails by reason: iterations %d, no entering column %d, negative step %d, small pivot %d\n", whyc[1], whyc[2], whyc[3], whyc[4]);
}
