// test_dualstart.cc FILE: on dumped node LPs ("LP n m rem round"), the primal simplex from x = 0 (packlp.h's path) against
// the dual simplex from x = u that stops once z < rem - 1e-7 (the search prunes there).  Checks that both decide the same
// (prune or not; when not, the same optimum) and counts pivots by round and by decision.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include "packlp_fast.h"
int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "r"); char tag[8]; long long P[2][2] = {{0}}, Q[2][2] = {{0}}, cnt[2][2] = {{0}}; int disagree = 0, fails = 0, verfail = 0;
  while (fscanf(f, "%7s", tag) == 1) {
    int n, rem, round; size_t m; if (fscanf(f, "%d %zu %d %d", &n, &m, &rem, &round) != 4) break;
    std::vector<double> u(n), b(m); std::vector<std::vector<int>> rows(m);
    for (auto& x : u) if (fscanf(f, "%lf", &x) != 1) return 3;
    for (size_t i = 0; i < m; i++) { size_t k; if (fscanf(f, "%lf %zu", &b[i], &k) != 2) return 3; rows[i].resize(k); for (auto& c : rows[i]) if (fscanf(f, "%d", &c) != 1) return 3; }
    PackLPF p; if (!p.solve(n, rows, b, u.data())) { fails++; continue; }
    bool kill = p.z < rem - 1e-7; int rr = round > 0;
    PackLPF q; q.startAtUpper(n, rows, b, u.data());
    bool ok = q.dualSimplex(4 * (n + (int)m) + 100, rem - 1e-7);
    if (!ok) { fails++; continue; }
    bool qkill = q.stoppedEarly || q.z < rem - 1e-7;
    if (!q.stoppedEarly && !q.verify()) verfail++;
    if (qkill != kill || (!kill && std::fabs(q.z - p.z) > 1e-6)) { if (++disagree <= 5) printf("disagree: rem %d primal z %.6f dual z %.6f early %d\n", rem, p.z, q.z, (int)q.stoppedEarly); }
    P[rr][kill] += p.iters; Q[rr][kill] += q.iters; cnt[rr][kill]++;
  }
  for (int r = 0; r < 2; r++) for (int k = 0; k < 2; k++)
    printf("%s, %s: %lld LPs, primal pivots %.1f, dual-from-upper pivots %.1f\n", r ? "later rounds" : "first rounds", k ? "pruned" : "kept  ",
           cnt[r][k], (double)P[r][k] / std::max(1LL, cnt[r][k]), (double)Q[r][k] / std::max(1LL, cnt[r][k]));
  printf("disagreements %d, fails %d, verify fails %d\n", disagree, fails, verfail);
}
