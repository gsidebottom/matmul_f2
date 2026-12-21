// bench_lp.cc FILE [REPEATS]: the node LPs dumped by lineenum9w (-DLPDUMP), solved by PackLP (packlp.h, his code) and by
// PackLPF (packlp_fast.h); checks that both give the same iterations, objective, primal and duals on every LP (== on
// doubles, so a zero of either sign counts as equal), then times each solver on all LPs, REPEATS passes, interleaved.
// build: clang++ -O3 -mcpu=native -std=c++17 -I.. bench_lp.cc -o bench_lp
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <vector>
#include <string>
#include "packlp_w.h"
#include "packlp_fast.h"

struct LP { int n; std::vector<double> u, b; std::vector<std::vector<int>> rows; };

int main(int argc, char** argv) {
  if (argc < 2) { fprintf(stderr, "usage: bench_lp FILE [REPEATS]\n"); return 2; }
  int reps = argc > 2 ? atoi(argv[2]) : 5;
  FILE* f = fopen(argv[1], "r"); if (!f) { perror(argv[1]); return 2; }
  std::vector<LP> lps; char tag[8];
  while (fscanf(f, "%7s", tag) == 1) {
    LP lp; size_t m; if (fscanf(f, "%d %zu", &lp.n, &m) != 2) break;
    lp.u.resize(lp.n); for (auto& x : lp.u) if (fscanf(f, "%lf", &x) != 1) return 3;
    lp.b.resize(m); lp.rows.resize(m);
    for (size_t i = 0; i < m; i++) { size_t k; if (fscanf(f, "%lf %zu", &lp.b[i], &k) != 2) return 3; lp.rows[i].resize(k);
      for (auto& c : lp.rows[i]) if (fscanf(f, "%d", &c) != 1) return 3; }
    lps.push_back(std::move(lp));
  }
  fclose(f);
  long long work = 0, piv = 0; int okA = 0, okB = 0, diff = 0;
  std::vector<double> xa, xb, ya, yb;
  for (size_t t = 0; t < lps.size(); t++) {
    const LP& lp = lps[t]; PackLP A; PackLPF Bf;
    bool ra = A.solve(lp.n, lp.rows, lp.b, lp.u.data()), rb = Bf.solve(lp.n, lp.rows, lp.b, lp.u.data());
    okA += ra; okB += rb; piv += A.iters; work += (long long)A.iters * lp.n * (long long)lp.rows.size();
    bool same = ra == rb && A.iters == Bf.iters && A.z == Bf.z;
    if (same && ra) { A.primal(xa); Bf.primal(xb); A.duals(ya); Bf.duals(yb); same = xa == xb && ya == yb; }
    if (!same && ++diff <= 5) fprintf(stderr, "LP %zu differs: ok %d %d iters %d %d z %.17g %.17g\n", t, ra, rb, A.iters, Bf.iters, A.z, Bf.z);
  }
  printf("%zu LPs: solved %d / %d, differences %d, pivots %lld, rows*cols*pivots %.3g\n", lps.size(), okA, okB, diff, piv, (double)work);
  double tA = 1e30, tB = 1e30; double sink = 0; PackLP RA; PackLPF RB;   // reused, as in the search
  for (int r = 0; r < reps; r++) {
    auto t0 = std::chrono::steady_clock::now();
    for (auto& lp : lps) { RA.solve(lp.n, lp.rows, lp.b, lp.u.data()); sink += RA.z; }
    auto t1 = std::chrono::steady_clock::now();
    for (auto& lp : lps) { RB.solve(lp.n, lp.rows, lp.b, lp.u.data()); sink += RB.z; }
    auto t2 = std::chrono::steady_clock::now();
    tA = std::min(tA, std::chrono::duration<double>(t1 - t0).count()); tB = std::min(tB, std::chrono::duration<double>(t2 - t1).count());
  }
  printf("best of %d passes: packlp %.3f s, packlp_fast %.3f s (%.2fx); %.2f and %.2f ns per rows*cols*pivot (sink %g)\n",
         reps, tA, tB, tA / tB, tA / work * 1e9, tB / work * 1e9, sink);
}
