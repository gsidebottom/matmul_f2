// prints the order in which lineenum9vrf4 takes its frontier jobs: std::shuffle of 0..n-1 with mt19937_64(seed)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>
int main(int argc, char** argv) {
  size_t n = strtoull(argv[1], nullptr, 10); unsigned long long seed = strtoull(argv[2], nullptr, 10);
  std::vector<int> order(n); std::iota(order.begin(), order.end(), 0);
  std::mt19937_64 rng(seed); std::shuffle(order.begin(), order.end(), rng);
  for (int x : order) printf("%d\n", x);
}
