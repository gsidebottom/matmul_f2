// keep_done_leaves FRONTIER STATE LEAVES OUT: keeps the leaves of the jobs that a search recorded as done.
// A leaf line of lineenum starts with the three elements of its job (a node of the depth-3 frontier, FRONTIER from
// DUMPFRONTIER: "index a,b,c"); STATE has a line "index nodes leaves seconds" for each finished job.  Writes the leaves of
// finished jobs to OUT and checks that each finished job has exactly the leaves its STATE line counts.  Used when a search
// is stopped and resumed: the jobs it had not finished run again and write their leaves again.
#include <cstdio>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
int main(int argc, char** argv) {
  if (argc != 5) { fprintf(stderr, "usage: keep_done_leaves FRONTIER STATE LEAVES OUT\n"); return 2; }
  std::unordered_map<std::string, int> idx; char buf[1 << 16];
  FILE* f = fopen(argv[1], "r"); if (!f) { perror(argv[1]); return 2; }
  int i; char p[256]; while (fscanf(f, "%d %255s", &i, p) == 2) idx[p] = i; fclose(f);
  std::vector<long long> want(idx.size() + 1, -1), got(idx.size() + 1, 0);
  f = fopen(argv[2], "r"); if (!f) { perror(argv[2]); return 2; }
  long long nn, lf; double sec; while (fscanf(f, "%d %lld %lld %lf", &i, &nn, &lf, &sec) == 4) want[i] = lf; fclose(f);
  FILE* in = fopen(argv[3], "r"); FILE* out = fopen(argv[4], "w"); if (!in || !out) { perror("open"); return 2; }
  long long kept = 0, dropped = 0, bad = 0;
  while (fgets(buf, sizeof buf, in)) {
    size_t n = strlen(buf); if (n == 0 || buf[n - 1] != '\n') { bad++; continue; }
    int sp = 0; size_t k = 0; std::string key;
    for (; k < n && sp < 3; k++) { if (buf[k] == ' ' || buf[k] == '\n') { sp++; if (sp < 3) key += ','; } else key += buf[k]; }
    auto it = idx.find(key); if (it == idx.end()) { bad++; continue; }
    if (want[it->second] >= 0) { got[it->second]++; kept++; fputs(buf, out); } else dropped++;
  }
  fclose(in); if (fclose(out) != 0) { perror("close"); return 2; }
  long long jobs = 0, mism = 0;
  for (size_t j = 0; j < want.size(); j++) if (want[j] >= 0) { jobs++; if (got[j] != want[j]) { if (++mism <= 5) fprintf(stderr, "job %zu: %lld leaves, state %lld\n", j, got[j], want[j]); } }
  printf("kept %lld leaves of %lld finished jobs, dropped %lld of unfinished jobs, bad lines %lld, jobs with another count %lld\n", kept, jobs, dropped, bad, mism);
  return (bad || mism) ? 1 : 0;
}
