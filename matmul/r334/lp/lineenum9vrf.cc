// lineenum9vrf.cc (matmul_f2, 2026-12-20 and 21): a modified copy of enum/lineenum9vr.cc of the B334 search programs of
// T. S. Tomar (https://github.com/tejasvi/rank444-f2, release v1.1, B334-search.zip; Zenodo version 1.1,
// doi:10.5281/zenodo.23761132), under the Apache License 2.0.  Without build flags and environment switches it is his
// search node for node.  Changes (marked "lineenum9vrf:" below).  Each keeps the leaves: a node is pruned only by his
// exact integer check of a dual (certB), and the new switches only change which duals are found and which nodes are
// visited.
//  LP of a node
//  - -DFASTLP: the LP is solved by packlp_fast.h (the pivots of packlp.h, with the dictionary kept by columns).
//  - INHTAU=t (environment): with --inherit 1 a child takes from its parent's final LP only the rows whose slack is at
//    most t at the parent's optimum (default: all rows, as before).
//  - WARMX=1, with WXI=x and WTAU=t (-DFASTLP): the final dictionary of a node's LP is kept (packlp_warm.h, one a depth).
//    A child copies it, applies its own data (one label taken: the rows with it have one unit less room, bounds fall,
//    the labels below it are fixed at 0; rows with a basic slack above t leave) and runs a dual simplex that stops as
//    soon as the objective is below the number of open slots.  WXI is the size of a perturbation of the zero reduced
//    costs (1e-8 in the runs): without it 97% of the dual pivots leave the objective as it is.  A node that the dual
//    simplex leaves feasible goes through the same separation as before.  On any trouble the LP is solved cold.
//  - FREEX=1: a free child.  If the final LP point of the parent has at least one unit on the child's label and nothing
//    on the labels below it, that point minus one unit is feasible for the child, so its LP cannot prune it: no LP is
//    solved, and the parent's dual serves for the fixing step (lpFix holds for any dual).
//  - SKIPX=2: when a dual ends a child at its own node, the same dual is checked at the parent's state for all labels
//    above the child's: if it shows that they cannot fill the open slots, the later children are not visited.  Before
//    the first child the kept duals are tried in the same way for the labels above the first label of the node's LP
//    point.  (SKIPX=1 and 3 add an LP over those labels: slower.  SKIPX=4: only the check after an ended child.)
//  Masks and lookahead
//  - -DNW=1 (IPs of at most 64 labels, such as the planes): masks of one 64-bit word; a lookahead (prep) without loads
//    by row id: the need of every active row from popcounts of the multiplicity masks MM[0..2], the weights of all rows
//    in one pass, kept in arrays by depth (acap, aneed, amask); without --cert no sort of the active rows by slack:
//    post() scans their slack bytes 16 at a time; a kept dual has its label part computed once (DualW, certBw), so a
//    repeated check costs its rows and the few labels that it does not cover.
//  Changes of 2026-12-23 (each keeps the nodes and the leaves of every job; the search of deep sub-jobs of class 683 takes
//  about a third fewer CPU cycles with them: ../runs/gate/search_speed_2026-12-23.txt)
//  - -DNW=1: the need of a row at a node comes from its need at the parent (one slot less is open; one more when the
//    row has the label that was added), in the pass of prep() that keeps the active rows and in post().  The slack
//    bytes of prep() are written 16 rows at a time when no row of the block binds.  post() takes whole blocks of 16
//    rows (the weight of every row outside its mask against its need, with no branch on the data).  add() and undo()
//    keep the counts of all rows as bytes and take a label's rows as a 0/1 vector (INCD; DENSEX=0 in the
//    environment: the lists of rows).  -DNEEDPC and -DPOSTROWS: the steps as before; -DCHECKNEED and -DCHECKPOST:
//    both ways at every node, compared.
//  - The last open slot (LASTX, default on; LASTX=0: the general step): every allowed label from pos on that keeps
//    the sequence canonical is a leaf, so the node needs no lookahead and no LP, and a leaf needs no add().  The LP
//    calls at that depth go away.
//  - -DNW=1: his check of every leaf (a recount of all rows from the incidence lists) is done first from the row
//    masks (verifyLeafFast); his check still decides every leaf that the fast recount does not accept (VLFAST=0:
//    only his check; -DCHECKLEAF: both on every leaf).
//  - packlp_warm.h: the ratio test of the dual simplex without a branch on the data, with the same arithmetic and
//    the same choice.
//  - Scratch buffers that only grow, and the two buffers of the sort by slack only with --cert.
//  Changes of 2026-12-23, for the point searches (IPs of 255 labels and 417,000 rows; the first two keep the nodes and
//  the leaves of every job; ../runs/gate/point_speed_2026-12-23.txt)
//  - SEPT=1 (environment; default 0): the separation pass by bit planes (State::sepScanBits).  The rows are the bits
//    of one bitmap a label; for 64 rows at a time the pass adds up, in binary, the labels of the LP point by their
//    weights and twice the counts, and compares with twice the caps.  The rows that go on to their exact sum are the
//    rows of the pass by rows, in its order.
//  - -DNW > 1: the lookahead keeps the active rows with their masks and needs by depth and reads them in one pass, as
//    the build of one word does (WIDEX=0 in the environment: his loops, as before).
//  - packlp_warm.h: WDEVEX=1 (environment; default 0) takes the leaving row of the dual simplex by Devex weights.
//    The LPs take other paths with it (and with a smaller WTAU): other duals, other fixings, the same leaves.
//  - HOTX=n (environment; default 0): a warm LP looks first at a ring of the n rows that entered LPs at its depth last
//    and at the rows that the child dropped from its parent's dictionary for their slack; the pass over all rows runs
//    only in a round in which none of these is violated.  Other rows enter the LPs: other duals, the same leaves.
//  - PLANEX=1 (environment; default 0; with SEPT=1): the counts of the rows are kept only as bit planes, which add()
//    and undo() change in place with the bitmap of the label; every reader takes a count through cntOf.  The same
//    search (-DCHECKCNT keeps the byte counts too and compares at every read and after every add).
//  - For a point IP run_plane4.sh also gives --look 8: the lookahead keeps the 256 rows of the two largest kinds and
//    not the 10,795 rows of the kind below, which cost a fifth of the time for half a percent of the nodes.
//  Runs
//  - DRAINFILE=f, DRAINAFTER=s (environment): a clean stop; once f exists (or after s seconds) no new job starts, the
//    started jobs and their donated pieces finish and are recorded, and the run ends with "DRAINED" (exit code 4).
//  - LEAFBUF=n (environment, default 65536): a thread keeps its leaves in a buffer and writes whole lines in blocks of
//    n bytes, and at the end of every job and of every donated piece, before the job's state line is written.  A stopped
//    run can so lack leaves only of jobs that have no state line.  LEAFBUF=0 writes each leaf at once, as his search
//    does (the safest way; with 12 threads on the leaf-rich jobs of plane 658 the threads waited 23% of their time for
//    the lock of the leaf file).  The lines of the leaf file come in another order; the set of lines is the same.
//  - STATEMARK=1 (environment): the state line of a finished job is not appended to the state file; it goes into the
//    leaf output as a line "#S <state line>", after the leaves of the job.  For a leaf output that is a pipe to
//    ../leafcheck, which checks the leaves while the search runs and appends the state line when every leaf before
//    it has its verdict; the state file is still read at the start, so a resume works as before.
//  - The counters of the new parts are kept by thread and added up at the end.
//  Kept for measurements
//  - --warmlp: after the first round of a node's cold LP, the separated rows are added to the last dictionary and a dual
//    simplex restores feasibility.  Off by default: slower in the plane searches.
//  - -DLPSTATS, -DLPDUMP=k with LPDUMPFILE, -DCHECKNEED: statistics, a dump of every k-th node LP, and checks of the
//    popcount needs against the counts that add() keeps and of certBw against certB.
// The options change the list of depth-3 jobs that a search collects, and a state file names jobs by their place in
// that list: a resumed run takes the list of the first run (--frontierfile, as run_plane3.sh does).
// The header of lineenum9vr.cc follows.
// Derived from lineenum9x, a version of the profile search of the <3,3,3> project (released as cpp/enum/lineenum9qe.cc in
// rank333-f2, Apache-2.0, doi:10.5281/zenodo.23236154). Changed here: row ids in 'O' and 'P' records are varints (magic 'LEB9').
// lineenum9x: lineenum9w + work stealing inside frontier jobs (--donate D, default 0 = off), as lineenum7s: idle workers take
// donated subtrees (depth < D) once the job list is exhausted; a job's state line is written when its root and all pieces end.
// Disabled with --cert, --budget or frontier collection.  Same tree and leaves; only who runs which subtree changes.
// Exhaustive enumeration of the solutions of a line-lemma occupation IP dumped by profS --dumpip.
// A solution is a multiset of R labels (points of V = A/E) with m(U) <= cap(U) for every dumped subspace U.
// Search: labels in nondecreasing order; a label is "allowed" while its multiplicity is below its point cap and
// no saturated subspace contains it, so every cap holds by construction.  Lookahead: for subspaces U of large
// dimension, the remaining slots that cannot go inside U must be fillable by allowed labels >= pos outside U.
// Symmetry: orderly generation under the dumped group G_E (sorted label sequence lex-min in its orbit; prefixes
// of canonical sequences are canonical, so each orbit is produced exactly once).
// LP bound (--lp dmin dmax): at nodes of depth dmin..dmax, prune when the LP relaxation of the remaining slots over
// the label suffix is < rem, certified by an exact integer weak-duality check (see State::lpPrune).
// --roots f K: the jobs are the nodes K levels below each label prefix listed in f (one per line, comma-separated).
// --root v1,..,vk: the jobs are the --frontier nodes of the subtree of that node (replayed with every check).
// --budget B --heavy f: a job visiting more than B nodes is abandoned (not recorded as done) and its prefix appended to f.
// --subroot D IX: the jobs are the --frontier nodes of the subtree of node IX of the depth-D frontier (split a heavy job).
// --cert P (lineenum3): write a proof trace of every completed search block to P_t<thread>.bin (jobs) and P_top.bin (the
// part above the frontier), for the independent checker lechk.  Replays of a subtree root (job, --root, --roots,
// --subroot) add the prefix labels only (no LP fixing along the prefix), so every block is self-contained.
// Record format (all integers little-endian, v = LEB128 varint, labels in search order):
//   block: 'T' n vec16*n frontierD8 | 'J' n vec16*n ;  node records ... ;  'Z' v(nodes)
//   node:  'L' leaf | 'F' frontier node | 'K' dual (LP kill over labels >= pos) |
//          'O' cut8 kind8 [row16 if kind 1] hasDual8 [dual] { 'C' label8 child }* 'E'
//          (no completion uses only labels >= cut: kind 0 cut = N, 1 row bound, 2 total weight, 3 LP-forced label cut)
//   child: node record, or 'P' kind8 [row16]: the child fails the lookahead after it is added (labels >= its label)
//   dual:  v(n) { row16 v(Y) }*n  (exact weak-duality certificate, scale 2^30)
// Usage: lineenum ipfile [--estimate K] [--threads T] [--frontier D] [--state f] [--out f] [--look kmin] [--seed s]
//        [--order f] [--check sols] [--lp dmin dmax] [--lpadd K] [--dumpnodes D] [--maxjobs K] [--skipk k]
#include <bits/stdc++.h>
#include <condition_variable>
#include <thread>
#include <atomic>
#include <mutex>
#include <unistd.h>
#ifdef __ARM_NEON
#include <arm_neon.h>
// NEON loads and stores take uint64_t*, which is unsigned long on Linux; u64 of this file is unsigned long long
// (the same 64 bits, and the same type as uint64_t on macOS)
#define LD2(p) vld1q_u64((const uint64_t*)(p))
#define ST2(p,v) vst1q_u64((uint64_t*)(p),(v))
#endif
#include "packlp_w.h"
#include "packlp_fast.h"
#include "packlp_warm.h"
typedef unsigned long long u64;
// lineenum9vrf: NW 64-bit words a mask (his 4: 256 labels; NW=1 for the IPs of planes and smaller, at most 64 labels)
#ifndef NW
#define NW 4
#endif
struct M128 { u64 w[NW]; };   // lineenum9: 256-label masks (point quotients have 255 cosets); the type name is kept
static inline M128 AND(M128 x,M128 y){ M128 r; for(int q=0;q<NW;q++) r.w[q]=x.w[q]&y.w[q]; return r; }
static inline M128 ANDN(M128 x,M128 y){ M128 r; for(int q=0;q<NW;q++) r.w[q]=x.w[q]&~y.w[q]; return r; }
static inline int PC(M128 x){ int s=0; for(int q=0;q<NW;q++) s+=__builtin_popcountll(x.w[q]); return s; }
static inline bool TST(M128 x,int l){ return (x.w[l>>6]>>(l&63))&1; }
static inline void CLR(M128& x,int l){ x.w[l>>6]&=~(1ULL<<(l&63)); }
static inline void SET(M128& x,int l){ x.w[l>>6]|=(1ULL<<(l&63)); }
static inline bool NZ(M128 x){ u64 o=0; for(int q=0;q<NW;q++) o|=x.w[q]; return o!=0; }
#define FORBITS(m,l,BODY) for(int q_=0;q_<NW;q_++) for(u64 w_=(m).w[q_]; w_; w_&=w_-1){ int l=64*q_+__builtin_ctzll(w_); BODY; }
static int R,N; static std::vector<int> vecs; static int ub[256]; static std::vector<char> SEPSKIP; static const char* SEPSKIPF=nullptr;   // lineenum9x: rows never separated (dominated: implied for the LP)
struct Row { M128 mask; int cap,size,k; };
static std::vector<Row> rows; static std::vector<std::vector<int>> inc; static std::vector<int> look; static int LOOKK=7;
static std::vector<std::vector<int>> G; static M128 suf[257];
static std::mutex outmu; static FILE* OUT=nullptr; static std::atomic<long long> nleaf{0};
static int DUMPD=-1; static std::vector<int> ORD; static std::mutex dumpmu;
static const char* CERTP=nullptr; static std::mutex certmu;
static int DONATE_D=0; struct Piece { int ix; std::vector<int> seq; M128 a,b,c; /* allowed,r2,r3 at the donation point (carry LP fixes) */ }; static std::mutex qmu; static std::condition_variable qcv; static std::deque<Piece> PQ;
static std::atomic<int> idleN{0}; static std::atomic<int>* gOut=nullptr; static std::atomic<long long> donatedN{0}; static long long BUDGET_G=0;
static std::set<int> SKIPK; static int FRONTIER_D=-1; static bool collecting=false; static std::vector<std::vector<int>> frontier;

// HiGHS C API (libhighs.so.1 shipped in the highspy wheel; HighsInt is 32-bit there)
extern "C" {
void* Highs_create(void); void Highs_destroy(void*);
int Highs_passLp(void*,int,int,int,int,int,double,const double*,const double*,const double*,const double*,const double*,const int*,const int*,const double*);
int Highs_run(void*); int Highs_getModelStatus(const void*); double Highs_getObjectiveValue(const void*);
int Highs_getSolution(const void*,double*,double*,double*,double*);
int Highs_setBoolOptionValue(void*,const char*,int); int Highs_setStringOptionValue(void*,const char*,const char*); int Highs_setIntOptionValue(void*,const char*,int);
int Highs_addRows(void*,int,const double*,const double*,int,const int*,const int*,const double*);
double Highs_getInfinity(const void*);
}
static bool FREEX=getenv("FREEX")&&atoi(getenv("FREEX"))>0; static std::atomic<long long> lpFreeT{0};
static bool SIDID=false;
static std::vector<u64> SBT, SKP, SKLT; static size_t NWR=0;   // SEPT: SBT[l*NWR+w] has a bit for every separable row with the label l; SKP[p*NWR+w]: bit p of the caps
// lineenum9vrf: the separation pass (State::sepScan).  SEPHALF=1 (environment; the default): the rows that pass the
// popcount bound get a second bound in halves before their exact sum; the rows found are the same.  SEPSTOP=k (default
// 0: off): the pass of a warm LP scans the rows in blocks of SEPBLK rows (default 4096) from a moving start and ends
// after the block in which the number of violated rows reaches k; the next pass goes on from the next block.  A pass
// that finds no violated row has scanned every row, so a kept node is still a node whose point no row violates.
static bool SEPHALF=getenv("SEPHALF")?atoi(getenv("SEPHALF"))!=0:true;
static int SEPSTOP=getenv("SEPSTOP")?atoi(getenv("SEPSTOP")):0, SEPBLK=getenv("SEPBLK")?atoi(getenv("SEPBLK")):4096;
// SEPT=1 (environment; default 0): the separation pass by bit planes (State::sepScanBits): the same rows in the same
// order as the pass by rows, so the search is the same search.  For IPs with many rows (the point searches).
static bool SEPT=getenv("SEPT")&&atoi(getenv("SEPT"))>0;
// WIDEX=0 (environment; default 1): in a build of more than one word (NW > 1) the lookahead takes his loops; with the
// default it keeps the active rows with their masks and needs by depth and reads them in one pass, as the build of
// one word does (the same lookahead: the same nodes).
static bool WIDEX=getenv("WIDEX")?atoi(getenv("WIDEX"))!=0:true;
// HOTX=n (environment; default 0: off): a warm LP looks first at the n rows that entered LPs at its depth last (the
// rows that its siblings and cousins violated); when its point violates some of them, they enter the LP and the pass
// over all rows waits for a round in which none of them is violated.  A node is still kept only after a pass over all
// rows that finds no violated row, and every prune passes the exact check of its dual, so the leaves are the same.
static int HOTX=getenv("HOTX")?atoi(getenv("HOTX")):0;
// PLANEX=1 (environment; default 0; needs SEPT=1 and an IP whose rows are all separable): the counts of the rows are
// kept only as bit planes (State::cplane, five words of digits for every 64 rows), which add() and undo() change in
// place with the bitmap of the label; a row of the label whose count reaches its cap is found by a comparison of the
// planes with the planes of the caps.  The byte counts and the lists of a label's rows are not touched (a label of a
// point IP is in 29,000 rows).  Every reader takes a count from the planes (cntOf).  The same search.
static bool PLANEX=getenv("PLANEX")&&atoi(getenv("PLANEX"))>0;
static double WXI=getenv("WXI")?atof(getenv("WXI")):0; static std::atomic<long long> wCertRetry{0};
static bool WARMX=getenv("WARMX")&&atoi(getenv("WARMX"))>0; static double WTAU=getenv("WTAU")?atof(getenv("WTAU")):0.5;
static std::atomic<long long> wCalls{0}, wKills{0}, wKept{0}, wFallback{0}, wPivots{0}, wFreeBad{0};
static std::atomic<long long> gSbScans{0}, gSbChunks{0}, gSbCand{0}, gSbPlanes{0};
static std::atomic<long long> gHotChecks{0}, gHotHits{0}, gHotRows{0}, gHotViol{0};
static int SKIPX=getenv("SKIPX")?atoi(getenv("SKIPX")):0; static std::atomic<long long> skLazy{0}, skLazyOk{0}, skTests{0}, skW{0}, skOwn{0}, skRing{0}, skSib{0}, skLP{0}, skLPok{0};
static long long LEAFBUF=getenv("LEAFBUF")?atoll(getenv("LEAFBUF")):65536;   // lineenum9vrf: bytes of leaves a thread keeps before it writes them (0: each leaf at once)
static const bool STATEMARK=getenv("STATEMARK")&&atoi(getenv("STATEMARK"))!=0;
static const char* DRAINF=getenv("DRAINFILE"); static std::atomic<long long> drainedAt{-1}; static double DRAINSECS=getenv("DRAINAFTER")?atof(getenv("DRAINAFTER")):0;
static bool WARMLP=false; static double INHTAU=getenv("INHTAU")?atof(getenv("INHTAU")):-1;
#ifdef LPDUMP
#include <mutex>
static FILE* LPDUMPF=fopen(getenv("LPDUMPFILE")?getenv("LPDUMPFILE"):"lpdump.txt","w"); static std::mutex LPDUMPM;
#endif
#ifdef LPSTATS
static std::atomic<long long> ST_solves[2], ST_piv[2], ST_m[2], ST_n[2], ST_calls{0}, ST_flips{0}, ST_gapC[17], ST_gapK[17], ST_free[2][2], ST_freeD[2][64], ST_cls[4][4]; static std::atomic<long long> ST_work[2];
#endif
static std::atomic<long long> plWarm{0}, plWarmFails{0}, plDualPivots{0};   // lineenum9vrf
static int SEPMODE=1, INHERIT=1; static const char* DONEPF=nullptr; static std::atomic<long long> plSolves{0}, plFails{0}, plPivots{0}, plFallback{0}; static bool USEPL=true;
static int LPMIN=1, LPMAX=-1, LPADD=100; static bool LPFIX=true; static int SIBK=0; static bool SIBSEED=false; static std::atomic<long long> lpSib[64]; static std::atomic<long long> lpCalls[64], lpKills[64], lpReuse[64], lpRounds{0}, lpFails{0}, lpFixed{0};

static std::vector<uint32_t> SID; static std::vector<u64> SW[NW]; static std::vector<uint8_t> SCAP; static bool VSEP=true; static const char* FRONTF=nullptr;
static std::vector<uint32_t> incF; static std::vector<int> incO; static std::vector<uint8_t> capv; static std::vector<int> allInc[256];
static std::vector<int> untracked; // rows not tracked during search (checked at leaves)
// lineenum9vrf: all rows by mask and cap for the recount of a leaf (verifyLeafFast); LASTX=0 takes the general step at
// the last open slot
static std::vector<u64> VLM; static std::vector<uint8_t> VLC; static std::atomic<long long> vlFast{0}, vlSlow{0};
static bool LASTX=getenv("LASTX")?atoi(getenv("LASTX"))!=0:true;
// lineenum9vrf: for add() and undo(): INCD[l*NRP+r] = 1 when the tracked row r has the label l, CAPD[r] = its cap
// (NRP: the number of rows, up to a multiple of 16; DENSEX=0 in the environment takes the lists of rows)
static std::vector<uint8_t> INCD, CAPD; static size_t NRP=0;
static std::atomic<long long> postBlocks{0};   // -DCHECKPOST: the blocks of post() that were checked
static inline int topk64(u64 x1,u64 x2,u64 x3,int k){ // max p with popcount(x1>>p)+popcount(x2>>p)+popcount(x3>>p) >= k, or -1
  if(__builtin_popcountll(x1)+__builtin_popcountll(x2)+__builtin_popcountll(x3)<k) return -1;
  int lo=0,hi=63; while(lo<hi){ int mid=(lo+hi+1)>>1; if(__builtin_popcountll(x1>>mid)+__builtin_popcountll(x2>>mid)+__builtin_popcountll(x3>>mid)>=k) lo=mid; else hi=mid-1; } return lo; }
static inline int topk(M128 B1,M128 B2,M128 B3,int k){ if(k<=0) return 255;
  for(int q=NW-1;q>=0;q--){ int c=__builtin_popcountll(B1.w[q])+__builtin_popcountll(B2.w[q])+__builtin_popcountll(B3.w[q]);
    if(c>=k) return 64*q+topk64(B1.w[q],B2.w[q],B3.w[q],k); k-=c; }
  return -1; }
struct State {
  std::vector<uint8_t> cb; bool cert=false; int prepRow=-1, postRow=-1; int curJob=-1;
  inline void c8(int x){ if(cert) cb.push_back((uint8_t)x); }
  inline void c16(int x){ if(cert){ cb.push_back((uint8_t)(x&255)); cb.push_back((uint8_t)((x>>8)&255)); } }
  inline void cv(unsigned long long x){ if(!cert) return; while(x>=128){ cb.push_back((uint8_t)(x&127)|128); x>>=7; } cb.push_back((uint8_t)x); }
  inline void cdual(const std::vector<uint32_t>& rs,const std::vector<long long>& Y){ if(!cert) return; cv(rs.size()); for(size_t i=0;i<rs.size();i++){ cv(rs[i]); cv((unsigned long long)Y[i]); } }   // lineenum9: row ids as varints (lineenum7 wrote 16 bits)
  void cbegin(char tag,const int* pre,int n,int fd){ if(!cert) return; cb.clear(); c8(tag); c8(n); for(int i=0;i<n;i++) c16(vecs[pre[i]]); if(tag=='T') c8(fd); }
  void cend(FILE* f,long long nodes){ if(!cert) return; c8('Z'); cv((unsigned long long)nodes); uint32_t mg=0x3942454C; uint64_t len=cb.size();   // lineenum9t: magic 'LEB9' (row ids in O/P records are varints)
    { std::lock_guard<std::mutex> lk(certmu); fwrite(&mg,4,1,f); fwrite(&len,8,1,f); fwrite(cb.data(),1,cb.size(),f); fflush(f); } cb.clear(); }
  std::vector<uint8_t> cnt; int mult[256]; int seq[64]; int d=0; M128 allowed,r2,r3; M128 stA[64],st2[64],st3[64];
  int ng; std::vector<int> imgv; // img(depth,g)[j]: sorted image of seq[0..depth-1] under G[g]
  inline int* img(int dd,int g){ return &imgv[((size_t)dd*ng+g)*64]; }
  std::vector<uint32_t> act[64];
#if NW==1
  std::vector<u64> amask[64]; std::vector<uint8_t> wbuf;   // lineenum9vrf: the masks of act[d], contiguous, for the vectorized slack pass
  // lineenum9vrf: the caps of act[d] (contiguous) and MM[k] = labels taken at least k+1 times, so that the count of a row is
  // PC(m & MM[0]) + PC(m & MM[1]) + PC(m & MM[2]) (= cnt[r], kept by add() for the other parts of the search)
  std::vector<uint8_t> acap[64]; std::vector<int16_t> aneed[64]; std::vector<int16_t> nbuf; u64 MM[3]={0,0,0};
  std::vector<uint8_t> aslack[64];   // the slack bound of each active row (SMAX+1 = more than SMAX), for post()
#else
  // lineenum9vrf, 2026-12-23 (WIDEX): the same for masks of NW words: amw[q][d] is word q of the masks of act[d]
  std::vector<u64> amw[NW][64]; std::vector<uint8_t> wbuf; std::vector<int16_t> aneed[64]; std::vector<uint8_t> aslack[64];
#endif
  long long visited=0, leaves=0; long long depthCnt[64]={0}; long long budgetEnd=LLONG_MAX; bool aborted=false;
  State(){ cnt.assign(rows.size()+16,0);
#if NW>1
    if(PLANEX) cplane.assign(5*NWR,0);
#endif
    memset(mult,0,sizeof mult); allowed=M128{}; r2=M128{}; r3=M128{}; ng=G.size(); imgv.assign((size_t)(R+2)*ng*64,0);
    for(int l=0;l<N;l++){ if(ub[l]>=1) SET(allowed,l); if(ub[l]>=2) SET(r2,l); if(ub[l]>=3) SET(r3,l); }
    for(int r:look) if(R-capv[r]>=1) act[0].push_back(r);
#if NW==1
    for(uint32_t r:act[0]){ amask[0].push_back(rows[r].mask.w[0]); acap[0].push_back(capv[r]); aneed[0].push_back((int16_t)(R-capv[r])); }
#else
    for(uint32_t r:act[0]){ for(int q=0;q<NW;q++) amw[q][0].push_back(rows[r].mask.w[q]); aneed[0].push_back((int16_t)(R-capv[r])); }
#endif
    if(LPMAX>=0){ hl=Highs_create(); Highs_setBoolOptionValue(hl,"output_flag",0); Highs_setStringOptionValue(hl,"presolve","off");
      Highs_setIntOptionValue(hl,"threads",1); lact.assign(rows.size(),0.0); inW.assign(rows.size(),0); pcb.assign(SID.size(),0); } }
  ~State(){ if(hl) Highs_destroy(hl); }
  State(const State&)=delete;
  // ---- LP bound.  At a node with remaining slots rem, every completion uses rem labels from S = allowed labels at
  // positions >= pos, so it is a feasible point of  max sum x_l  s.t. 0 <= x_l <= residual multiplicity of l,
  // sum_{l in U} x_l <= cap(U) - m(U) for every tracked subspace U.  Rows are generated lazily (start from the
  // parent's dual support, add the most violated rows of the current optimum).  The node is pruned only when an
  // exact integer check of weak duality proves the optimum < rem: for any y >= 0,
  //   sum x <= sum_U y_U b_U + sum_l u_l max(0, 1 - sum_{U ni l} y_U),
  // evaluated with y = floor(2^30 * dual)/2^30 in 64-bit integers.
  std::vector<uint16_t> pcb; void* hl=nullptr; std::vector<double> lact; std::vector<char> inW; std::vector<uint32_t> dsup[64]; std::vector<long long> dY[64]; bool dvalid[64]={0}; std::vector<uint32_t> kS[64][8]; std::vector<long long> kY[64][8]; int kN[64]={0}, kH[64]={0};
#if NW==1
#define DWBAD(dd) dWok[dd]=false
#define LKW(dd,p) lkW[dd]=(p)
#define COPYW(dd) { dWok[dd]=dWok[dd-1]; if(dWok[dd]) dWt[dd]=dWt[dd-1]; }
#define SKW(dd,h,src) skWt[dd][h]=(src)
#else
#define SKW(dd,h,src) (void)0
#define COPYW(dd) (void)0
#define DWBAD(dd) (void)0
#define LKW(dd,p) (void)0
#endif
#if NW==1
  // lineenum9vrf: the label part of a kept dual, computed once.  T_l = the sum of the weights of its rows with the label l
  // (over all labels: the rows are fixed sets), W[l] = max(0, SC - T_l), Z = the labels with W > 0.  At a node,
  //   certB = sum_r Y_r (cap_r - count_r) + the sum of W over the labels of S1, of S2 and of S3 that are in Z
  // (S2 and S3 are subsets of S1, so a label of S1 counts once for each unit of its upper bound, as in certB).
  struct DualW { long long W[64]; u64 Z; };
  // (on the heap: a State lives on the stack of its thread, and these are 430 KB)
  struct DualWs { std::vector<DualW> v; int k; DualWs(int k_):v((size_t)64*k_),k(k_){} DualW* operator[](int dd){ return &v[(size_t)dd*k]; } };
  std::vector<DualW> dWt=std::vector<DualW>(64); DualWs kWt=DualWs(8), skWt=DualWs(4); bool dWok[64]={false}; const DualW* lkW[64]={nullptr};
  void dualW(const std::vector<uint32_t>& rs,const std::vector<long long>& Y,DualW& w){ long long T[64]; for(int l=0;l<N;l++) T[l]=0;
    for(size_t i=0;i<rs.size();i++){ u64 m=rows[rs[i]].mask.w[0]; const long long y=Y[i]; while(m){ int l=__builtin_ctzll(m); m&=m-1; T[l]+=y; } }
    w.Z=0; for(int l=0;l<N;l++){ long long x=SC-T[l]; if(x>0){ w.W[l]=x; w.Z|=1ULL<<l; } else w.W[l]=0; } }
  inline long long certBw(const std::vector<uint32_t>& rs,const std::vector<long long>& Y,const DualW& w,M128 S1,M128 S2,M128 S3){
    long long B=0; const uint32_t* r=rs.data(); const long long* y=Y.data(); const size_t n=rs.size();
    for(size_t i=0;i<n;i++) B+=y[i]*(long long)((int)capv[r[i]]-cntOf(r[i]));
    u64 m=S1.w[0]&w.Z; while(m){ int l=__builtin_ctzll(m); m&=m-1; B+=w.W[l]; }
    m=S2.w[0]&w.Z; while(m){ int l=__builtin_ctzll(m); m&=m-1; B+=w.W[l]; }
    m=S3.w[0]&w.Z; while(m){ int l=__builtin_ctzll(m); m&=m-1; B+=w.W[l]; }
#ifdef CHECKNEED
    { long long B0=certB(rs,Y,S1,S2,S3,0); if(B0!=B){ fprintf(stderr,"certBw %lld, certB %lld\n",B,B0); abort(); } }
#endif
    return B; }
  const DualW& ownW(int dd){ if(!dWok[dd]){ dualW(dsup[dd],dY[dd],dWt[dd]); dWok[dd]=true; } return dWt[dd]; }
#define CERT_OWN(dd,S1,S2,S3,pos) certBw(dsup[dd],dY[dd],ownW(dd),S1,S2,S3)
#define CERT_SIB(dd,j,S1,S2,S3,pos) certBw(kS[dd][j],kY[dd][j],kWt[dd][j],S1,S2,S3)
#define CERT_SK(dd,j,S1,S2,S3,pos) certBw(skS[dd][j],skY[dd][j],skWt[dd][j],S1,S2,S3)
  void sibRec(){ if(SIBK<=0) return; int j=kH[d]; kS[d][j]=dsup[d]; kY[d][j]=dY[d]; dualW(kS[d][j],kY[d][j],kWt[d][j]); kH[d]=(j+1)%SIBK; if(kN[d]<SIBK) kN[d]++; }
#else
#define CERT_OWN(dd,S1,S2,S3,pos) certB(dsup[dd],dY[dd],S1,S2,S3,pos)
#define CERT_SIB(dd,j,S1,S2,S3,pos) certB(kS[dd][j],kY[dd][j],S1,S2,S3,pos)
#define CERT_SK(dd,j,S1,S2,S3,pos) certB(skS[dd][j],skY[dd][j],S1,S2,S3,pos)
  void sibRec(){ if(SIBK<=0) return; int j=kH[d]; kS[d][j]=dsup[d]; kY[d][j]=dY[d]; kH[d]=(j+1)%SIBK; if(kN[d]<SIBK) kN[d]++; }
#endif
  std::vector<int> Wr; std::vector<int> WrD[64];
  static constexpr long long SC=1LL<<30;
  // exact weak-duality value (times SC) of the integer dual Y on rows rs at the current node
  long long certB(const std::vector<uint32_t>& rs,const std::vector<long long>& Y,M128 S1,M128 S2,M128 S3,int pos){
    long long B=0; long long T[256]; for(int l=pos;l<N;l++) T[l]=0;
    for(size_t i=0;i<rs.size();i++){ int r=rs[i]; B+=Y[i]*(long long)((int)capv[r]-cntOf(r)); M128 m=AND(rows[r].mask,S1);
      FORBITS(m,l_,T[l_]+=Y[i]) }
    for(int l=pos;l<N;l++) if(TST(S1,l) && T[l]<SC) B+=(long long)(1+TST(S2,l)+TST(S3,l))*(SC-T[l]);
    return B; }
  // Fixing from the certified dual (valid for any Y >= 0): with t_l = T_l/SC and B the certificate value,
  //   sum x <= B/SC - sum_{t_l>1} x_l (t_l-1) - sum_{t_l<1} (u_l-x_l)(1-t_l),
  // so a completion (sum x = rem) has x_l <= (B-rem*SC)/(T_l-SC) when T_l > SC, and x_l >= u_l - (B-rem*SC)/(SC-T_l)
  // when T_l < SC.  Upper bounds shrink allowed/r2/r3; a label forced to appear caps the next label at it.
  int lpFix(int pos,int rem,bool& fixed){
    M128 S1=AND(allowed,suf[pos]), S2=AND(r2,suf[pos]), S3=AND(r3,suf[pos]);
    const auto& rs=dsup[d]; const auto& Y=dY[d];
    long long B=0; long long T[256]; for(int l=pos;l<N;l++) T[l]=0;
    for(size_t i=0;i<rs.size();i++){ int r=rs[i]; B+=Y[i]*(long long)((int)capv[r]-cntOf(r)); M128 m=AND(rows[r].mask,S1);
      FORBITS(m,l_,T[l_]+=Y[i]) }
    for(int l=pos;l<N;l++) if(TST(S1,l) && T[l]<SC) B+=(long long)(1+TST(S2,l)+TST(S3,l))*(SC-T[l]);
    long long gap=B-(long long)rem*SC; if(gap<0) return -2; // cannot happen after a failed prune; be safe
    int lreq=N;
    for(int l=pos;l<N;l++){ if(!TST(S1,l)) continue; int u=1+TST(S2,l)+TST(S3,l);
      if(T[l]>SC){ long long km=gap/(T[l]-SC); if(km<u){ fixed=true; lpFixed++;
          if(km<=0){ CLR(allowed,l); CLR(r2,l); CLR(r3,l); } else if(km==1){ CLR(r2,l); CLR(r3,l); } else CLR(r3,l); } }
      else if(T[l]<SC){ long long kmin=u-gap/(SC-T[l]); if(kmin>=1 && l<lreq) lreq=l; } }
    return lreq; }
  // lineenum6: the same LP and separation loop with the dense simplex of packlp.h.  Returns 1 = pruned (K record written),
  // 0 = kept (duals, fixings as in the HiGHS path), -1 = trouble (caller falls back to HiGHS from scratch).
#ifdef FASTLP
  PackLPF pl;   // lineenum9vrf: packlp_fast.h, the same pivots as packlp.h by columns (no warm start)
#else
  PackLP pl;
#endif
  std::vector<std::vector<int>> plRows; std::vector<double> plB, plX, plY, plS;
  double lastObj[64]; int curGap=-1; std::vector<int16_t> sepB; std::vector<int32_t> sepI;
  std::vector<double> xsave=std::vector<double>(64*256,0.0); bool xval[64]={false}; bool curFree=false;
  // lineenum9vrf: counters of this thread, added to the totals when the thread ends
  struct Tally { long long wCalls=0, wKills=0, wKept=0, wFallback=0, wPivots=0, wFreeBad=0, wCertRetry=0, skLazy=0, skLazyOk=0, skTests=0, skW=0, skOwn=0, skRing=0, skSib=0, skLP=0, skLPok=0, lpFreeN=0; } tl;
  // lineenum9vrf: the separation pass of --sepmode 1 over the separable rows, for both LPs: the rows that the point xl
  // violates, with their violation, appended to viol.  mp[0] is the support of x and mp[k] the labels with x > k
  // (nm masks).  For every row first the popcount bound: the sum of x over a row is at most the number of its labels
  // in mp[0], .., mp[nm-1] together (pc; a pass over the masks by word that the compiler vectorizes), and a row with
  // pc <= room (cap - count) is not violated.  For the others the bound in halves: x <= ceil(2x)/2, and ceil(2x) is
  // the number of the thresholds 0, 1/2, 1, 3/2, .. below x, so twice the sum is at most pc plus the number of the
  // row's labels in h[k] = {x > k + 1/2}.  The exact sum only for the rows that pass both.  (Thresholds: x > 1e-9 for
  // the support and k + 1e-9 for mp[k], as before; k + 1/2 + 1e-10 for h[k].  The sum of x is at most R <= 60, so a row
  // that the bound in halves drops has a sum below room + 1e-7: the list is the list without that bound.)
  // mayStop and SEPSTOP > 0: the scan by blocks from a moving start that ends early (see SEPSTOP).
  // lineenum9vrf, 2026-12-23: SEPT=1, the separation pass by bit planes.  The pass by rows computes for every row the
  // number pc of its labels in the masks mp[k], drops the row when pc <= room, and for the others the number `half`
  // of its labels in the masks h[k], and drops the row when pc + half <= 2 room.  As h[k] is a part of mp[k], the
  // second test alone decides: a row goes on to its exact sum when
  //     (sum over the labels l of the row of c_l) + 2 count > 2 cap,     c_l = the number of masks mp[k], h[k] with l.
  // Here the rows are the bits of words (SBT: one bitmap a label), and the left side is added up for 64 rows at a time
  // as a number in binary, one word a digit: the bitmap of a label enters at the digits of c_l, the planes of the
  // counts (cntPlanes: the bitmaps of the labels of seq added up, kept by depth) enter one digit up, and three words
  // of a digit make one word of the digit and one of the next (a carry-save step).  The comparison with twice the cap
  // (SKP, one digit up) by digits gives the bits of the rows that go on.  These are the rows of the pass by rows, and
  // they come in its order (by block from the moving start, by row inside a block), so `viol` is the same list.
  // Returns false when it does not apply; then sepScan takes the pass by rows.
  std::vector<u64> cpl[65]; bool cpOk[65]={false}; long long sbScans=0, sbChunks=0, sbCand=0, sbPlanes=0;
  // lineenum9vrf, 2026-12-23: PLANEX, the counts of all rows as bit planes, changed in place
  std::vector<u64> cplane;
  inline int cntOf(int r) const {
#if NW>1
    if(PLANEX){ const u64* P=cplane.data()+((size_t)r>>6); const int b=r&63; int c=0; for(int p=0;p<5;p++) c|=(int)((P[(size_t)p*NWR]>>b)&1)<<p;
#ifdef CHECKCNT
      if(c!=(int)cnt[r]){ fprintf(stderr,"CHECKCNT: row %d has the count %d in the planes and %d in the bytes\n",r,c,(int)cnt[r]); abort(); }
#endif
      return c; }
#endif
    return cnt[r]; }
#if NW>1
  // add: the planes plus the bitmap of the label (a carry from digit to digit); the rows of the label whose count is
  // now their cap (SKP: the planes of the caps; SKLT: the rows with a cap below 32) lose their labels from `allowed`
  inline void planeAdd(int l){ const u64* b=&SBT[(size_t)l*NWR]; u64* P=cplane.data(); const u64* K=SKP.data(); const u64* LT=SKLT.data();
    size_t w=0;
#ifdef __ARM_NEON
    // two words at a time (NWR is even)
    for(;w+2<=NWR;w+=2){ const uint64x2_t bw=LD2(b+w); uint64x2_t c=bw, ne=vdupq_n_u64(0);
      for(int p=0;p<5;p++){ u64* q=P+(size_t)p*NWR+w; const uint64x2_t x=LD2(q); const uint64x2_t y=veorq_u64(x,c); ST2(q,y); c=vandq_u64(c,x);
        ne=vorrq_u64(ne,veorq_u64(y,LD2(K+(size_t)p*NWR+w))); }
      const uint64x2_t f=vbicq_u64(vandq_u64(bw,LD2(LT+w)),ne);
      u64 f0=vgetq_lane_u64(f,0), f1=vgetq_lane_u64(f,1);
      if(f0|f1){ for(;f0;f0&=f0-1) allowed=ANDN(allowed,rows[(w<<6)+__builtin_ctzll(f0)].mask);
        for(;f1;f1&=f1-1) allowed=ANDN(allowed,rows[((w+1)<<6)+__builtin_ctzll(f1)].mask); } }
#endif
    for(;w<NWR;w++){ const u64 bw=b[w]; u64 c=bw, ne=0;
      for(int p=0;p<5;p++){ const u64 x=P[(size_t)p*NWR+w]; const u64 y=x^c; P[(size_t)p*NWR+w]=y; c&=x; ne|=y^K[(size_t)p*NWR+w]; }
      u64 f=bw&LT[w]&~ne;
      for(;f;f&=f-1) allowed=ANDN(allowed,rows[(w<<6)+__builtin_ctzll(f)].mask); } }
  inline void planeSub(int l){ const u64* b=&SBT[(size_t)l*NWR]; u64* P=cplane.data();
    size_t w=0;
#ifdef __ARM_NEON
    for(;w+2<=NWR;w+=2){ uint64x2_t c=LD2(b+w);
      for(int p=0;p<5;p++){ u64* q=P+(size_t)p*NWR+w; const uint64x2_t x=LD2(q); ST2(q,veorq_u64(x,c)); c=vbicq_u64(c,x); } }
#endif
    for(;w<NWR;w++){ u64 c=b[w]; for(int p=0;p<5;p++){ const u64 x=P[(size_t)p*NWR+w]; P[(size_t)p*NWR+w]=x^c; c&=~x; } } }
#endif
  void cntPlanes(int k){
    if(cpOk[k]) return;
    if(cpl[k].size()<5*NWR) cpl[k].assign(5*NWR,0);
    if(k==0){ std::fill(cpl[0].begin(),cpl[0].end(),0); cpOk[0]=true; return; }
    cntPlanes(k-1); sbPlanes++;
    const u64* s=cpl[k-1].data(); u64* t=cpl[k].data(); const u64* b=&SBT[(size_t)seq[k-1]*NWR];
    for(size_t w=0;w<NWR;w++){ u64 c=b[w]; for(int p=0;p<5;p++){ const u64 x=s[(size_t)p*NWR+w]; t[(size_t)p*NWR+w]=x^c; c&=x; } }
    cpOk[k]=true; }
  bool sepScanBits(const double* xl,const M128* const* mp,int nm,double sx,std::vector<std::pair<double,int>>& viol,bool mayStop){
    const int NS=(int)SID.size(); if(R>31 || nm>3 || !NWR) return false;
    const bool stp=mayStop && SEPSTOP>0 && SEPBLK<NS; const int BS=stp?SEPBLK:NS;
    if(stp && (BS&4095)) return false;                       // a block is a whole number of chunks of 4096 rows
    const double thr=sx-1e-7; const uint8_t* sc=SCAP.data();
    const M128& supp=*mp[0];
    M128 h[4], un=M128{}; for(int k=0;k<nm;k++){ h[k]=M128{}; for(int q=0;q<NW;q++) un.w[q]|=mp[k]->w[q]; }
    FORBITS(supp,l_,{ const double x=xl[l_]; for(int k=0;k<nm;k++) if(x>k+0.5+1e-10) SET(h[k],l_); })
    const u64* in[3][256]; int ni[3]={0,0,0};                // the bitmaps by binary digit of c_l (c_l <= 6)
    FORBITS(un,l_,{ int c=0; for(int k=0;k<nm;k++) c+=(int)TST(*mp[k],l_)+(int)TST(h[k],l_); const u64* b=&SBT[(size_t)l_*NWR]; for(int g=0;g<3;g++) if((c>>g)&1) in[g][ni[g]++]=b; })
    auto exact=[&](int i)->double{ const M128 ms=AND(rows[i].mask,supp); double a=0; FORBITS(ms,l_,a+=xl[l_]) return a; };   // (SIDID: the row i is rows[i])
    const u64* cp; if(PLANEX) cp=cplane.data(); else { cntPlanes(d); cp=cpl[d].data(); }
    enum { CH=64, NL=13 };                                   // words a chunk; digits (the sum is below 2^11)
    u64 S[NL][CH], C[NL][3][CH], G[CH], E[CH];
    struct Lvl { const u64* v[2]; int n, ck; } lv[NL+1];
    const int nb=NS?(NS+BS-1)/BS:0; const int b0=(stp && sepStart<nb)?sepStart:0;
    sbScans++;
    for(int kb=0;kb<nb;kb++){ const int blk=(b0+kb)%nb; const int lo=blk*BS, hi=std::min(NS,lo+BS);
      for(int c0=lo;c0<hi;c0+=4096){ const size_t wo=(size_t)c0>>6; sbChunks++;
        for(int p=0;p<=NL;p++){ lv[p].n=0; lv[p].ck=0; }
        for(int p=0;p<5;p++){ lv[p+1].v[0]=cp+(size_t)p*NWR+wo; lv[p+1].n=1; }                 // twice the counts
        // a word of digit p: with two waiting, the three make a word of digit p and a carry
        auto push=[&](int p,const u64* x){ for(;;){ Lvl& L=lv[p]; if(L.n<2){ L.v[L.n++]=x; return; }
            u64* s=S[p]; u64* c=C[p][L.ck]; L.ck=(L.ck+1)%3; const u64* a=L.v[0]; const u64* b=L.v[1];
#ifdef __ARM_NEON
            for(int w=0;w<CH;w+=2){ const uint64x2_t A=LD2(a+w), B=LD2(b+w), X=LD2(x+w); const uint64x2_t u=veorq_u64(A,B);
              ST2(c+w,vbslq_u64(u,X,A)); ST2(s+w,veorq_u64(u,X)); }
#else
            for(int w=0;w<CH;w++){ const u64 A=a[w], B=b[w], X=x[w]; const u64 u=A^B; c[w]=(A&B)|(u&X); s[w]=u^X; }
#endif
            L.v[0]=s; L.n=1; x=c; p++; } };
        for(int g=0;g<3;g++) for(int j=0;j<ni[g];j++) push(g,in[g][j]+wo);
        for(int p=0;p<NL;p++){ Lvl& L=lv[p]; if(L.n==2){ u64* s=S[p]; u64* c=C[p][L.ck]; L.ck=(L.ck+1)%3; const u64* a=L.v[0]; const u64* b=L.v[1];
            for(int w=0;w<CH;w++){ const u64 A=a[w], B=b[w]; c[w]=A&B; s[w]=A^B; } L.v[0]=s; L.n=1; push(p+1,c); } }
        // sum > 2 cap, from the highest digit down
        for(int w=0;w<CH;w++){ G[w]=0; E[w]=~0ULL; }
        for(int p=NL-1;p>=0;p--){ const u64* a=lv[p].n?lv[p].v[0]:nullptr; const u64* k=(p>=1&&p<=8)?&SKP[(size_t)(p-1)*NWR+wo]:nullptr;
          if(a && k){ for(int w=0;w<CH;w++){ const u64 A=a[w], K=k[w]; G[w]|=E[w]&A&~K; E[w]&=~(A^K); } }
          else if(a){ for(int w=0;w<CH;w++){ const u64 A=a[w]; G[w]|=E[w]&A; E[w]&=~A; } }
          else if(k){ for(int w=0;w<CH;w++) E[w]&=~k[w]; } }
        for(int w=0;w<CH;w++) for(u64 g=G[w]; g; g&=g-1){ const int r=(int)((wo+w)<<6)+__builtin_ctzll(g); const int b=(int)sc[r]-cntOf(r); sbCand++;
          if(inW[r] || b>=thr) continue;
          const double a=exact(r); if(a>b+1e-7) viol.push_back({a-b,r}); } }
      if(stp && (int)viol.size()>=SEPSTOP){ sepStart=(blk+1)%nb; return true; } }
    return true; }
  // lineenum9vrf, 2026-12-23: HOTX, the rows that entered LPs at a depth last: a ring of HOTX different rows a depth,
  // each with its mask and cap (hotIn[r] has a bit for every depth whose ring holds the row r).  The count of a row
  // comes from its mask and the labels taken at least once, twice and three times (MMw; a label is taken at most three
  // times in this build), so a look at a ring reads the ring and inW only.
  struct HotE { uint32_t r; uint32_t cap; M128 m; };
  std::vector<HotE> hot[64]; int hotN[64]={0}, hotH[64]={0}; std::vector<u64> hotIn; M128 MMw[3]={M128{},M128{},M128{}};
  std::vector<uint32_t> wDrop[64];   // the rows of the parent's dictionary that warmChild took out for their slack (not the redundant ones)
  long long hotChecks=0, hotHits=0, hotRows=0, hotViol=0;
  inline int cntMask(const M128& m) const { return PC(AND(m,MMw[0]))+PC(AND(m,MMw[1]))+PC(AND(m,MMw[2])); }
  inline void hotAdd(int dd,uint32_t r){ if(HOTX<=0) return; if(hotIn.empty()) hotIn.assign(rows.size(),0);
    if((hotIn[r]>>dd)&1) return;
    auto& h=hot[dd]; if((int)h.size()<HOTX) h.resize(HOTX);
    if(hotN[dd]==HOTX) hotIn[h[hotH[dd]].r]&=~(1ULL<<dd); else hotN[dd]++;
    h[hotH[dd]]=HotE{r,(uint32_t)capv[r],rows[r].mask}; hotIn[r]|=1ULL<<dd; hotH[dd]=(hotH[dd]+1)%HOTX; }
  // the rows of the ring of depth dd, and the rows that warmChild dropped, that the point xl violates (not those in the LP)
  void hotScan(int dd,const double* xl,const M128& supp,double sx,std::vector<std::pair<double,int>>& viol){
    const int n=hotN[dd]; if(n==0 && wDrop[dd].empty()) return;
    const double thr=sx-1e-7; hotChecks++;
    for(uint32_t r:wDrop[dd]){ if(inW[r]) continue; const int b=(int)capv[r]-cntOf(r); if(b>=thr) continue; hotRows++;
      const M128 ms=AND(rows[r].mask,supp); double a=0; FORBITS(ms,l_,a+=xl[l_])
      if(a>b+1e-7) viol.push_back({a-b,(int)r}); }
    const size_t nd=viol.size(); const HotE* h=hot[dd].data();
    for(int k=0;k<n;k++){ const HotE& e=h[k]; if(inW[e.r]) continue;
#if NW>1
      const int b=(int)e.cap-cntMask(e.m);      // (MMw is kept in a build of more than one word)
#else
      const int b=(int)e.cap-cntOf((int)e.r);
#endif
      if(b>=thr) continue; hotRows++;
      const M128 ms=AND(e.m,supp); double a=0; FORBITS(ms,l_,a+=xl[l_])
      if(a>b+1e-7){ bool dup=false; for(size_t q=0;q<nd;q++) if(viol[q].second==(int)e.r){ dup=true; break; } if(!dup) viol.push_back({a-b,(int)e.r}); } }
    if(!viol.empty()){ hotHits++; hotViol+=viol.size(); } }
  int sepStart=0;
  void sepScan(const double* xl,const M128* const* mp,int nm,double sx,std::vector<std::pair<double,int>>& viol,bool mayStop){
    if(SEPT && SIDID && SEPHALF && sepScanBits(xl,mp,nm,sx,viol,mayStop)) return;
    const double thr=sx-1e-7; const int NS=(int)SID.size(); uint16_t* pc=pcb.data();
    const uint32_t* sid=SID.data(); const uint8_t* sc=SCAP.data(); const uint8_t* cn=cnt.data();
    const M128& supp=*mp[0];
    M128 h[4]; bool hz[4]; for(int k=0;k<nm;k++){ h[k]=M128{}; hz[k]=false; }
    if(SEPHALF){ FORBITS(supp,l_,{ const double x=xl[l_]; for(int k=0;k<nm;k++) if(x>k+0.5+1e-10){ SET(h[k],l_); hz[k]=true; } }) }
    // (the masks from the arrays by word, which the popcount pass has just read: SW[w][i] is word w of the row sid[i])
    auto half=[&](int i)->int{ int a2=0; for(int k=0;k<nm;k++) if(hz[k]) for(int w=0;w<NW;w++) a2+=__builtin_popcountll(SW[w][i]&h[k].w[w]); return a2; };
    auto exact=[&](int i)->double{ M128 ms; for(int w=0;w<NW;w++) ms.w[w]=SW[w][i]&supp.w[w]; double a=0; FORBITS(ms,l_,a+=xl[l_]) return a; };
    const bool stp=mayStop && SEPSTOP>0 && SEPBLK<NS;
    const int BS=stp?SEPBLK:NS; const int nb=NS?(NS+BS-1)/BS:0; const int b0=(stp && sepStart<nb)?sepStart:0;
    for(int kb=0;kb<nb;kb++){ const int blk=(b0+kb)%nb; const int lo=blk*BS, hi=std::min(NS,lo+BS);
      for(int i=lo;i<hi;i++) pc[i]=0;
      for(int k=0;k<nm;k++) if(k==0 || NZ(*mp[k])){
        for(int q=0;q<NW;q++){ const u64* aq=SW[q].data(); const u64 sq=mp[k]->w[q]; if(!sq) continue; for(int i=lo;i<hi;i++) pc[i]+=(uint16_t)__builtin_popcountll(aq[i]&sq); } }
      int i=lo;
#ifdef __ARM_NEON
      // when every row is separable in its own place (sid[i] = i): 8 rows at a time, the rows with pc > cap - count
      // (one bit of gm for each, in the lowest bit of its byte)
      if(SIDID) for(;i+8<=hi;i+=8){
        int16x8_t pv=vreinterpretq_s16_u16(vld1q_u16(pc+i));
        int16x8_t bv=vsubq_s16(vreinterpretq_s16_u16(vmovl_u8(vld1_u8(sc+i))),vreinterpretq_s16_u16(vmovl_u8(vld1_u8(cn+i))));
        u64 gm=vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vcgtq_s16(pv,bv),4)),0)&0x0101010101010101ull;
        for(;gm;gm&=gm-1){ const int r=i+(__builtin_ctzll(gm)>>3); const int b=(int)sc[r]-(int)cn[r];
          if(inW[r] || b>=thr) continue;
          if(SEPHALF && (int)pc[r]+half(r)<=2*b) continue;
          const double a=exact(r); if(a>b+1e-7) viol.push_back({a-b,r}); } }
#endif
      for(;i<hi;i++){ const int r=sid[i]; const int b=(int)sc[i]-(int)cn[r]; if((int)pc[i]<=b) continue;   // sum of x over the row is at most pc
        if(inW[r] || b>=thr) continue;
        if(SEPHALF && (int)pc[i]+half(i)<=2*b) continue;
        const double a=exact(i); if(a>b+1e-7) viol.push_back({a-b,r}); }
      if(stp && (int)viol.size()>=SEPSTOP){ sepStart=(blk+1)%nb; return; } } }
  int lpCustom(int pos,int rem,M128 S1,M128 S2,M128 S3,int nc,const int* colOf,const int* labOf,const double* cu,int& lreq,bool& fixed){
    lastObj[d]=-1e301;
#ifdef LPSTATS
    ST_calls++; ST_gapC[curGap+1]++;
#endif
    auto bres=[&](int r)->int{ return (int)capv[r]-cntOf(r); };
    std::vector<std::pair<double,int>> viol;
    size_t inLP=0;   // lineenum9vrf: the rows of Wr already in the LP (warm start: later rounds add rows and run the dual simplex)
    for(int round=0; round<200; round++){
      lpRounds++;
      size_t nw=Wr.size();
      bool solved=false;
      if(WARMLP && round>0){
        std::vector<int> cols;
        for(size_t i=inLP;i<nw;i++){ int r=Wr[i]; cols.clear(); M128 m=AND(rows[r].mask,S1); FORBITS(m,l_,cols.push_back(colOf[l_])) pl.addRow(cols,bres(r)); }
        inLP=nw; plWarm++;
#ifdef FASTLP
        // packlp_fast.h: a dual simplex of at most 4 (n + m) steps, then a check of the result against the rows (else cold)
        int it0=pl.iters; solved=pl.dualSimplex(4*(nc+(int)nw)) && pl.verify(); plDualPivots+=pl.iters-it0; pl.iters=0;
#else
        int it0=pl.iters; solved=pl.dualSimplex(); plDualPivots+=pl.iters-it0; pl.iters=0;   // the dual pivots are counted apart
#endif
        if(!solved) plWarmFails++;
      }
      if(!solved){
        plRows.resize(nw); plB.resize(nw);
        for(size_t i=0;i<nw;i++){ int r=Wr[i]; auto& rr=plRows[i]; rr.clear(); plB[i]=bres(r); M128 m=AND(rows[r].mask,S1);
          FORBITS(m,l_,rr.push_back(colOf[l_])) }
        plRows.resize(nw); plSolves++;
#ifdef LPDUMP
        if(LPDUMPF && (plSolves % LPDUMP)==0){ std::lock_guard<std::mutex> g(LPDUMPM); fprintf(LPDUMPF,"LP %d %zu %d %d\n",nc,nw,rem,round);
          for(int j=0;j<nc;j++) fprintf(LPDUMPF,"%g ",cu[j]); fprintf(LPDUMPF,"\n");
          for(size_t i=0;i<nw;i++){ fprintf(LPDUMPF,"%g %zu",plB[i],plRows[i].size()); for(int c:plRows[i]) fprintf(LPDUMPF," %d",c); fprintf(LPDUMPF,"\n"); } }
#endif
        if(!pl.solve(nc,plRows,plB,cu)){ plFails++; return -1; }
        inLP=nw;
#ifdef LPSTATS
        { int k=round>0; ST_solves[k]++; ST_piv[k]+=pl.iters; ST_m[k]+=nw; ST_n[k]+=nc; ST_work[k]+=(long long)pl.iters*nw*nc;
#ifdef FASTLP
          static thread_local long long lastFlips=0; ST_flips+=pl.flips-lastFlips; lastFlips=pl.flips;
#endif
        }
#endif
      }
      plPivots+=pl.iters; double obj=pl.z; pl.primal(plX); pl.duals(plY);
      dsup[d].clear(); dY[d].clear(); DWBAD(d); bool big=false;
      for(size_t i=0;i<nw;i++){ if(!(plY[i]>0)) continue; double yd=plY[i]*(double)SC; if(!(yd<1e12)){ big=true; continue; }
        long long Y=(long long)floor(yd); if(Y>0){ dsup[d].push_back(Wr[i]); dY[d].push_back(Y); } }
      if(!big) dvalid[d]=true;
      if(obj<rem-1e-7){
        if(!big && certB(dsup[d],dY[d],S1,S2,S3,pos)<(long long)rem*SC){ lpKills[d]++;
#ifdef LPSTATS
          ST_gapK[curGap+1]++;
#endif
          if(inSkip){ skRec(); return 1; }
          c8('K'); cdual(dsup[d],dY[d]); sibRec(); return 1; }
        dvalid[d]=false; return -1; }
      viol.clear();
      // lineenum9w: --frontierfile F takes the jobs from a DUMPFRONTIER file (lines "i v1,v2,..."; indices = line order) instead of collecting.
      // lineenum9v: separation sweep over the separable rows only (not --sepskip, tracked), masks stored by word (SoA) so the popcount
//   bound of every row is a branch-free vectorized pass; then one scalar pass over the rows that pass it.  Same rows, same order,
//   same violated list as lineenum9t (--novsep: the old loop).
      // lineenum9t: --sibk K keeps the last K LP-kill duals of each depth (from siblings and cousins) and tries them (certB, valid for any
//   dual Y >= 0) before solving a node's LP; --sibseed adds the latest kill dual's rows to the LP's first working set.
      // lineenum9x: --sepskip FILE lists rows (dominated by a row one dimension up) left out of LP separation; they stay in every other check.
// lineenum9: lineenum7 with 256-label masks (N <= 255, for point quotients).
// lineenum7: activities by value classes of x (bit planes): a(r) = sum_i v_i |U_r n X_i|; falls back to the incidence
      // sweep when x has more than 8 distinct positive values
      { double vals[8]; M128 vm[8]; int k=0; bool okv=true; M128 supp=M128{}; double sx=0;
        for(int j=0;j<nc&&okv;j++){ double x=plX[j]; if(x<=1e-9) continue; int l=labOf[j]; sx+=x; int i=0; while(i<k && std::fabs(vals[i]-x)>1e-9) i++;
          if(i==k){ if(k==8){ okv=false; break; } vals[k]=x; vm[k]=M128{}; k++; } SET(vm[i],l); SET(supp,l); }
        if(SEPMODE==1){ okv=false; double xl[256]; for(int l=0;l<N;l++) xl[l]=0; supp=M128{}; sx=0;
          M128 sup2=M128{}, sup3=M128{};
          for(int j=0;j<nc;j++) if(plX[j]>1e-9){ int l=labOf[j]; xl[l]=plX[j]; SET(supp,l); sx+=plX[j]; if(plX[j]>1+1e-9) SET(sup2,l); if(plX[j]>2+1e-9) SET(sup3,l); }
          memcpy(&xsave[(size_t)d*256],xl,sizeof(double)*N);   // lineenum9vrf: the LP point by label (valid at a kept node: xval)
          const int NRW=(int)rows.size(); const double thr=sx-1e-7;
          if(VSEP){ const M128* mp_[]={&supp,&sup2,&sup3}; sepScan(xl,mp_,3,sx,viol,false); goto sepdone; }
          for(int r=0;r<NRW;r++){ if(inW[r] || SEPSKIP[r]) continue; int b=bres(r); if(capv[r]==255 || b>=thr) continue; M128 ms=AND(rows[r].mask,supp);
            if(PC(ms)+PC(AND(ms,sup2))+PC(AND(ms,sup3))<=b) continue;   // sum of x over the row is at most this count
            double a=0; FORBITS(ms,l_,a+=xl[l_])
            if(a>b+1e-7) viol.push_back({a-b,r}); }
          goto sepdone; }
        if(okv){ const int NRW=(int)rows.size(); const double thr=sx-1e-7;
          for(int r=0;r<NRW;r++){ if(inW[r] || SEPSKIP[r]) continue; int b=bres(r); if(capv[r]==255 || b>=thr) continue; const M128& m=rows[r].mask;
            M128 ms=AND(m,supp); if(!NZ(ms)) continue; double a=0; for(int i=0;i<k;i++) a+=vals[i]*PC(AND(ms,vm[i]));
            if(a>b+1e-7) viol.push_back({a-b,r}); } }
        else {
          for(int j=0;j<nc;j++){ double x=plX[j]; if(x<=1e-9) continue; int l=labOf[j]; for(int p=incO[l];p<incO[l+1];p++) lact[incF[p]]+=x; }
          for(int j=0;j<nc;j++){ if(plX[j]<=1e-9) continue; int l=labOf[j];
            for(int p=incO[l];p<incO[l+1];p++){ int r=incF[p]; double a=lact[r]; if(a==0) continue; lact[r]=0;
              if(!inW[r] && !SEPSKIP[r] && a>bres(r)+1e-7) viol.push_back({a-bres(r),r}); } } } }
      sepdone:
      if(viol.empty()){ lastObj[d]=obj; xval[d]=(SEPMODE==1); if(dvalid[d] && LPFIX && !inSkip){ int q=lpFix(pos,rem,fixed); if(q==-2) return 0; lreq=q; } return 0; }
      if((int)viol.size()>LPADD){ std::nth_element(viol.begin(),viol.begin()+LPADD,viol.end(),[](const std::pair<double,int>& x,const std::pair<double,int>& y){ return x.first>y.first; }); viol.resize(LPADD); }
      for(auto& v:viol){ inW[v.second]=1; Wr.push_back(v.second); } }
    return -1; }
#ifdef FASTLP
  // lineenum9vrf: WARMX=1.  The final dictionary of the LP of the node of each depth on the current path (packlp_warm.h).
  // A child copies its parent's dictionary, applies its own data (warmChild) and runs a dual simplex that stops as soon
  // as the objective is below rem (lpWarm).  Every prune still passes the exact check certB; a kept node is a node whose
  // point no row violates (the same separation as in lpCustom).  On any trouble the caller solves the LP cold.
  WarmLP wslot[64]; int wPosB[256], wPosN[256];
  void noParentLP(){ for(int q=0;q<64;q++) wslot[q].valid=false; }   // at the start of a job or of a donated piece
  void warmChild(int pos,M128 S1,M128 S2,M128 S3){
    WarmLP& W=wslot[d]; W.copyFrom(wslot[d-1]);
    auto uOf=[&](int l)->double{ return (l>=pos && TST(S1,l)) ? (double)(1+TST(S2,l)+TST(S3,l)) : 0.0; };
    auto nonred=[&](int r)->bool{ if(capv[r]==255) return false; const M128& m=rows[r].mask; return (int)capv[r]-cntOf(r) < PC(AND(m,S1))+PC(AND(m,S2))+PC(AND(m,S3)); };
    for(int j=0;j<W.n;j++){ int v=W.Nv[j]; if(v<WarmLP::SLK) W.colSetUb(j,uOf(v)); else if(TST(rows[v-WarmLP::SLK].mask,pos)) W.colRhs(j,-1.0); }
    for(int i=0;i<W.m;i++){ int v=W.B[i]; if(v<WarmLP::SLK) W.ubB[i]=uOf(v); else if(TST(rows[v-WarmLP::SLK].mask,pos)) W.cur[i]-=1.0; }
    for(int j=W.n-1;j>=0;j--) if(W.Nv[j]<WarmLP::SLK && W.ubN[j]==0) W.delCol(j);
    // rows with a basic slack: the loose ones and the ones that the bounds imply leave
    wDrop[d].clear();
    for(int i=W.m-1;i>=0;i--){ int v=W.B[i]; if(v>=WarmLP::SLK){ int r=v-WarmLP::SLK; const bool nr=nonred(r); if(W.cur[i]>WTAU || !nr){ if(nr && HOTX>0) wDrop[d].push_back((uint32_t)r); W.delRow(i); } } } }
  bool warmDuals(const WarmLP& W){ dsup[d].clear(); dY[d].clear(); DWBAD(d); bool big=false;
    for(int j=0;j<W.n;j++){ int v=W.Nv[j]; if(v<WarmLP::SLK) continue; double y=-W.d[j]; if(!(y>0)) continue; double yd=y*(double)SC; if(!(yd<1e12)){ big=true; continue; }
      long long Y=(long long)floor(yd); if(Y>0){ dsup[d].push_back((uint32_t)(v-WarmLP::SLK)); dY[d].push_back(Y); } }
    return !big; }
  // 1 = pruned, 0 = kept, -1 = trouble
  int lpWarm(int pos,int rem,M128 S1,M128 S2,M128 S3,int& lreq,bool& fixed){
    WarmLP& W=wslot[d]; warmChild(pos,S1,S2,S3); W.valid=false; tl.wCalls++;
    auto bres=[&](int r)->int{ return (int)capv[r]-cntOf(r); };
    for(int r:Wr) inW[r]=0; Wr.clear();
    for(int j=0;j<W.n;j++) if(W.Nv[j]>=WarmLP::SLK){ int r=W.Nv[j]-WarmLP::SLK; inW[r]=1; Wr.push_back(r); }
    for(int i=0;i<W.m;i++) if(W.B[i]>=WarmLP::SLK){ int r=W.B[i]-WarmLP::SLK; inW[r]=1; Wr.push_back(r); }
    if(WXI>0) W.perturb((unsigned)(d*131+pos),WXI);
    const double stop=rem-(WXI>0?1000*WXI:1e-7);   // the perturbation moves the objective by less than 400 xi
    std::vector<std::pair<double,int>>& viol=wViol;
    for(int round=0; round<200; round++){
      lpRounds++; long long p0=W.pivots;
      bool ok=W.dualSimplex(4*(W.n+W.m)+50,stop); tl.wPivots+=W.pivots-p0;
      if(!ok) return -1;
      if(W.stoppedEarly){
        if(warmDuals(W) && certB(dsup[d],dY[d],S1,S2,S3,pos)<(long long)rem*SC){ lpKills[d]++; tl.wKills++; sibRec(); return 1; }
        tl.wCertRetry++;
        p0=W.pivots; ok=W.dualSimplex(4*(W.n+W.m)+50,-WarmLP::INF); tl.wPivots+=W.pivots-p0; if(!ok) return -1; }   // on to the optimum; the point decides below
      // a primal feasible optimum with z >= rem - 1e-7: the point by label
      double xl[256]; for(int l=0;l<N;l++) xl[l]=0; double sx=0; M128 supp=M128{}, sup2=M128{}, sup3=M128{};
      for(int j=0;j<W.n;j++){ int v=W.Nv[j]; if(v<WarmLP::SLK && W.atU[j]) xl[v]=W.ubN[j]; }
      for(int i=0;i<W.m;i++){ int v=W.B[i]; if(v<WarmLP::SLK) xl[v]=W.cur[i]; }
      for(int l=0;l<N;l++){ double x=xl[l]; if(x>1e-9){ SET(supp,l); sx+=x; if(x>1+1e-9) SET(sup2,l); if(x>2+1e-9) SET(sup3,l); } else xl[l]=0; }
      if(std::fabs(sx-W.z)>(WXI>0?1e-4:1e-6)) return -1;
      if(sx<rem-1e-7){   // feasible for the rows of the dictionary, but below rem: pruned if the dual passes the exact check
        if(warmDuals(W) && certB(dsup[d],dY[d],S1,S2,S3,pos)<(long long)rem*SC){ lpKills[d]++; tl.wKills++; sibRec(); return 1; } return -1; }
      memcpy(&xsave[(size_t)d*256],xl,sizeof(double)*N);
      // separation over the separable rows (the pass of lpCustom, --sepmode 1)
      viol.clear();
      if(HOTX>0) hotScan(d,xl,supp,sx,viol);
      if(viol.empty()){ const M128* mp_[]={&supp,&sup2,&sup3}; sepScan(xl,mp_,3,sx,viol,true); }
      if(viol.empty()){ dvalid[d]=warmDuals(W); lastObj[d]=W.z; xval[d]=true; WrD[d]=Wr; W.valid=true; tl.wKept++;
        if(dvalid[d] && LPFIX){ int q=lpFix(pos,rem,fixed); if(q!=-2) lreq=q; } return 0; }
      if((int)viol.size()>LPADD){ std::nth_element(viol.begin(),viol.begin()+LPADD,viol.end(),[](const std::pair<double,int>& x,const std::pair<double,int>& y){ return x.first>y.first; }); viol.resize(LPADD); }
      for(int l=0;l<N;l++){ wPosB[l]=-1; wPosN[l]=-1; }
      for(int j=0;j<W.n;j++) if(W.Nv[j]<WarmLP::SLK) wPosN[W.Nv[j]]=j;
      for(int i=0;i<W.m;i++) if(W.B[i]<WarmLP::SLK) wPosB[W.B[i]]=i;
      for(auto& v:viol){ int r=v.second; inW[r]=1; Wr.push_back(r); int labs[256]; int nl=0; M128 mk=AND(rows[r].mask,S1); FORBITS(mk,l_,labs[nl++]=l_)
        W.addRow(WarmLP::SLK+r,labs,nl,bres(r),wPosB,wPosN); hotAdd(d,(uint32_t)r); } }
    return -1; }
  std::vector<std::pair<double,int>> wViol;
#endif
#ifndef FASTLP
  void noParentLP(){}
#endif
  // lineenum9vrf: SKIPX=1.  At a kept node whose LP point starts at the label l1: can the rem open slots be filled from
  // the allowed labels above l1 alone?  If a dual proves that they cannot (the exact check certB at the node's state, with
  // the labels restricted to those above l1), every leaf below the node takes a label <= l1 next, so no child above l1 is
  // visited.  Duals tried: the node's own, the last duals of earlier skip tests and of LP prunes at this depth, then an
  // LP over the labels above l1 (rows: the node's dual support and inherited rows, then separation as in a node's LP).
  // The node's own LP data (duals, point, rows for its children) are put back afterward.
  const std::vector<uint32_t>* lkS[64]={nullptr}; const std::vector<long long>* lkY[64]={nullptr};   // the dual that ended the last node of a depth
  bool inSkip=false; std::vector<uint32_t> skS[64][4], tmpDS; std::vector<long long> skY[64][4], tmpDY; int skH[64]={0}, skN[64]={0}; double xtmp[256];
  void skRec(){ int j=skH[d]; skS[d][j]=dsup[d]; skY[d][j]=dY[d];
#if NW==1
    dualW(skS[d][j],skY[d][j],skWt[d][j]);
#endif
    skH[d]=(j+1)%4; if(skN[d]<4) skN[d]++; }
  bool skipAbove(int l1){
    int rem=R-d; int p1=l1+1; if(p1>=N) return true;
    M128 S1=AND(allowed,suf[p1]), S2=AND(r2,suf[p1]), S3=AND(r3,suf[p1]);
    tl.skTests++;
    if(PC(S1)+PC(S2)+PC(S3)<rem){ tl.skW++; return true; }
    const long long need=(long long)rem*SC;
    if(dvalid[d] && CERT_OWN(d,S1,S2,S3,p1)<need){ tl.skOwn++; return true; }
    for(int i=0;i<skN[d];i++){ int j=(skH[d]-1-i+4)%4; if(CERT_SK(d,j,S1,S2,S3,p1)<need){ tl.skRing++; return true; } }
    for(int i=0;i<kN[d];i++){ int j=(kH[d]-1-i+SIBK)%SIBK; if(CERT_SIB(d,j,S1,S2,S3,p1)<need){ tl.skSib++; return true; } }
    for(int i=0;i<kN[d+1];i++){ int j=(kH[d+1]-1-i+SIBK)%SIBK; if(CERT_SIB(d+1,j,S1,S2,S3,p1)<need){ tl.skSib++; skS[d][skH[d]]=kS[d+1][j]; skY[d][skH[d]]=kY[d+1][j]; SKW(d,skH[d],kWt[d+1][j]); skH[d]=(skH[d]+1)%4; if(skN[d]<4) skN[d]++; return true; } }
    if(!USEPL || SKIPX==2) return false;
    int colOf[256], labOf[256]; double cu[256]; int nc=0;
    for(int l=0;l<N;l++){ colOf[l]=-1; if(l>=p1 && TST(S1,l)){ colOf[l]=nc; labOf[nc]=l; cu[nc]=1+TST(S2,l)+TST(S3,l); nc++; } }
    auto bres=[&](int r)->int{ return (int)capv[r]-cntOf(r); };
    auto nonred=[&](int r)->bool{ if(capv[r]==255) return false; const M128& m=rows[r].mask; return bres(r) < PC(AND(m,S1))+PC(AND(m,S2))+PC(AND(m,S3)); };
    // keep the node's own LP data
    tmpDS.swap(dsup[d]); tmpDY.swap(dY[d]); bool dv=dvalid[d], xv=xval[d]; double lo=lastObj[d]; memcpy(xtmp,&xsave[(size_t)d*256],sizeof(double)*N);
    M128 sa=allowed, s2=r2, s3=r3;
    for(int r:Wr) inW[r]=0; Wr.clear();
    for(uint32_t r:tmpDS) if(!inW[r] && nonred(r)){ inW[r]=1; Wr.push_back(r); }
    for(int r:WrD[d]) if(!inW[r] && nonred(r)){ inW[r]=1; Wr.push_back(r); }
    if(skN[d]>0){ int j=(skH[d]-1+4)%4; for(uint32_t r:skS[d][j]) if(!inW[r] && nonred(r)){ inW[r]=1; Wr.push_back(r); } }
    int lreq=N; bool fixed=false; inSkip=true; tl.skLP++;
    int st=lpCustom(p1,rem,S1,S2,S3,nc,colOf,labOf,cu,lreq,fixed);
    inSkip=false; if(st==1) tl.skLPok++;
    dsup[d].swap(tmpDS); dY[d].swap(tmpDY); dvalid[d]=dv; xval[d]=xv; lastObj[d]=lo; memcpy(&xsave[(size_t)d*256],xtmp,sizeof(double)*N);
    allowed=sa; r2=s2; r3=s3;
    return st==1; }
  bool lpPrune(int pos){ int lreq; bool fixed; return lpPrune(pos,lreq,fixed); }
  bool lpPrune(int pos,int& lreq,bool& fixed){
    lreq=N; fixed=false;
    int rem=R-d; dvalid[d]=false; if(rem<=0) return false;
    // lineenum9vrf: FREEX=1.  A free child: its parent's final LP point x (feasible for every row, sum = rem + 1) has
    // x[pos] >= 1 and nothing on the labels below pos.  Then x minus one unit of pos is feasible for this node (the rows
    // with pos have one unit less room and one unit less load; the labels below pos carry nothing), so its LP cannot prune
    // it: no LP is solved.  The node keeps the parent's duals (a valid certificate for any Y >= 0, and optimal here too)
    // for the fixing step and for its children's first test, and the parent's rows for its children's LPs.
    if(FREEX && d>0 && xval[d-1]){ const double* xp=&xsave[(size_t)(d-1)*256];
      if(xp[pos]>=1-1e-9){ double below=0; for(int l=0;l<pos;l++) below+=xp[l];
        if(below<=1e-9){ double* xc=&xsave[(size_t)d*256]; memcpy(xc,xp,sizeof(double)*N); xc[pos]-=1; if(xc[pos]<1e-9) xc[pos]=0; xval[d]=true;
          WrD[d]=WrD[d-1]; lastObj[d]=rem; tl.lpFreeN++;
#ifdef FASTLP
          if(WARMX && wslot[d-1].valid){ WarmLP& W=wslot[d]; warmChild(pos,AND(allowed,suf[pos]),AND(r2,suf[pos]),AND(r3,suf[pos]));
            bool okw=true; for(int i=0;i<W.m && okw;i++) okw=W.cur[i]>=-1e-7 && (W.ubB[i]>=WarmLP::INF || W.cur[i]<=W.ubB[i]+1e-7);   // (its objective is rem: the point is the parent's minus one unit)
            W.valid=okw; if(!okw) tl.wFreeBad++; }
#endif
          if(dvalid[d-1]){ dsup[d]=dsup[d-1]; dY[d]=dY[d-1]; dvalid[d]=true; COPYW(d); if(LPFIX){ int q=lpFix(pos,rem,fixed); if(q!=-2) lreq=q; } }
          return false; } } }
    M128 S1=AND(allowed,suf[pos]), S2=AND(r2,suf[pos]), S3=AND(r3,suf[pos]);
    if(d>0 && dvalid[d-1] && CERT_OWN(d-1,S1,S2,S3,pos)<(long long)rem*SC){ lpReuse[d]++; c8('K'); cdual(dsup[d-1],dY[d-1]); lkS[d]=&dsup[d-1]; lkY[d]=&dY[d-1]; LKW(d,&dWt[d-1]); return true; }
    for(int i=0;i<kN[d];i++){ int j=(kH[d]-1-i+SIBK)%SIBK; if(CERT_SIB(d,j,S1,S2,S3,pos)<(long long)rem*SC){ lpSib[d]++; c8('K'); cdual(kS[d][j],kY[d][j]); lkS[d]=&kS[d][j]; lkY[d]=&kY[d][j]; LKW(d,&kWt[d][j]); return true; } }
    int colOf[256], labOf[256], cuI[256]; double cu[256], cost[256], lo[256]; int nc=0;
    for(int l=0;l<N;l++){ colOf[l]=-1; if(l>=pos && TST(S1,l)){ colOf[l]=nc; labOf[nc]=l; cuI[nc]=1+TST(S2,l)+TST(S3,l); cu[nc]=cuI[nc]; cost[nc]=1; lo[nc]=0; nc++; } }
    int tot=0; for(int j=0;j<nc;j++) tot+=cuI[j]; if(tot<rem){ c8('K'); cv(0); return true; }
    lpCalls[d]++;
#ifdef LPSTATS
    { bool fr=false; if(d>0 && xval[d-1]){ const double* xp=&xsave[(size_t)(d-1)*256]; if(xp[pos]>=1-1e-9){ double below=0; for(int l=0;l<pos;l++) below+=xp[l]; fr=(below<=1e-9); } } curFree=fr; }
#endif
#ifdef LPSTATS
    { int g=-1; if(d>0 && lastObj[d-1]>-1e300){ double gp=lastObj[d-1]-(rem+1); g=gp<0?0:(gp>=1.5?15:(int)(gp*10)); } curGap=g; }
#endif
#ifdef FASTLP
    if(WARMX && USEPL && d>0 && wslot[d-1].valid){ int st=lpWarm(pos,rem,S1,S2,S3,lreq,fixed);
      if(st>=0){ if(st==1){ if(SIBK>0){ int jl=(kH[d]-1+SIBK)%SIBK; lkS[d]=&kS[d][jl]; lkY[d]=&kY[d][jl]; LKW(d,&kWt[d][jl]); } else lkS[d]=nullptr; } return st==1; }
      tl.wFallback++; dvalid[d]=false; lreq=N; fixed=false; xval[d]=false; }
#endif
    auto bres=[&](int r)->int{ return (int)capv[r]-cntOf(r); };
    auto nonred=[&](int r)->bool{ if(capv[r]==255) return false; const M128& m=rows[r].mask; return bres(r) < PC(AND(m,S1))+PC(AND(m,S2))+PC(AND(m,S3)); };
    for(int r:Wr) inW[r]=0; Wr.clear();
    if(d>0) for(int r:dsup[d-1]) if(!inW[r] && nonred(r)){ inW[r]=1; Wr.push_back(r); }
    if(INHERIT && d>0) for(int r:WrD[d-1]) if(!inW[r] && nonred(r)){ inW[r]=1; Wr.push_back(r); }
    if(SIBSEED && kN[d]>0){ int j=(kH[d]-1+SIBK)%SIBK; for(uint32_t r:kS[d][j]) if(!inW[r] && nonred(r)){ inW[r]=1; Wr.push_back(r); } }
#ifdef FASTLP
    // lineenum9vrf: INHTAU=t keeps for the children only the rows of the final LP whose slack is at most t
    if(USEPL){ int st=lpCustom(pos,rem,S1,S2,S3,nc,colOf,labOf,cu,lreq,fixed);
      if(st==1){ if(SIBK>0){ int jl=(kH[d]-1+SIBK)%SIBK; lkS[d]=&kS[d][jl]; lkY[d]=&kY[d][jl]; LKW(d,&kWt[d][jl]); } else lkS[d]=nullptr; }
#ifdef LPSTATS
      if(st>=0){ ST_free[curFree][st==1]++; ST_freeD[curFree][d<64?d:63]++; }
#endif
      if(st==0){ if(INHTAU<0) WrD[d]=Wr; else { pl.slacks(plS); WrD[d].clear(); for(size_t i=0;i<Wr.size() && i<plS.size();i++) if(plS[i]<=INHTAU) WrD[d].push_back(Wr[i]); }
        if(WARMX && SEPMODE==1 && VSEP && (int)Wr.size()==pl.m) wslot[d].fromPack(pl,labOf,Wr.data()); }
      if(st>=0) return st==1; plFallback++;
#else
    if(USEPL){ int st=lpCustom(pos,rem,S1,S2,S3,nc,colOf,labOf,cu,lreq,fixed); if(st==0) WrD[d]=Wr; if(st>=0) return st==1; plFallback++;
#endif
      for(int r:Wr) inW[r]=0; Wr.clear(); if(d>0) for(int r:dsup[d-1]) if(!inW[r] && nonred(r)){ inW[r]=1; Wr.push_back(r); } dvalid[d]=false; lreq=N; fixed=false; }
    double inf=Highs_getInfinity(hl);
    std::vector<double> rl, ru, av; std::vector<int> as, ai;
    auto rowsCSR=[&](const std::vector<int>& rs){ rl.clear(); ru.clear(); av.clear(); as.clear(); ai.clear();
      for(int r:rs){ as.push_back(ai.size()); rl.push_back(-inf); ru.push_back(bres(r)); M128 m=AND(rows[r].mask,S1);
        FORBITS(m,l_,{ ai.push_back(colOf[l_]); av.push_back(1.0); }) } };
    rowsCSR(Wr); as.push_back(ai.size()); ai.push_back(0); av.push_back(0.0); rl.push_back(0); ru.push_back(0); // keep the arrays non-empty
    if(Highs_passLp(hl,nc,(int)Wr.size(),(int)ai.size()-1,2,-1,0.0,cost,lo,cu,rl.data(),ru.data(),as.data(),ai.data(),av.data())<0){ lpFails++; return false; }
    std::vector<double> xv(nc), cd(nc), rv, rd; std::vector<std::pair<double,int>> viol; std::vector<int> addr;
    for(int round=0; round<200; round++){
      lpRounds++;
      if(Highs_run(hl)<0 || Highs_getModelStatus(hl)!=7){ lpFails++; return false; }
      double obj=Highs_getObjectiveValue(hl); size_t nw=Wr.size(); rv.resize(nw); rd.resize(nw);
      Highs_getSolution(hl,xv.data(),cd.data(),rv.data(),rd.data());
      // integer dual Y = floor(SC*dual) on the rows with positive dual (any Y >= 0 gives a valid bound)
      dsup[d].clear(); dY[d].clear(); DWBAD(d); bool big=false;
      for(size_t i=0;i<nw;i++){ if(!(rd[i]>0)) continue; double yd=rd[i]*(double)SC; if(!(yd<1e12)){ big=true; continue; }
        long long Y=(long long)floor(yd); if(Y>0){ dsup[d].push_back(Wr[i]); dY[d].push_back(Y); } }
      if(!big) dvalid[d]=true;
      if(obj<rem-1e-7){ // exact certificate
        if(!big && certB(dsup[d],dY[d],S1,S2,S3,pos)<(long long)rem*SC){ lpKills[d]++; c8('K'); cdual(dsup[d],dY[d]); sibRec(); return true; }
        lpFails++; return false; }
      // separation: activities of all tracked rows at the current optimum
      viol.clear();
      for(int j=0;j<nc;j++){ double x=xv[j]; if(x<=1e-9) continue; int l=labOf[j]; for(int p=incO[l];p<incO[l+1];p++) lact[incF[p]]+=x; }
      for(int j=0;j<nc;j++){ if(xv[j]<=1e-9) continue; int l=labOf[j];
        for(int p=incO[l];p<incO[l+1];p++){ int r=incF[p]; double a=lact[r]; if(a==0) continue; lact[r]=0;
          if(!inW[r] && a>bres(r)+1e-7) viol.push_back({a-bres(r),r}); } }
      if(viol.empty()){ if(dvalid[d] && LPFIX){ int q=lpFix(pos,rem,fixed); if(q==-2) return false; lreq=q; } return false; }
      if((int)viol.size()>LPADD){ std::nth_element(viol.begin(),viol.begin()+LPADD,viol.end(),[](const std::pair<double,int>& x,const std::pair<double,int>& y){ return x.first>y.first; }); viol.resize(LPADD); }
      addr.clear(); for(auto& v:viol){ inW[v.second]=1; Wr.push_back(v.second); addr.push_back(v.second); }
      rowsCSR(addr);
      if(Highs_addRows(hl,(int)addr.size(),rl.data(),ru.data(),(int)ai.size(),as.data(),ai.data(),av.data())<0){ lpFails++; return false; } }
    lpFails++; return false; }
  // canonicity of seq+[l] (orderly generation); called before add
  inline bool canonAdd(int l){
    for(int g=1;g<ng;g++){ const int* I=img(d,g); int x=G[g][l]; int i=0; bool xu=false;
      for(int j=0;j<=d;j++){ int mj; if(!xu && (i>=d || x<=I[i])){ mj=x; xu=true; } else mj=I[i++]; int sj=(j<d)?seq[j]:l;
        if(mj<sj) return false; if(mj>sj) break; } }
    return true; }
  inline void add(int l){ stA[d]=allowed; st2[d]=r2; st3[d]=r3;
    for(int g=1;g<ng;g++){ const int* I=img(d,g); int* J=img(d+1,g); int x=G[g][l]; int i=0,j=0; while(i<d && I[i]<x) J[j++]=I[i++]; J[j++]=x; while(i<d) J[j++]=I[i++]; }
    mult[l]++; seq[d++]=l; int res=ub[l]-mult[l]; cpOk[d]=false;
#if NW>1
    if(mult[l]<=3) SET(MMw[mult[l]-1],l);
#endif
#if NW==1
    if(mult[l]<=3) MM[mult[l]-1]|=1ULL<<l;
#endif
    if(res<=0) CLR(allowed,l); if(res<2) CLR(r2,l); if(res<3) CLR(r3,l);
#if NW==1 && defined(__ARM_NEON)
    // lineenum9vrf: the counts of all rows 16 at a time (the rows of the label as a 0/1 vector); a row of the label
    // whose count is now its cap is full: its labels are no longer allowed
    if(NRP){ const uint8_t* iv=&INCD[(size_t)l*NRP]; uint8_t* cn=cnt.data(); const uint8_t* cp=CAPD.data();
      for(size_t i=0;i<NRP;i+=16){ const uint8x16_t v=vld1q_u8(iv+i); const uint8x16_t c=vaddq_u8(vld1q_u8(cn+i),v); vst1q_u8(cn+i,c);
        const uint8x16_t f=vandq_u8(vceqq_u8(c,vld1q_u8(cp+i)),vtstq_u8(v,v));
        if(vmaxvq_u8(f)){ u64 g0=vgetq_lane_u64(vreinterpretq_u64_u8(f),0)&0x0101010101010101ull, g1=vgetq_lane_u64(vreinterpretq_u64_u8(f),1)&0x0101010101010101ull;
          for(;g0;g0&=g0-1) allowed=ANDN(allowed,rows[i+(__builtin_ctzll(g0)>>3)].mask);
          for(;g1;g1&=g1-1) allowed=ANDN(allowed,rows[i+8+(__builtin_ctzll(g1)>>3)].mask); } } }
    else
#endif
#if NW>1
    if(PLANEX){
#ifdef CHECKCNT
      { const uint32_t* p=&incF[incO[l]]; const uint32_t* e=&incF[incO[l+1]]; M128 al=allowed; for(;p<e;p++){ int r=*p; if(++cnt[r]==capv[r]) al=ANDN(al,rows[r].mask); }
        planeAdd(l); for(int q=0;q<NW;q++) if(al.w[q]!=allowed.w[q]){ fprintf(stderr,"CHECKCNT: add(%d) at depth %d: the allowed labels differ\n",l,d); abort(); } }
#else
      planeAdd(l);
#endif
    } else
#endif
    { const uint32_t* p=&incF[incO[l]]; const uint32_t* e=&incF[incO[l+1]];
    for(;p<e;p++){ int r=*p; if(++cnt[r]==capv[r]) allowed=ANDN(allowed,rows[r].mask); } }
    r2=AND(r2,allowed); r3=AND(r3,allowed); }
  inline void undo(int l){
#if NW==1 && defined(__ARM_NEON)
    if(NRP){ const uint8_t* iv=&INCD[(size_t)l*NRP]; uint8_t* cn=cnt.data(); for(size_t i=0;i<NRP;i+=16) vst1q_u8(cn+i,vsubq_u8(vld1q_u8(cn+i),vld1q_u8(iv+i))); }
    else
#endif
#if NW>1
    if(PLANEX){ planeSub(l);
#ifdef CHECKCNT
      { const uint32_t* p=&incF[incO[l]]; const uint32_t* e=&incF[incO[l+1]]; for(;p<e;p++) cnt[*p]--; }
#endif
    } else
#endif
    { const uint32_t* p=&incF[incO[l]]; const uint32_t* e=&incF[incO[l+1]]; for(;p<e;p++) cnt[*p]--; }
#if NW==1
    if(mult[l]<=3) MM[mult[l]-1]&=~(1ULL<<l);
#endif
#if NW>1
    if(mult[l]<=3) CLR(MMw[mult[l]-1],l);
#endif
    mult[l]--; d--; allowed=stA[d]; r2=st2[d]; r3=st3[d]; }
  // Slack bookkeeping.  At a node, prep() computes lmax and, for every active row r, a lower bound s_r on
  // W_r(l)-need_r valid for every candidate l<=lmax (W_r(l) = residual weight of allowed labels >=l outside r).
  // Adding a candidate l can break row r only if the saturation removals sigma it causes (weight of labels >=l
  // removed, besides l's own unit) exceed the row's slack, so post() checks only rows with s_r < sigma.
  static const int SMAX=48;
  std::vector<uint32_t> srow[64]; int sstart[64][SMAX+2]; int hint[64][4]={{0}}; int nh[64]={0};
  std::vector<uint32_t> tmpR; std::vector<uint8_t> tmpS;
  inline int wsuf(int l) const { M128 A=AND(allowed,suf[l]); return PC(A)+PC(AND(r2,suf[l]))+PC(AND(r3,suf[l])); }
  // after add(l) (wb = wsuf(l) before the add): can the remaining slots still be filled from allowed labels >= l?
  inline bool post(int l,int wb){ int rem=R-d; if(rem==0) return true;
    M128 A=AND(allowed,suf[l]), A2=AND(r2,suf[l]), A3=AND(r3,suf[l]);
    int wa=PC(A)+PC(A2)+PC(A3); int sigma=wb-wa-1; if(sigma<=0) return true;
    if(wa<rem){ postRow=-1; return false; }
    int pd=d-1;
#if NW==1
    // lineenum9vrf: without --cert the rows are not sorted by slack; the rows with a slack bound below sigma are found
    // by a pass over the slack bytes of the parent's active rows (16 at a time), in the order of the active rows
    if(!cert){ const uint8_t* sl=aslack[pd].data(); const int na=(int)act[pd].size(); const u64* am=amask[pd].data(); const uint32_t* ar=act[pd].data();
      const int16_t* pnd=aneed[pd].data();
      const int sg=sigma>255?255:sigma; const u64 a1=A.w[0], a2=A2.w[0], a3=A3.w[0];
      for(int i0=0;i0<na;i0+=16){
#ifdef __ARM_NEON
        const uint8x16_t cnd=vcltq_u8(vld1q_u8(sl+i0),vdupq_n_u8((uint8_t)sg));
        if(vmaxvq_u8(cnd)==0) continue;
#if !defined(CHECKNEED) && !defined(POSTROWS)
        // lineenum9vrf: a whole block of 16 rows at once: the weight of every row outside its mask and its need, then
        // the rows with a slack bound below sigma whose weight is below their need (a need of 0 or less never is).
        // The step by rows below does the last block, and all blocks with -DPOSTROWS or -DCHECKNEED.
        if(i0+16<=na){ uint8_t wq[16], nq[16];
          for(int k=0;k<16;k++){ const u64 m=am[i0+k]; wq[k]=(uint8_t)(__builtin_popcountll(a1&~m)+__builtin_popcountll(a2&~m)+__builtin_popcountll(a3&~m)); int nd=(int)pnd[i0+k]-1+(int)((m>>l)&1); nq[k]=(uint8_t)(nd>0?nd:0); }
          const uint8x16_t f=vandq_u8(cnd,vcltq_u8(vld1q_u8(wq),vld1q_u8(nq)));
#ifdef CHECKPOST
          // the verdict of the block by rows, with the need of each row from the counts that add() keeps
          { bool sf=false; for(int k=0;k<16;k++){ const int i=i0+k; if(sl[i]>=sg) continue; const int r=ar[i]; const int need=rem-capv[r]+cnt[r]; if(need>0 && (int)wq[k]<need) sf=true; }
            if(sf!=(vmaxvq_u8(f)!=0)){ fprintf(stderr,"CHECKPOST: the block and the rows disagree at depth %d\n",d); abort(); } postBlocks++; }
#endif
          if(vmaxvq_u8(f)==0) continue;
          const u64 g0=vgetq_lane_u64(vreinterpretq_u64_u8(f),0)&0x0101010101010101ull, g1=vgetq_lane_u64(vreinterpretq_u64_u8(f),1)&0x0101010101010101ull;
          postRow=ar[i0+(g0?(__builtin_ctzll(g0)>>3):8+(__builtin_ctzll(g1)>>3))]; return false; }
#endif
#endif
        const int i1=i0+16<na?i0+16:na;
        for(int i=i0;i<i1;i++){ if(sl[i]>=sg) continue; const u64 m=am[i]; int r=ar[i];
          // lineenum9vrf: the need of the row from its need at the parent (as in prep; l is the label that was added)
          int need=(int)pnd[i]-1+(int)((m>>l)&1);
#ifdef CHECKNEED
          if(need!=rem-capv[r]+cntOf(r)){ fprintf(stderr,"need mismatch in post, row %d: %d vs %d\n",r,need,rem-capv[r]+cntOf(r)); abort(); }
#endif
          if(need<=0) continue;
          if(__builtin_popcountll(a1&~m)+__builtin_popcountll(a2&~m)+__builtin_popcountll(a3&~m)<need){ postRow=r; return false; } } }
      return true; }
#else
    // lineenum9vrf (WIDEX): the same pass for masks of NW words; the weight of a row is kept up to 255, which is above
    // every need (R <= 60)
    // (NW > 1: begin)
    if(WIDEX && !cert){ const uint8_t* sl=aslack[pd].data(); const int na=(int)act[pd].size(); const uint32_t* ar=act[pd].data(); const int16_t* pnd=aneed[pd].data();
      const u64* am[NW]; for(int q=0;q<NW;q++) am[q]=amw[q][pd].data();
      const int sg=sigma>255?255:sigma; const int lq=l>>6, ls=l&63;
      for(int i0=0;i0<na;i0+=16){
#ifdef __ARM_NEON
        const uint8x16_t cnd=vcltq_u8(vld1q_u8(sl+i0),vdupq_n_u8((uint8_t)sg));
        if(vmaxvq_u8(cnd)==0) continue;
#if !defined(CHECKNEED) && !defined(POSTROWS)
        if(i0+16<=na){ uint8_t wq[16], nq[16]; unsigned ws[16]; for(int k=0;k<16;k++) ws[k]=0;
          for(int q=0;q<NW;q++){ const u64 a1=A.w[q], a2=A2.w[q], a3=A3.w[q]; if(!(a1|a2|a3)) continue; const u64* mq=am[q]+i0;
            for(int k=0;k<16;k++){ const u64 m=~mq[k]; ws[k]+=(unsigned)(__builtin_popcountll(a1&m)+__builtin_popcountll(a2&m)+__builtin_popcountll(a3&m)); } }
          const u64* ml=am[lq]+i0;
          for(int k=0;k<16;k++){ wq[k]=(uint8_t)(ws[k]>255u?255u:ws[k]); const int nd=(int)pnd[i0+k]-1+(int)((ml[k]>>ls)&1); nq[k]=(uint8_t)(nd>0?nd:0); }
          const uint8x16_t f=vandq_u8(cnd,vcltq_u8(vld1q_u8(wq),vld1q_u8(nq)));
          if(vmaxvq_u8(f)==0) continue;
          const u64 g0=vgetq_lane_u64(vreinterpretq_u64_u8(f),0)&0x0101010101010101ull, g1=vgetq_lane_u64(vreinterpretq_u64_u8(f),1)&0x0101010101010101ull;
          postRow=ar[i0+(g0?(__builtin_ctzll(g0)>>3):8+(__builtin_ctzll(g1)>>3))]; return false; }
#endif
#endif
        const int i1=i0+16<na?i0+16:na;
        for(int i=i0;i<i1;i++){ if(sl[i]>=sg) continue; const int r=ar[i]; const int need=(int)pnd[i]-1+(int)((am[lq][i]>>ls)&1);
#ifdef CHECKNEED
          if(need!=rem-capv[r]+cntOf(r)){ fprintf(stderr,"need mismatch in post, row %d: %d vs %d\n",r,need,rem-capv[r]+cntOf(r)); abort(); }
#endif
          if(need<=0) continue; const M128& mk=rows[r].mask;
          const int wt=PC(ANDN(A,mk))+PC(ANDN(A2,mk))+PC(ANDN(A3,mk)); if(wt<need){ postRow=r; return false; } } }
      return true; }
    // (NW > 1: end)
#endif
    int e=sigma>SMAX+1?(int)srow[pd].size():sstart[pd][sigma];
    const uint32_t* rr=srow[pd].data();
    for(int i=0;i<e;i++){ int r=rr[i]; int need=rem-capv[r]+cntOf(r); if(need<=0) continue; const M128& m=rows[r].mask;
      if(PC(ANDN(A,m))+PC(ANDN(A2,m))+PC(ANDN(A3,m))<need){ postRow=r; return false; } }
    return true; }
  // at a node: build act[d], the largest candidate label worth trying, and the slack buckets
  inline int prep(int pos){ int rem=R-d;
#if NW==1
    if(d>0){ const auto& ap=act[d-1]; const auto& mp=amask[d-1]; const auto& cp=acap[d-1]; const size_t np=ap.size();
#ifdef NEEDPC
      nbuf.resize(np); int16_t* nb=nbuf.data(); const u64 m1=MM[0], m2=MM[1], m3=MM[2]; const u64* mpp=mp.data(); const uint8_t* cpp=cp.data();
      for(size_t i=0;i<np;i++){ u64 m=mpp[i]; nb[i]=(int16_t)(rem-(int)cpp[i]+__builtin_popcountll(m&m1)+__builtin_popcountll(m&m2)+__builtin_popcountll(m&m3)); }
      act[d].resize(np); amask[d].resize(np); acap[d].resize(np); aneed[d].resize(np); size_t k=0;
      uint32_t* ad=act[d].data(); u64* md=amask[d].data(); uint8_t* cd=acap[d].data(); int16_t* ndd=aneed[d].data(); const uint32_t* app=ap.data();
      for(size_t i=0;i<np;i++){ ad[k]=app[i]; md[k]=mpp[i]; cd[k]=cpp[i]; ndd[k]=nb[i]; k+=(nb[i]>=1); }
      act[d].resize(k); amask[d].resize(k); acap[d].resize(k); aneed[d].resize(k); }
#else
      // lineenum9vrf: the need of a row at this node from its need at the parent: one slot less is open, and the count
      // of the row is one higher when the row has the label that was added; the rows that still need a label outside
      // them are kept, in one pass (-DNEEDPC: the needs from the popcounts, as before; -DCHECKNEED compares the needs
      // with the counts that add() keeps)
      (void)cp; const u64* mpp=mp.data(); const int16_t* pn=aneed[d-1].data(); const int lb=seq[d-1];
      act[d].resize(np); amask[d].resize(np); aneed[d].resize(np); size_t k=0;
      uint32_t* ad=act[d].data(); u64* md=amask[d].data(); int16_t* ndd=aneed[d].data(); const uint32_t* app=ap.data();
      for(size_t i=0;i<np;i++){ const u64 m=mpp[i]; const int16_t nd=(int16_t)(pn[i]-1+(int)((m>>lb)&1)); ad[k]=app[i]; md[k]=m; ndd[k]=nd; k+=(nd>=1); }
      act[d].resize(k); amask[d].resize(k); aneed[d].resize(k); }
#endif
#else
    // lineenum9vrf (WIDEX): the rows that still need a label outside them, with their masks and needs, from the lists
    // of the parent in one pass (as in the build of one word above)
    if(WIDEX && !cert){
      if(d>0){ const auto& ap=act[d-1]; const size_t np=ap.size(); const int16_t* pn=aneed[d-1].data(); const int lb=seq[d-1]; const u64* lw=amw[lb>>6][d-1].data(); const int ls=lb&63;
        act[d].resize(np); aneed[d].resize(np); const u64* mq[NW]; u64* tq[NW]; for(int q=0;q<NW;q++){ amw[q][d].resize(np); mq[q]=amw[q][d-1].data(); tq[q]=amw[q][d].data(); }
        uint32_t* ad=act[d].data(); int16_t* ndd=aneed[d].data(); const uint32_t* app=ap.data(); size_t k=0;
        for(size_t i=0;i<np;i++){ const int16_t nd=(int16_t)(pn[i]-1+(int)((lw[i]>>ls)&1)); ad[k]=app[i]; for(int q=0;q<NW;q++) tq[q][k]=mq[q][i]; ndd[k]=nd; k+=(nd>=1); }
        act[d].resize(k); aneed[d].resize(k); for(int q=0;q<NW;q++) amw[q][d].resize(k); } }
    else if(d>0){ act[d].clear(); for(int r:act[d-1]) if(rem-capv[r]+cntOf(r)>=1) act[d].push_back(r); }
#endif
    M128 A=AND(allowed,suf[pos]), A2=AND(r2,suf[pos]), A3=AND(r3,suf[pos]);
    int lmax=topk(A,A2,A3,rem); prepRow=-1; if(lmax<pos) return -1;
    M128 L1=AND(A,suf[lmax]), L2=AND(A2,suf[lmax]), L3=AND(A3,suf[lmax]);
    auto bind=[&](int r)->bool{ int need=rem-capv[r]+cntOf(r); const M128& m=rows[r].mask;
      int w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m)); if(w>=need) return false;
      lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),need); prepRow=r; if(lmax>=pos){ L1=AND(A,suf[lmax]); L2=AND(A2,suf[lmax]); L3=AND(A3,suf[lmax]); }
      return true; };
    for(int i=0;i<nh[d];i++){ int r=hint[d][i]; if(rem-capv[r]+cntOf(r)>=1){ bind(r); if(lmax<pos) return -1; } }
    size_t na=act[d].size(); if(cert || NW!=1){ tmpR.resize(na); tmpS.resize(na); } int hc[SMAX+2]; if(cert || NW!=1) memset(hc,0,sizeof hc);
#if NW==1
    // lineenum9vrf: the weights w of all rows for the current L1..L3 in one pass that the compiler vectorizes; when a row
    // binds, L1..L3 shrink and the weights of the rows after it are computed again (his loop uses the new L1..L3 there)
    if(wbuf.size()<na) wbuf.resize(na);
    auto weights=[&](size_t from){ const u64 l1=L1.w[0], l2=L2.w[0], l3=L3.w[0]; const u64* am=amask[d].data(); uint8_t* wb=wbuf.data();
      for(size_t i=from;i<na;i++){ u64 m=am[i]; wb[i]=(uint8_t)(__builtin_popcountll(l1&~m)+__builtin_popcountll(l2&~m)+__builtin_popcountll(l3&~m)); } };
    weights(0);
    const int16_t* ndp=aneed[d].data();
    if(aslack[d].size()<na+16) aslack[d].resize(na+16); uint8_t* slp=aslack[d].data(); memset(slp+na,255,16);   // (16 bytes of padding for the pass of post)
    // lineenum9vrf: 16 rows at a time when none of them binds (no weight below its need): their slack bytes are
    // min(w - need, SMAX+1), as in the step by rows.  A block with a row that binds goes through the step by rows,
    // which shrinks L1.. and computes the weights of the later rows again.
    size_t fastFrom=0;
    for(size_t i=0;i<na;i++){
#if defined(__ARM_NEON) && !defined(CHECKNEED)
      if(!cert && i>=fastFrom && i+16<=na){
        const uint8x16_t nv=vcombine_u8(vmovn_u16(vreinterpretq_u16_s16(vld1q_s16(ndp+i))),vmovn_u16(vreinterpretq_u16_s16(vld1q_s16(ndp+i+8))));
        const uint8x16_t wv=vld1q_u8(wbuf.data()+i);
        if(vmaxvq_u8(vcltq_u8(wv,nv))==0){ vst1q_u8(slp+i,vminq_u8(vsubq_u8(wv,nv),vdupq_n_u8((uint8_t)(SMAX+1)))); i+=15; continue; }
        fastFrom=i+16; }
#endif
      int r=act[d][i]; int need=ndp[i]; int w=wbuf[i];
#ifdef CHECKNEED
      if(need!=rem-capv[r]+cntOf(r)){ fprintf(stderr,"need mismatch row %d: %d vs %d\n",r,need,rem-capv[r]+cntOf(r)); abort(); }
#endif
      if(w<need){ const M128& m=rows[r].mask; lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),need); prepRow=r; if(lmax<pos) return -1;
        L1=AND(A,suf[lmax]); L2=AND(A2,suf[lmax]); L3=AND(A3,suf[lmax]); w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m));
        hint[d][nh[d]<4?nh[d]++:(int)(visited&3)]=r; weights(i+1); }
      int s=w-need; if(s>SMAX) s=SMAX+1; slp[i]=(uint8_t)s; if(cert){ tmpR[i]=r; tmpS[i]=s; hc[s]++; } }
    if(!cert) return lmax;
#else
    // (NW > 1: begin)
    if(WIDEX && !cert){
      if(wbuf.size()<na+16) wbuf.resize(na+16);
      // the weights of all rows for the current L1..L3, kept up to 255 (above every need plus SMAX: R <= 60)
      auto weights=[&](size_t from){ uint8_t* wb=wbuf.data(); for(size_t i=from;i<na;i++) wb[i]=0;
        for(int q=0;q<NW;q++){ const u64 l1=L1.w[q], l2=L2.w[q], l3=L3.w[q]; if(!(l1|l2|l3)) continue; const u64* am=amw[q][d].data();
          for(size_t i=from;i<na;i++){ const u64 m=~am[i]; const unsigned t=(unsigned)wb[i]+(unsigned)(__builtin_popcountll(l1&m)+__builtin_popcountll(l2&m)+__builtin_popcountll(l3&m)); wb[i]=(uint8_t)(t>255u?255u:t); } } };
      weights(0);
      const int16_t* ndp=aneed[d].data();
      if(aslack[d].size()<na+16) aslack[d].resize(na+16); uint8_t* slp=aslack[d].data(); memset(slp+na,255,16);
      size_t fastFrom=0;
      for(size_t i=0;i<na;i++){
#if defined(__ARM_NEON) && !defined(CHECKNEED)
        if(i>=fastFrom && i+16<=na){
          const uint8x16_t nv=vcombine_u8(vmovn_u16(vreinterpretq_u16_s16(vld1q_s16(ndp+i))),vmovn_u16(vreinterpretq_u16_s16(vld1q_s16(ndp+i+8))));
          const uint8x16_t wv=vld1q_u8(wbuf.data()+i);
          if(vmaxvq_u8(vcltq_u8(wv,nv))==0){ vst1q_u8(slp+i,vminq_u8(vsubq_u8(wv,nv),vdupq_n_u8((uint8_t)(SMAX+1)))); i+=15; continue; }
          fastFrom=i+16; }
#endif
        int r=act[d][i]; int need=ndp[i]; int w=wbuf[i];
#ifdef CHECKNEED
        if(need!=rem-capv[r]+cntOf(r)){ fprintf(stderr,"need mismatch row %d: %d vs %d\n",r,need,rem-capv[r]+cntOf(r)); abort(); }
#endif
        if(w<need){ const M128& mk=rows[r].mask;
          lmax=topk(ANDN(A,mk),ANDN(A2,mk),ANDN(A3,mk),need); prepRow=r; if(lmax<pos) return -1;
          L1=AND(A,suf[lmax]); L2=AND(A2,suf[lmax]); L3=AND(A3,suf[lmax]);
          w=PC(ANDN(L1,mk))+PC(ANDN(L2,mk))+PC(ANDN(L3,mk));
          hint[d][nh[d]<4?nh[d]++:(int)(visited&3)]=r; weights(i+1); }
        int s=w-need; if(s>SMAX) s=SMAX+1; slp[i]=(uint8_t)s; }
      return lmax; }
    // (NW > 1: end)
    for(size_t i=0;i<na;i++){ int r=act[d][i]; int need=rem-capv[r]+cntOf(r); const M128& m=rows[r].mask;
      int w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m));
      if(w<need){ lmax=topk(ANDN(A,m),ANDN(A2,m),ANDN(A3,m),need); prepRow=r; if(lmax<pos) return -1;
        L1=AND(A,suf[lmax]); L2=AND(A2,suf[lmax]); L3=AND(A3,suf[lmax]); w=PC(ANDN(L1,m))+PC(ANDN(L2,m))+PC(ANDN(L3,m));
        hint[d][nh[d]<4?nh[d]++:(int)(visited&3)]=r; }
      int s=w-need; if(s>SMAX) s=SMAX+1; tmpR[i]=r; tmpS[i]=s; hc[s]++; }
#endif
    // counting sort by slack bound (bounds taken at a larger lmax stay valid: W_r only grows as l decreases)
    srow[d].resize(na); int acc=0; for(int s=0;s<=SMAX+1;s++){ sstart[d][s]=acc; acc+=hc[s]; } sstart[d][SMAX+1]=acc-hc[SMAX+1];
    int fill[SMAX+2]; for(int s=0;s<=SMAX+1;s++) fill[s]=sstart[d][s]; fill[SMAX+1]=acc-hc[SMAX+1];
    for(size_t i=0;i<na;i++) srow[d][fill[tmpS[i]]++]=tmpR[i];
    return lmax; }
  // lineenum9vrf: the recount of a leaf from the row masks.  The count of row r is the sum over k = 1..4 of the number
  // of labels of r that the leaf has at least k times: the counts of the pass over the incidence lists in
  // verifyLeafSlow, his check.  The fast recount accepts a leaf only when the leaf has R labels, no label above its
  // bound or more than four times, and no count above its cap; his check decides every other leaf.  -DCHECKLEAF runs
  // both on every leaf and stops when the fast recount accepts a leaf that his check does not.
#if NW==1
  std::vector<uint8_t> vlb;
  inline bool verifyLeafFast(){ if(d!=R || VLM.empty()) return false;
    u64 vk[4]={0,0,0,0}; uint8_t mu[64]; memset(mu,0,sizeof mu);
    for(int i=0;i<d;i++){ int l=seq[i]; int k=mu[l]++; if(k>=4) return false; vk[k]|=1ULL<<l; }
    for(int l=0;l<N;l++) if(mu[l]>ub[l]) return false;
    const size_t nr=VLM.size(); vlb.resize(nr); const u64* vm=VLM.data(); uint8_t* cb=vlb.data(); const uint8_t* vc=VLC.data();
    const u64 k0=vk[0], k1=vk[1], k2=vk[2], kq=vk[3];   // (nested: a label that is there k+1 times is there k times)
    if(kq) for(size_t r=0;r<nr;r++){ u64 x=vm[r]; cb[r]=(uint8_t)(__builtin_popcountll(x&k0)+__builtin_popcountll(x&k1)+__builtin_popcountll(x&k2)+__builtin_popcountll(x&kq)); }
    else if(k2) for(size_t r=0;r<nr;r++){ u64 x=vm[r]; cb[r]=(uint8_t)(__builtin_popcountll(x&k0)+__builtin_popcountll(x&k1)+__builtin_popcountll(x&k2)); }
    else if(k1) for(size_t r=0;r<nr;r++){ u64 x=vm[r]; cb[r]=(uint8_t)(__builtin_popcountll(x&k0)+__builtin_popcountll(x&k1)); }
    else for(size_t r=0;r<nr;r++){ cb[r]=(uint8_t)__builtin_popcountll(vm[r]&k0); }
    unsigned over=0; for(size_t r=0;r<nr;r++) over|=(unsigned)(cb[r]>vc[r]);
    return over==0; }
#endif
  bool verifyLeaf(bool& tracked){
#if NW==1
#ifdef CHECKLEAF
    { bool f=verifyLeafFast(); bool t2; bool o=verifyLeafSlow(t2); if(f && !(o&&t2)){ fprintf(stderr,"CHECKLEAF: the fast recount accepts a leaf that the check rejects\n"); abort(); }
      if(f) vlFast++; else vlSlow++; tracked=t2; return o; }
#else
    if(verifyLeafFast()){ tracked=true; return true; }
#endif
#endif
    return verifyLeafSlow(tracked); }
  bool verifyLeafSlow(bool& tracked){ std::vector<int> c(rows.size(),0); for(int i=0;i<d;i++) for(int r:allInc[seq[i]]) c[r]++;
    tracked=true; bool ok=true;
    for(size_t r=0;r<rows.size();r++) if(c[r]>rows[r].cap){ ok=false; if(capv[r]<255) tracked=false; }
    int m[256]={0}; for(int i=0;i<d;i++) m[seq[i]]++; for(int l=0;l<N;l++) if(m[l]>ub[l]) tracked=false; if(d!=R) tracked=false; return ok&&tracked; }
  void emit(){ bool tr; bool ok=verifyLeaf(tr); if(!tr){ fprintf(stderr,"LEAF VERIFY FAILED\n"); exit(7); } if(!ok) return; nleaf++; leaves++;
    if(!OUT) return;
    if(LEAFBUF<=0){ std::lock_guard<std::mutex> lk(outmu); for(int i=0;i<d;i++) fprintf(OUT,"%d%c",vecs[seq[i]],i+1==d?'\n':' '); fflush(OUT); return; }
    // lineenum9vrf: the leaf goes to a buffer of this thread; whole lines reach the file in blocks (flushOut)
    size_t o=ob.size(); ob.resize(o+12*(size_t)d); char* p=&ob[o];
    for(int i=0;i<d;i++){ unsigned v=(unsigned)vecs[seq[i]]; char tb[12]; int n=0; do{ tb[n++]=(char)('0'+v%10); v/=10; }while(v); while(n) *p++=tb[--n]; *p++=(i+1==d)?'\n':' '; }
    ob.resize((size_t)(p-ob.data())); if((long long)ob.size()>=LEAFBUF) flushOut(); }
  std::string ob;
  void flushOut(){ if(ob.empty()) return; { std::lock_guard<std::mutex> lk(outmu); if(OUT){ fwrite(ob.data(),1,ob.size(),OUT); fflush(OUT); } } ob.clear(); }
  void dfs(int pos){
    if(aborted) return; if(visited>=budgetEnd){ aborted=true; return; }
    visited++; depthCnt[d]++; xval[d]=false;
#ifdef FASTLP
    wslot[d].valid=false;
#endif
    if(d==R){ c8('L'); emit(); return; }
    if(collecting && d==FRONTIER_D){ c8('F'); frontier.push_back(std::vector<int>(seq,seq+d)); return; }
    // lineenum9vrf: the last open slot.  Every allowed label from pos on that keeps the sequence canonical is a leaf:
    // "allowed" holds the label bounds and the caps of all tracked rows.  So the node needs no lookahead and no LP, and
    // a leaf needs no add().  The nodes and the leaves are those of the general step below: there the lookahead keeps
    // every allowed label (a row needs a label outside it only when it is full, and then its labels are not allowed),
    // the LP cannot end the node (one allowed label is a feasible point of value 1), and neither a fixing step nor a
    // skip test can exclude an allowed label, which is a completion by itself.  The counts of the LP calls at this
    // depth go away.  LASTX=0 (environment) takes the general step.
    if(LASTX && d==R-1 && !cert && !collecting){
      for(int l=pos;l<N;l++){ if(!TST(allowed,l)) continue; if(!canonAdd(l)) continue;
        if(visited>=budgetEnd){ aborted=true; return; }
        visited++; depthCnt[R]++; seq[d]=l; d++; emit(); d--; }
      return; }
    int lmax=prep(pos); int kind=prepRow<0?2:1, krow=prepRow; bool hasDual=false;
#ifdef LPSTATS
    // the place of this node's label among the labels of its parent's LP point: below the first one (0), the first (1),
    // above (2), no point (3); and what happens to the node: the lookahead ends it (0), a kept dual ends it (1), its LP
    // ends it (2), it is kept (3)
    int cls=3; if(d>0 && xval[d-1]){ const double* xp=&xsave[(size_t)(d-1)*256]; int l1=0; while(l1<N && xp[l1]<=1e-9) l1++; cls=pos<l1?0:(pos==l1?1:2); }
    if(lmax<pos) ST_cls[cls][0]++;
    long long c0=lpCalls[d];
#endif
    if(lmax>=pos && d>=LPMIN && d<=LPMAX){ int lreq; bool fixed;
#ifdef LPSTATS
      if(lpPrune(pos,lreq,fixed)){ ST_cls[cls][(long long)lpCalls[d]>c0?2:1]++; return; } ST_cls[cls][3]++;
#else
      if(lpPrune(pos,lreq,fixed)) return; // the 'K' record is written by lpPrune
#endif
      hasDual=(fixed||lreq<N);
      if(fixed){ lmax=prep(pos); kind=prepRow<0?2:1; krow=prepRow; } if(lreq<lmax){ lmax=lreq; kind=3; }
      if(SKIPX && SKIPX!=4 && !cert && xval[d] && lmax>pos){ const double* xn=&xsave[(size_t)d*256]; int l1=pos; while(l1<lmax && xn[l1]<=1e-9) l1++;
        if(l1<lmax){ bool any=false; for(int l=l1+1;l<=lmax && !any;l++) any=TST(allowed,l); if(any && skipAbove(l1)) lmax=l1; } } }
    if(cert){ int cut=lmax<pos?pos:lmax+1; if(cut>=N){ cut=N; kind=0; }
      c8('O'); c8(cut); c8(kind); if(kind==1) cv((unsigned long long)krow); c8(hasDual?1:0); if(hasDual) cdual(dsup[d],dY[d]); }   // lineenum9t: varint row (16 bits truncated rows >= 65536)
    for(int l=pos;l<=lmax;l++){ if(!TST(allowed,l)) continue; if(!canonAdd(l)) continue;
      c8('C'); c8(l);
      int wb=wsuf(l); add(l); lkS[d]=nullptr;
      if(post(l,wb)){
        if(DONATE_D>0 && !cert && !collecting && BUDGET_G<=0 && d<DONATE_D && d<R && curJob>=0 && gOut && idleN.load(std::memory_order_relaxed)>0){   
          gOut[curJob]++; { std::lock_guard<std::mutex> lk(qmu); PQ.push_back({curJob,std::vector<int>(seq,seq+d),allowed,r2,r3}); } donatedN++; qcv.notify_one(); }
        else dfs(l); }
      else if(cert){ c8('P'); c8(postRow<0?2:1); if(postRow>=0) cv((unsigned long long)postRow); }   // lineenum9t: varint row
      undo(l); if(aborted) return;
      // lineenum9vrf: SKIPX >= 2.  A dual ended the child l at its own node: if the same dual shows, at this node's state,
      // that the labels above l cannot fill the rem open slots (the exact check), no later child is visited.
      if(SKIPX>=2 && !cert && lkS[d+1] && l<lmax){ int rem=R-d; M128 S1=AND(allowed,suf[l+1]), S2=AND(r2,suf[l+1]), S3=AND(r3,suf[l+1]);
        tl.skLazy++;
#if NW==1
        const DualW& lw=(lkS[d+1]==&dsup[d])?ownW(d):*lkW[d+1];
        const long long bl=certBw(*lkS[d+1],*lkY[d+1],lw,S1,S2,S3);
#else
        const long long bl=certB(*lkS[d+1],*lkY[d+1],S1,S2,S3,l+1);
#endif
        if(bl<(long long)rem*SC){ tl.skLazyOk++;
          { skS[d][skH[d]]=*lkS[d+1]; skY[d][skH[d]]=*lkY[d+1]; SKW(d,skH[d],lw); skH[d]=(skH[d]+1)%4; if(skN[d]<4) skN[d]++; }
          lkS[d+1]=nullptr; break; } }
      lkS[d+1]=nullptr; }
    c8('E'); }
  double perDepth[64]={0};
  void dive(std::mt19937_64& rng,double& estN,double& estL,int& dr){
    double w=1; estN=1; estL=0; dr=0; int pos=0; std::vector<int> path; perDepth[0]+=1;
    while(true){ if(d==R){ estL=w; break; } std::vector<int> kids; int lmax=prep(pos);
      if(lmax>=pos && d>=LPMIN && d<=LPMAX){ int lreq; bool fixed; if(lpPrune(pos,lreq,fixed)) lmax=-1; else { if(fixed) lmax=prep(pos); if(lreq<lmax) lmax=lreq; } }
      for(int l=pos;l<=lmax;l++){ if(!TST(allowed,l)) continue; if(!canonAdd(l)) continue; int wb=wsuf(l); add(l); if(post(l,wb)) kids.push_back(l); undo(l); }
      if(d==DUMPD){ std::lock_guard<std::mutex> lk(dumpmu); printf("NODE"); for(int i=0;i<d;i++) printf(" %d",ORD.empty()?seq[i]:ORD[seq[i]]); printf(" pos %d\n",ORD.empty()?pos:ORD[pos]); }
      if(kids.empty()) break; w*=kids.size(); estN+=w; perDepth[d+1]+=w; int l=kids[rng()%kids.size()]; add(l); path.push_back(l); pos=l; dr++; }
    for(int i=(int)path.size()-1;i>=0;i--) undo(path[i]); }
  // check mode: is the given sorted canonical sequence accepted step by step?
  std::string walk(const std::vector<int>& best){ int pos=0;
    for(size_t i=0;i<best.size();i++){ int l=best[i]; int lmax=prep(pos);
      if(l>lmax) return "beyond lmax at "+std::to_string(i);
      if(d>=LPMIN && d<=LPMAX){ int lreq; bool fixed; if(lpPrune(pos,lreq,fixed)) return "LP pruned at "+std::to_string(i);
        if(fixed){ lmax=prep(pos); if(l>lmax) return "beyond lmax after LP fixing at "+std::to_string(i); if(!TST(allowed,l)) return "LP-fixed out at "+std::to_string(i); }
        if(l>lreq) return "beyond LP-required label at "+std::to_string(i); } if(!TST(allowed,l)) return "not allowed at "+std::to_string(i);
      if(!canonAdd(l)) return "noncanon at "+std::to_string(i); int wb=wsuf(l); add(l); if(!post(l,wb)) return "post at "+std::to_string(i); pos=l; }
    return ""; }
};

static void lpReport(){
#ifdef LPSTATS
  for(int k=0;k<2;k++) fprintf(stderr,"LPSTATS %s: solves %lld, pivots %lld (%.1f a solve), rows %.1f, columns %.1f, pivot work rows*cols %.3g\n", k?"later rounds":"first round",
    (long long)ST_solves[k],(long long)ST_piv[k],(double)ST_piv[k]/std::max(1LL,(long long)ST_solves[k]),(double)ST_m[k]/std::max(1LL,(long long)ST_solves[k]),
    (double)ST_n[k]/std::max(1LL,(long long)ST_solves[k]),(double)(long long)ST_work[k]);
  fprintf(stderr,"LPSTATS calls %lld, bound flips %lld\n",(long long)ST_calls,(long long)ST_flips);
  fprintf(stderr,"LPSTATS free children (the parent's point has a unit on the new label and nothing below it): kept %lld, killed %lld; other LP calls: kept %lld, killed %lld\n",
    (long long)ST_free[1][0],(long long)ST_free[1][1],(long long)ST_free[0][0],(long long)ST_free[0][1]);
  fprintf(stderr,"LPSTATS free/other LP calls by depth:"); for(int dd=0;dd<64;dd++) if(ST_freeD[0][dd]+ST_freeD[1][dd]) fprintf(stderr," d%d %lld/%lld",dd,(long long)ST_freeD[1][dd],(long long)ST_freeD[0][dd]); fprintf(stderr,"\n");
  { const char* cn[4]={"below the first label of the parent's point","the first label","above the first label","no parent point"};
    for(int c=0;c<4;c++) fprintf(stderr,"LPSTATS children %s: ended by the lookahead %lld, by a kept dual %lld, by their LP %lld, kept %lld\n",cn[c],
      (long long)ST_cls[c][0],(long long)ST_cls[c][1],(long long)ST_cls[c][2],(long long)ST_cls[c][3]); }
  fprintf(stderr,"LPSTATS by the parent's gap (z - rem of the parent, in tenths; 15 = 1.5 or more; -1 = no parent LP): calls/kills");
  for(int g=0;g<17;g++) if(ST_gapC[g]) fprintf(stderr," [%d] %lld/%lld",g-1,(long long)ST_gapC[g],(long long)ST_gapK[g]); fprintf(stderr,"\n");
#endif
  if(LPMAX<0) return; fprintf(stderr,"PACKLP solves %lld pivots %lld fails %lld fallbacks %lld; warm rounds %lld (dual pivots %lld, fails %lld)\n",(long long)plSolves,(long long)plPivots,(long long)plFails,(long long)plFallback,(long long)plWarm,(long long)plDualPivots,(long long)plWarmFails); fprintf(stderr,"LP calls/kills by depth:");
  for(int d=0;d<64;d++) if(lpCalls[d]||lpReuse[d]||lpSib[d]) fprintf(stderr," d%d %lld/%lld+%lld+s%lld",d,(long long)lpCalls[d],(long long)lpKills[d],(long long)lpReuse[d],(long long)lpSib[d]);
  fprintf(stderr,"  rounds %lld fails %lld fixed %lld\n",(long long)lpRounds,(long long)lpFails,(long long)lpFixed);
  if(lpFreeT) fprintf(stderr,"free children (kept without an LP): %lld\n",(long long)lpFreeT);
  if(wCalls) fprintf(stderr,"warm LPs %lld: pruned %lld, kept %lld, back to a cold solve %lld; dual pivots %lld (%.1f a call); free children whose dictionary was not feasible %lld\n",
    (long long)wCalls,(long long)wKills,(long long)wKept,(long long)wFallback,(long long)wPivots,(double)wPivots/std::max(1LL,(long long)wCalls),(long long)wFreeBad);
  if(wCertRetry) fprintf(stderr,"early stops whose dual failed the exact check %lld\n",(long long)wCertRetry);
  if(gHotChecks) fprintf(stderr,"hot rows: %lld looks, %lld with a violated row (%.1f rows a look, %.1f violated a hit)\n",(long long)gHotChecks,(long long)gHotHits,(double)gHotRows/std::max(1LL,(long long)gHotChecks),(double)gHotViol/std::max(1LL,(long long)gHotHits));
  if(gSbScans) fprintf(stderr,"separation by bit planes: %lld passes, %lld chunks of 4096 rows (%.1f a pass), %lld rows on to the exact sum (%.1f a chunk), %lld sets of count planes\n",
    (long long)gSbScans,(long long)gSbChunks,(double)gSbChunks/std::max(1LL,(long long)gSbScans),(long long)gSbCand,(double)gSbCand/std::max(1LL,(long long)gSbChunks),(long long)gSbPlanes);
  if(skLazy) fprintf(stderr,"tests after an ended child %lld: the same dual ends the later children %lld\n",(long long)skLazy,(long long)skLazyOk);
#ifdef CHECKPOST
  fprintf(stderr,"CHECKPOST: %lld blocks of post agree with the step by rows\n",(long long)postBlocks);
#endif
#ifdef CHECKLEAF
  fprintf(stderr,"CHECKLEAF: the fast recount accepted %lld leaves, the check alone decided %lld\n",(long long)vlFast,(long long)vlSlow);
#endif
  if(skTests) fprintf(stderr,"skip tests %lld: proved by the weights %lld, the node's dual %lld, a dual of an earlier skip test %lld, a dual of an LP prune %lld, an LP %lld (of %lld LPs)\n",
    (long long)skTests,(long long)skW,(long long)skOwn,(long long)skRing,(long long)skSib,(long long)skLPok,(long long)skLP); }
int main(int argc,char** argv){
  const char* ipf=argv[1]; long long EST=0; int TH=1; const char* statep=nullptr; const char* outp="/dev/null"; unsigned long long seed=1; const char* CHECK=nullptr; const char* ORDERF=nullptr; long long MAXJOBS=-1; const char* JOBSF=nullptr; const char* PREFF=nullptr; int PREFD=0; int SUBD=-1; long long SUBIX=-1; const char* ROOTS=nullptr; const char* ROOTSF=nullptr; int REL=3; long long BUDGET=0; const char* HEAVYF=nullptr;
  for(int i=2;i<argc;i++){ std::string a=argv[i];
    if(a=="--estimate") EST=atoll(argv[++i]); else if(a=="--threads") TH=atoi(argv[++i]); else if(a=="--frontier") FRONTIER_D=atoi(argv[++i]);
    else if(a=="--doneprefixes") DONEPF=argv[++i]; else if(a=="--sepmode") SEPMODE=atoi(argv[++i]); else if(a=="--inherit") INHERIT=atoi(argv[++i]); else if(a=="--highs") USEPL=false; else if(a=="--coldlp") WARMLP=false; else if(a=="--warmlp") WARMLP=true; else if(a=="--state") statep=argv[++i]; else if(a=="--out") outp=argv[++i]; else if(a=="--look") LOOKK=atoi(argv[++i]); else if(a=="--seed") seed=atoll(argv[++i]); else if(a=="--check") CHECK=argv[++i]; else if(a=="--order") ORDERF=argv[++i]; else if(a=="--skipk") SKIPK.insert(atoi(argv[++i])); else if(a=="--maxjobs") MAXJOBS=atoll(argv[++i]); else if(a=="--dumpnodes") DUMPD=atoi(argv[++i]);
    else if(a=="--sepskip") SEPSKIPF=argv[++i]; else if(a=="--sibk"){ SIBK=atoi(argv[++i]); if(SIBK<0||SIBK>8){ fprintf(stderr,"--sibk 0..8\n"); return 1; } } else if(a=="--sibseed") SIBSEED=true; else if(a=="--novsep") VSEP=false; else if(a=="--frontierfile") FRONTF=argv[++i]; else if(a=="--lp"){ LPMIN=atoi(argv[++i]); LPMAX=atoi(argv[++i]); } else if(a=="--lpadd") LPADD=atoi(argv[++i]); else if(a=="--nolpfix") LPFIX=false; else if(a=="--jobs") JOBSF=argv[++i]; else if(a=="--donate") DONATE_D=atoi(argv[++i]); else if(a=="--prefixes"){ PREFF=argv[++i]; PREFD=atoi(argv[++i]); } else if(a=="--subroot"){ SUBD=atoi(argv[++i]); SUBIX=atoll(argv[++i]); } else if(a=="--root") ROOTS=argv[++i]; else if(a=="--roots"){ ROOTSF=argv[++i]; REL=atoi(argv[++i]); } else if(a=="--budget") BUDGET=atoll(argv[++i]); else if(a=="--heavy") HEAVYF=argv[++i]; else if(a=="--cert") CERTP=argv[++i];
    else { fprintf(stderr,"bad arg %s\n",a.c_str()); return 1; } }
  { std::ifstream f(ipf); std::string tok; f>>tok>>R>>tok>>N; vecs.resize(N); for(int l=0;l<N;l++) f>>vecs[l];
    for(int l=0;l<N;l++) ub[l]=R; std::string line; std::getline(f,line);
    while(std::getline(f,line)){ std::istringstream ss(line); std::string t; ss>>t;
      if(t=="C"){ int k,cap,n; ss>>k>>cap>>n; std::vector<int> ls(n); for(int j=0;j<n;j++) ss>>ls[j];
        if(n==1){ ub[ls[0]]=std::min(ub[ls[0]],std::max(0,cap)); continue; }
        Row w; w.mask=M128{}; for(int l:ls) SET(w.mask,l); w.cap=cap; w.size=n; w.k=k; rows.push_back(w); }
      else if(t=="S"){ fprintf(stderr,"S rows not supported\n"); return 2; }
      else if(t=="G"){ int ng; ss>>ng; for(int g=0;g<ng;g++){ std::getline(f,line); std::istringstream s2(line); std::vector<int> P(N); for(int l=0;l<N;l++) s2>>P[l]; G.push_back(P); } break; } } }
  for(int l=0;l<N;l++) if(ub[l]>3){ fprintf(stderr,"ub[%d]=%d > 3 unsupported\n",l,ub[l]); return 2; }
  if(N>64*NW){ fprintf(stderr,"%d labels: build with NW >= %d\n",N,(N+63)/64); return 2; }
  if(ORDERF){ std::vector<int> ord; { std::ifstream f(ORDERF); int x; while(f>>x) ord.push_back(x); }
    if((int)ord.size()!=N){ fprintf(stderr,"order file size %zu != %d\n",ord.size(),N); return 2; }
    ORD=ord; std::vector<int> inv(N,-1); for(int i=0;i<N;i++){ if(inv[ord[i]]!=-1){ fprintf(stderr,"order not a permutation\n"); return 2; } inv[ord[i]]=i; }
    std::vector<int> v2(N); int u2[256]; for(int i=0;i<N;i++){ v2[i]=vecs[ord[i]]; u2[i]=ub[ord[i]]; } vecs=v2; for(int i=0;i<N;i++) ub[i]=u2[i];
    for(auto& w:rows){ M128 m=M128{}; for(int l=0;l<N;l++) if(TST(w.mask,l)) SET(m,inv[l]); w.mask=m; }
    for(auto& P:G){ std::vector<int> Q(N); for(int i=0;i<N;i++) Q[i]=inv[P[ord[i]]]; P=Q; } }
  // put the identity first
  for(size_t g=0;g<G.size();g++){ bool id=true; for(int l=0;l<N;l++) if(G[g][l]!=l){id=false;break;} if(id){ std::swap(G[0],G[g]); break; } }
  if(rows.size()>2000000000){ fprintf(stderr,"too many rows\n"); return 2; }
  SEPSKIP.assign(rows.size(),0); if(SEPSKIPF){ std::ifstream f(SEPSKIPF); long long x, n=0; while(f>>x){ if(x<0||x>=(long long)rows.size()){ fprintf(stderr,"bad sepskip row %lld\n",x); return 2; } SEPSKIP[x]=1; n++; } fprintf(stderr,"sepskip: %lld of %zu rows never separated\n",n,rows.size()); }
  inc.assign(N,{}); capv.assign(rows.size(),0);
  for(size_t r=0;r<rows.size();r++){ bool tr=(SKIPK.count(rows[r].k)==0); capv[r]=tr?rows[r].cap:255; if(!tr) untracked.push_back(r);
    for(int l=0;l<N;l++) if(TST(rows[r].mask,l)){ allInc[l].push_back(r); if(tr) inc[l].push_back(r); } }
  incO.assign(N+1,0); for(int l=0;l<N;l++){ incO[l]=incF.size(); for(int r:inc[l]) incF.push_back(r); } incO[N]=incF.size();
#if NW==1 && defined(__ARM_NEON)
  if(!(getenv("DENSEX") && atoi(getenv("DENSEX"))==0)){ NRP=(rows.size()+15)&~(size_t)15; INCD.assign((size_t)N*NRP,0); CAPD.assign(NRP,255);
    for(int l=0;l<N;l++) for(int r:inc[l]) INCD[(size_t)l*NRP+r]=1;
    for(size_t r=0;r<rows.size();r++) CAPD[r]=capv[r]; }
#endif
#if NW==1
  { bool fits=true; for(size_t r=0;r<rows.size();r++) if(rows[r].cap<0 || rows[r].cap>255) fits=false;
    if(fits && N<=64 && !(getenv("VLFAST") && atoi(getenv("VLFAST"))==0)) for(size_t r=0;r<rows.size();r++){ VLM.push_back(rows[r].mask.w[0]); VLC.push_back((uint8_t)rows[r].cap); } }
#endif
  for(size_t r=0;r<rows.size();r++) if(!SEPSKIP[r] && capv[r]!=255){ SID.push_back((uint32_t)r); for(int q=0;q<NW;q++) SW[q].push_back(rows[r].mask.w[q]); SCAP.push_back(capv[r]); }
  SIDID=true; for(size_t i=0;i<SID.size();i++) if(SID[i]!=i) SIDID=false;   // lineenum9vrf: every row is separable, in its own place
  if(SEPT && SIDID && !SID.empty()){ const size_t ns=SID.size(); NWR=((ns+4095)>>12)<<6; SBT.assign((size_t)N*NWR,0); SKP.assign(8*NWR,0);
    for(size_t i=0;i<ns;i++){ for(int q=0;q<NW;q++) for(u64 w_=SW[q][i]; w_; w_&=w_-1) SBT[(size_t)(64*q+__builtin_ctzll(w_))*NWR+(i>>6)]|=1ULL<<(i&63);
      for(int p=0;p<8;p++) if((SCAP[i]>>p)&1) SKP[(size_t)p*NWR+(i>>6)]|=1ULL<<(i&63); }
    SKLT.assign(NWR,0); for(size_t w=0;w<NWR;w++) SKLT[w]=~(SKP[5*NWR+w]|SKP[6*NWR+w]|SKP[7*NWR+w]);
    fprintf(stderr,"sept: the separation pass by bit planes (%zu rows, %zu words a label)\n",ns,NWR); }
  if(PLANEX && !(NW>1 && NWR>0 && R<=31 && SID.size()==rows.size())){ PLANEX=false; fprintf(stderr,"planex: off (it needs a build of more than one word, SEPT=1, R <= 31 and an IP whose rows are all separable)\n"); }
  if(PLANEX) fprintf(stderr,"planex: the counts of the rows as bit planes\n");
  if(VSEP) fprintf(stderr,"vsep: %zu separable rows\n",SID.size());
  for(size_t r=0;r<rows.size();r++) if(rows[r].k>=LOOKK && capv[r]<255) look.push_back(r);
  if(R>60){ fprintf(stderr,"R too large\n"); return 2; }
  if(CERTP && !SKIPK.empty()){ fprintf(stderr,"--cert does not support --skipk\n"); return 2; }
  auto certOpen=[&](const std::string& sfx)->FILE*{ if(!CERTP) return nullptr; std::string p=std::string(CERTP)+"_"+std::to_string((long long)getpid())+"_"+sfx+".bin";
    FILE* f=fopen(p.c_str(),"wb"); if(!f){ fprintf(stderr,"cannot open %s\n",p.c_str()); exit(2); } return f; };
  FILE* TOPF=nullptr; if(CERTP){ TOPF=certOpen("top"); fprintf(stderr,"cert: writing %s_%lld_*.bin\n",CERTP,(long long)getpid()); }
  suf[N]=M128{}; for(int p=N-1;p>=0;p--){ suf[p]=suf[p+1]; SET(suf[p],p); }
  long long ninc=0; for(int l=0;l<N;l++) ninc+=inc[l].size();
  fprintf(stderr,"R %d N %d rows %zu (avg incidences %.0f) lookahead rows %zu group %zu\n",R,N,rows.size(),(double)ninc/N,look.size(),G.size());
  if(CHECK){ std::map<int,int> lab; for(int l=0;l<N;l++) lab[vecs[l]]=l; std::ifstream f(CHECK); std::string line; int np=0,bad=0;
    while(std::getline(f,line)){ std::istringstream ss(line); std::vector<int> v; int x; while(ss>>x) v.push_back(x); if(v.empty()) continue;
      if((int)v.size()==R+1) v.erase(v.begin());
      std::vector<int> ls; for(int y:v) ls.push_back(lab.at(y)); std::vector<int> best;
      for(auto& P:G){ std::vector<int> im; for(int l:ls) im.push_back(P[l]); std::sort(im.begin(),im.end()); if(best.empty()||im<best) best=im; }
      State s; std::string why=s.walk(best); bool ok=why.empty();
      np++; if(!ok){ bad++; fprintf(stderr,"profile %d REJECTED: %s\n",np,why.c_str()); } }
    printf("checked %d profiles, rejected %d\n",np,bad); return bad?3:0; }
  // subtree test: canonical prefixes of length PREFD of the given profiles, each subtree enumerated completely
  if(PREFF){ std::map<int,int> lab; for(int l=0;l<N;l++) lab[vecs[l]]=l; std::ifstream f(PREFF); std::string line; std::set<std::vector<int>> pre;
    while(std::getline(f,line)){ std::istringstream ss(line); std::vector<int> v; int x; while(ss>>x) v.push_back(x); if(v.empty()) continue;
      if((int)v.size()==R+1) v.erase(v.begin());
      std::vector<int> ls; for(int y:v) ls.push_back(lab.at(y)); std::vector<int> best;
      for(auto& P:G){ std::vector<int> im; for(int l:ls) im.push_back(P[l]); std::sort(im.begin(),im.end()); if(best.empty()||im<best) best=im; }
      pre.insert(std::vector<int>(best.begin(),best.begin()+PREFD)); }
    OUT=fopen(outp,"a"); long long tn=0, tl=0; int k=0; auto t0=std::chrono::steady_clock::now();
    for(const auto& job:pre){ State s; for(size_t i=0;i<job.size();i++){ if(i>0) s.prep(job[i-1]); s.add(job[i]); } s.dfs(job.back()); s.flushOut();
      fprintf(stderr,"prefix %d nodes %lld leaves %lld\n",k++,s.visited,s.leaves); tn+=s.visited; tl+=s.leaves; }
    double el=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    fprintf(stderr,"PREFIXES %zu nodes %lld leaves %lld time %.1fs\n",pre.size(),tn,tl,el); lpReport(); if(OUT) fclose(OUT); return 0; }
  if(EST){ std::atomic<long long> done{0}; std::mutex em; double sN=0,sN2=0,sL=0; long long dh[64]={0};
    auto t0=std::chrono::steady_clock::now();
    std::vector<double> pdep(64,0);
    auto wk=[&](int tid){ std::mt19937_64 rng(seed*1000003+tid); State s; while(true){ long long i=done++; if(i>=EST) break; double n,lf; int dr; s.dive(rng,n,lf,dr);
        std::lock_guard<std::mutex> lk(em); sN+=n; sN2+=n*n; sL+=lf; dh[dr]++; }
      std::lock_guard<std::mutex> lk(em); for(int i=0;i<64;i++) pdep[i]+=s.perDepth[i]; };
    std::vector<std::thread> th; for(int i=0;i<TH;i++) th.emplace_back(wk,i); for(auto& t:th) t.join();
    double K=EST, mean=sN/K, sd=sqrt(std::max(0.0,sN2/K-mean*mean)/K);
    double el=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    printf("estimate nodes %.4g +- %.2g leaves %.4g (%.1fs)\ndepth hist:",mean,sd,sL/K,el); for(int d=0;d<=R;d++) printf(" %lld",dh[d]); printf("\nper-depth est:"); for(int d=0;d<=R;d++) printf(" %.2g",pdep[d]/K); printf("\n"); lpReport(); return 0; }
  OUT=fopen(outp,"a");
  if(FRONTIER_D<0 && !ROOTSF && !FRONTF){ State s; s.cert=(CERTP!=nullptr); auto t0=std::chrono::steady_clock::now(); s.cbegin('T',nullptr,0,255); s.dfs(0); s.flushOut(); s.cend(TOPF,s.visited); if(TOPF) fclose(TOPF);
    double el=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    fprintf(stderr,"DONE nodes %lld leaves %lld time %.1fs\n",s.visited,(long long)nleaf,el); for(int d=0;d<=R;d++) fprintf(stderr," %lld",s.depthCnt[d]); fprintf(stderr,"\n"); lpReport(); return 0; }
  auto t0=std::chrono::steady_clock::now();
  if(FRONTF){ std::map<int,int> lab; for(int l=0;l<N;l++) lab[vecs[l]]=l; std::ifstream f(FRONTF); if(!f){ fprintf(stderr,"no frontier file\n"); return 2; } std::string line; size_t nl=0; int mx=0;
    while(std::getline(f,line)){ if(line.empty()) continue; std::stringstream ss(line); long long ix; std::string t; ss>>ix>>t; if(ix!=(long long)nl){ fprintf(stderr,"frontier file: line %zu has index %lld\n",nl,ix); return 2; }
      std::vector<int> job; std::stringstream s2(t); std::string u; while(std::getline(s2,u,',')){ auto it=lab.find(std::stoi(u)); if(it==lab.end()){ fprintf(stderr,"frontier file: bad label %s\n",u.c_str()); return 2; } job.push_back(it->second); }
      if(job.empty()){ fprintf(stderr,"frontier file: empty job\n"); return 2; } mx=std::max(mx,(int)job.size()); frontier.push_back(job); nl++; }
    FRONTIER_D=mx; fprintf(stderr,"frontier loaded from %s: %zu jobs\n",FRONTF,frontier.size()); }
  else if(ROOTSF){ // jobs = union over the listed roots (one label prefix per line, comma-separated vec values) of the frontier REL levels below
    std::map<int,int> lab; for(int l=0;l<N;l++) lab[vecs[l]]=l; std::ifstream f(ROOTSF); std::string line; long long nr=0, npr=0;
    while(std::getline(f,line)){ if(line.empty()) continue; std::vector<int> root; { std::stringstream ss(line); std::string t; while(std::getline(ss,t,',')) root.push_back(lab.at(std::stoi(t))); }
      State s; nr++;
      if(CERTP){ // prefix replay without LP fixing (self-contained block); each label must be allowed where it is added
        for(size_t i=0;i<root.size();i++){ if(i>0) s.prep(root[i-1]); if(!TST(s.allowed,root[i])){ fprintf(stderr,"root %s: label %zu not allowed\n",line.c_str(),i); return 2; } s.add(root[i]); }
        FRONTIER_D=(int)root.size()+REL; s.cert=true; s.cbegin('T',root.data(),(int)root.size(),FRONTIER_D); long long v0=s.visited;
        collecting=true; s.dfs(root.back()); s.flushOut(); collecting=false; s.cend(TOPF,s.visited-v0); continue; }
      std::string why=s.walk(root);
      if(!why.empty()){ if(why.find("LP")!=std::string::npos){ npr++; continue; } fprintf(stderr,"root %s rejected on replay: %s\n",line.c_str(),why.c_str()); return 2; }
      FRONTIER_D=(int)root.size()+REL; collecting=true; s.dfs(root.back()); s.flushOut(); collecting=false; }
    fprintf(stderr,"roots %lld (LP-pruned on replay %lld): frontier %zu nodes (%d below each root), leaves above %lld\n",nr,npr,frontier.size(),REL,(long long)nleaf); }
  else if(ROOTS){ // jobs = the depth-FRONTIER_D frontier of the subtree of the node with the given label prefix (vec values)
    std::map<int,int> lab; for(int l=0;l<N;l++) lab[vecs[l]]=l; std::vector<int> root; { std::stringstream ss(ROOTS); std::string t; while(std::getline(ss,t,',')) root.push_back(lab.at(std::stoi(t))); }
    if(root.empty() || FRONTIER_D<=(int)root.size()){ fprintf(stderr,"--root needs --frontier deeper than the root\n"); return 2; }
    State s; std::string why;
    if(CERTP){ for(size_t i=0;i<root.size();i++){ if(i>0) s.prep(root[i-1]); if(!TST(s.allowed,root[i])){ why="label not allowed"; break; } s.add(root[i]); } }
    else why=s.walk(root); // replays the root with every check of dfs
    if(!why.empty()){ if(why.find("LP")!=std::string::npos){ fprintf(stderr,"root pruned on replay (%s): subtree has no solution\nDONE frontier run leaves 0\n",why.c_str()); return 0; }
      fprintf(stderr,"root rejected on replay: %s\n",why.c_str()); return 2; }
    s.cert=(CERTP!=nullptr); s.cbegin('T',root.data(),(int)root.size(),FRONTIER_D); long long v0=s.visited;
    collecting=true; s.dfs(root.back()); s.flushOut(); collecting=false; s.cend(TOPF,s.visited-v0);
    fprintf(stderr,"root %s: frontier depth %d: %zu nodes, leaves above %lld\n",ROOTS,FRONTIER_D,frontier.size(),(long long)nleaf); }
  else if(SUBD>0){ // jobs = the depth-FRONTIER_D frontier of the subtree of node #SUBIX of the depth-SUBD frontier
    if(FRONTIER_D<=SUBD){ fprintf(stderr,"--subroot needs --frontier deeper than %d\n",SUBD); return 2; }
    int D1=FRONTIER_D; FRONTIER_D=SUBD; { State s; collecting=true; s.dfs(0); s.flushOut(); collecting=false; }
    if(SUBIX<0 || SUBIX>=(long long)frontier.size()){ fprintf(stderr,"bad subroot index %lld of %zu\n",SUBIX,frontier.size()); return 2; }
    std::vector<int> root=frontier[SUBIX]; size_t nsub=frontier.size(); frontier.clear(); FRONTIER_D=D1; long long l0=nleaf;
    { State s; for(size_t i=0;i<root.size();i++){ if(i>0) s.prep(root[i-1]); s.add(root[i]); }
      s.cert=(CERTP!=nullptr); s.cbegin('T',root.data(),(int)root.size(),FRONTIER_D); long long v0=s.visited;
      collecting=true; s.dfs(root.back()); s.flushOut(); collecting=false; s.cend(TOPF,s.visited-v0); }
    fprintf(stderr,"subroot %lld of %zu at depth %d (labels",SUBIX,nsub,SUBD); for(int l:root) fprintf(stderr," %d",vecs[l]);
    fprintf(stderr,"): frontier depth %d: %zu nodes, leaves above %lld\n",FRONTIER_D,frontier.size(),(long long)nleaf-l0); }
  else { State s; s.cert=(CERTP!=nullptr); s.cbegin('T',nullptr,0,FRONTIER_D); collecting=true; s.dfs(0); s.flushOut(); collecting=false; s.cend(TOPF,s.visited); fprintf(stderr,"frontier depth %d: %zu nodes, leaves above %lld\n",FRONTIER_D,frontier.size(),(long long)nleaf); }
  if(TOPF){ fclose(TOPF); TOPF=nullptr; }
  { unsigned long long h=1469598103934665603ULL; for(auto& j:frontier){ for(int l:j){ h^=(unsigned long long)(vecs[l]+1); h*=1099511628211ULL; } h^=0xFFFFULL; h*=1099511628211ULL; } fprintf(stderr,"frontier hash %016llx (%zu nodes)\n",h,frontier.size()); }
  if(getenv("DUMPFRONTIER")){ FILE* df=fopen(getenv("DUMPFRONTIER"),"w"); for(size_t i=0;i<frontier.size();i++){ fprintf(df,"%zu",i); for(size_t k=0;k<frontier[i].size();k++) fprintf(df,"%c%d",k?',':' ',vecs[frontier[i][k]]); fprintf(df,"\n"); } fclose(df);
    if(getenv("DUMPONLY")) return 0; }
  std::vector<int> order(frontier.size()); std::iota(order.begin(),order.end(),0); std::mt19937_64 rng(seed); std::shuffle(order.begin(),order.end(),rng);
  if(JOBSF){ order.clear(); std::ifstream f(JOBSF); long long x; while(f>>x){ if(x<0||x>=(long long)frontier.size()){ fprintf(stderr,"bad job %lld\n",x); return 2; } order.push_back((int)x); } }
  std::vector<char> doneIdx(frontier.size(),0); long long prevDone=0; double prevNodes=0;
  if(statep){ FILE* f=fopen(statep,"r"); if(f){ long long ix,nn,lf; double sec; while(fscanf(f,"%lld %lld %lld %lf",&ix,&nn,&lf,&sec)==4){ if(!doneIdx[ix]){ doneIdx[ix]=1; prevDone++; prevNodes+=nn; } } fclose(f); }
    fprintf(stderr,"resumed %lld done\n",prevDone); }
  if(HEAVYF){ std::ifstream hf(HEAVYF); if(hf){ // jobs already recorded heavy (by an earlier run) are left to the split runs
      std::map<int,int> lab; for(int l=0;l<N;l++) lab[vecs[l]]=l; std::map<std::vector<int>,size_t> idx; for(size_t i=0;i<frontier.size();i++) idx[frontier[i]]=i;
      std::string line; long long nsk=0;
      while(std::getline(hf,line)){ if(line.empty()) continue; std::vector<int> pv; std::stringstream ss(line); std::string t; while(std::getline(ss,t,',')) pv.push_back(lab.at(std::stoi(t)));
        auto it=idx.find(pv); if(it!=idx.end() && !doneIdx[it->second]){ doneIdx[it->second]=2; nsk++; } }
      fprintf(stderr,"skipping %lld jobs already recorded heavy in %s\n",nsk,HEAVYF); } }
  if(DONEPF){ std::ifstream df(DONEPF); if(!df){ fprintf(stderr,"no doneprefixes file\n"); return 2; }   // jobs finished (with traces) by another run
    std::map<int,int> lab; for(int l=0;l<N;l++) lab[vecs[l]]=l; std::map<std::vector<int>,size_t> idx; for(size_t i=0;i<frontier.size();i++) idx[frontier[i]]=i;
    std::string line; long long nsk=0, nl=0;
    while(std::getline(df,line)){ if(line.empty()) continue; nl++; std::vector<int> pv; std::stringstream ss(line); std::string t; while(std::getline(ss,t,',')) pv.push_back(lab.at(std::stoi(t)));
      auto it=idx.find(pv); if(it!=idx.end() && !doneIdx[it->second]){ doneIdx[it->second]=3; nsk++; } }
    fprintf(stderr,"skipping %lld jobs done elsewhere (%lld prefixes in %s)\n",nsk,nl,DONEPF); }
  FILE* HF=HEAVYF?fopen(HEAVYF,"a"):nullptr; long long nheavy=0; // jobs over the node budget: not done, prefix written to HF
  FILE* SF=(statep&&!STATEMARK)?fopen(statep,"a"):nullptr; std::mutex rm; std::atomic<size_t> nextI{0}; long long ndone=prevDone; double sumN=prevNodes; std::vector<double> sizes; std::atomic<bool> fin{false};
  std::vector<long long> dh(64,0);
  std::vector<FILE*> CF(TH,nullptr); for(int t=0;t<TH;t++) CF[t]=certOpen("t"+std::to_string(t));
  // lineenum9s: per-job bookkeeping for donated pieces
  BUDGET_G=BUDGET; const size_t NF=frontier.size(); std::unique_ptr<std::atomic<int>[]> outst(new std::atomic<int>[NF]); for(size_t i=0;i<NF;i++) outst[i]=0; gOut=outst.get();
  std::vector<char> rootDone(NF,0); std::vector<long long> jnodes(NF,0), jleaves(NF,0); std::vector<std::chrono::steady_clock::time_point> jt0(NF);
  int activeR=0, activeP=0; bool fdone=false;
  auto writeState=[&](int ix){ double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-jt0[ix]).count();   // caller holds rm
    ndone++; sumN+=jnodes[ix]; sizes.push_back(jnodes[ix]); if(STATEMARK){ std::lock_guard<std::mutex> lo(outmu); if(OUT){ fprintf(OUT,"#S %d %lld %lld %.3f\n",ix,jnodes[ix],jleaves[ix],sec); fflush(OUT); } }
    else if(SF){ fprintf(SF,"%d %lld %lld %.3f\n",ix,jnodes[ix],jleaves[ix],sec); fflush(SF); } };
  auto checkFin=[&](){ if(nextI.load()>=order.size() && PQ.empty() && activeR==0 && activeP==0 && !fdone){ fdone=true; qcv.notify_all(); } };   // caller holds qmu
  auto worker=[&](int tid){ State s; s.cert=(CERTP!=nullptr); struct Fin{ State& s; std::vector<long long>& dh; std::mutex& m; ~Fin(){ std::lock_guard<std::mutex> lk(m); for(int i=0;i<64;i++) dh[i]+=s.depthCnt[i]; wCalls+=s.tl.wCalls; wKills+=s.tl.wKills; wKept+=s.tl.wKept; wFallback+=s.tl.wFallback; wPivots+=s.tl.wPivots; wFreeBad+=s.tl.wFreeBad; wCertRetry+=s.tl.wCertRetry; gSbScans+=s.sbScans; gSbChunks+=s.sbChunks; gSbCand+=s.sbCand; gSbPlanes+=s.sbPlanes; gHotChecks+=s.hotChecks; gHotHits+=s.hotHits; gHotRows+=s.hotRows; gHotViol+=s.hotViol; skLazy+=s.tl.skLazy; skLazyOk+=s.tl.skLazyOk; skTests+=s.tl.skTests; skW+=s.tl.skW; skOwn+=s.tl.skOwn; skRing+=s.tl.skRing; skSib+=s.tl.skSib; skLP+=s.tl.skLP; skLPok+=s.tl.skLPok; lpFreeT+=s.tl.lpFreeN; } } fin{s,dh,rm};
    while(true){
      // lineenum9vrf: a clean stop.  When the file DRAINFILE exists, no worker starts a new job; the jobs started (and their
      // donated pieces) run to the end and are recorded, so a resumed run loses nothing.  The run then ends with DRAINED.
      // (DRAINAFTER=s: the same after s seconds)
      if(nextI.load()<order.size() && ((DRAINF && access(DRAINF,F_OK)==0) ||
         (DRAINSECS>0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()>DRAINSECS))){
        size_t k0=nextI.exchange(order.size()); if(k0<order.size()){ drainedAt=(long long)k0; } }
      size_t k=nextI++;
      if(k<order.size() && !(MAXJOBS>=0 && (long long)k>=MAXJOBS)){ int ix=order[k]; if(doneIdx[ix]) continue;
        { std::lock_guard<std::mutex> lq(qmu); activeR++; }
        { std::lock_guard<std::mutex> lk(rm); jt0[ix]=std::chrono::steady_clock::now(); }
        long long v0=s.visited, l0=s.leaves; const auto& job=frontier[ix]; s.curJob=ix;
        for(size_t i=0;i<job.size();i++){ if(i>0) s.prep(job[i-1]); s.add(job[i]); }
        s.aborted=false; s.budgetEnd=BUDGET>0?s.visited+BUDGET:LLONG_MAX; memset(s.xval,0,sizeof s.xval); s.noParentLP();
        s.cbegin('J',job.data(),(int)job.size(),0);
        s.dfs(job.back()); s.flushOut(); for(int i=(int)job.size()-1;i>=0;i--) s.undo(job[i]);
        long long nn=s.visited-v0;
        if(s.aborted){ s.aborted=false; s.cb.clear(); { std::lock_guard<std::mutex> lk(rm); nheavy++; if(HF){ for(size_t i=0;i<job.size();i++) fprintf(HF,"%d%c",vecs[job[i]],i+1==job.size()?'\n':','); fflush(HF); } }
          { std::lock_guard<std::mutex> lq(qmu); activeR--; checkFin(); } continue; }
        s.cend(CF[tid],nn);
        { std::lock_guard<std::mutex> lk(rm); jnodes[ix]+=nn; jleaves[ix]+=s.leaves-l0; rootDone[ix]=1; if(outst[ix].load()==0) writeState(ix); }
        { std::lock_guard<std::mutex> lq(qmu); activeR--; checkFin(); }
        continue; }
      // job list exhausted: run donated pieces until every job is finished
      Piece pc;
      { std::unique_lock<std::mutex> lq(qmu); checkFin(); idleN++; qcv.wait(lq,[&]{ return !PQ.empty() || fdone; }); idleN--;
        if(PQ.empty() && fdone) break; pc=std::move(PQ.front()); PQ.pop_front(); activeP++; }
      int ix=pc.ix; s.curJob=ix; long long v0=s.visited, l0=s.leaves; const auto& sq=pc.seq;
      for(size_t i=0;i<sq.size();i++){ if(i>0) s.prep(sq[i-1]); s.add(sq[i]); }
      s.allowed=pc.a; s.r2=pc.b; s.r3=pc.c;   // the donor's state includes LP fixes of its ancestors
      s.aborted=false; s.budgetEnd=LLONG_MAX; memset(s.xval,0,sizeof s.xval); s.noParentLP(); s.dfs(sq.back()); s.flushOut(); for(int i=(int)sq.size()-1;i>=0;i--) s.undo(sq[i]);
      { std::lock_guard<std::mutex> lk(rm); jnodes[ix]+=s.visited-v0; jleaves[ix]+=s.leaves-l0; if(--outst[ix]==0 && rootDone[ix]) writeState(ix); }
      { std::lock_guard<std::mutex> lq(qmu); activeP--; checkFin(); } } };
  auto report=[&](bool f){ std::lock_guard<std::mutex> lk(rm); double el=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    double F=frontier.size(), S=std::max<long long>(1,ndone), mean=sumN/S; double rate=(sumN-prevNodes)/std::max(1.0,el);
    fprintf(stderr,"%st=%.0fs done %lld/%zu (%.3f%%) nodes %.4g mean %.4g EST %.4g rate %.3g n/s ETA %.3g h leaves %lld heavy %lld\n",f?"FINAL ":"",el,ndone,frontier.size(),100.0*ndone/F,sumN,mean,F*mean,rate,(F-ndone)*mean/std::max(1.0,rate)/3600,(long long)nleaf,nheavy); };
  std::thread mon([&](){ while(!fin){ for(int i=0;i<60&&!fin;i++) std::this_thread::sleep_for(std::chrono::seconds(1)); if(!fin) report(false); } });
  std::vector<std::thread> th; for(int i=0;i<TH;i++) th.emplace_back(worker,i); for(auto& t:th) t.join(); fin=true; mon.join(); report(true);
  if(SF) fclose(SF); if(OUT) fclose(OUT); if(HF) fclose(HF); for(FILE* f:CF) if(f) fclose(f);
  fprintf(stderr,"depth hist:"); for(int i=0;i<=R;i++) fprintf(stderr," %lld",dh[i]); fprintf(stderr,"\n");
  if(drainedAt>=0){ long long left=0; for(size_t q=(size_t)drainedAt;q<order.size();q++) if(!doneIdx[order[q]]) left++;
    lpReport(); fprintf(stderr,"DRAINED: stopped cleanly (%s) with %lld jobs not started (resume with the same --state and --out)\n",(DRAINF&&access(DRAINF,F_OK)==0)?DRAINF:"time limit",left); return 4; }
  lpReport(); fprintf(stderr,"DONE frontier run leaves %lld heavy %lld\n",(long long)nleaf,nheavy);
}
