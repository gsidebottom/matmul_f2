# RUNBOOK: the <3,3,4> search on a Linux machine with many cores

This file is for an agent (or a person) who runs the search for the bound rank(<3,3,4>) >= 28 over F2 on a new
machine, without the history of the work. It was written on 2026-12-24 for an AWS r8g.48xlarge (192 Graviton4 cores,
Amazon Linux 2023, no GPU). `README.md` in this folder has the method and the history; this file has the steps.

Read sections 1 to 5 before the first command. Section 9 lists what has **not** been tested yet.

## 1. What is to be shown, and where it stands

The route is Tomar's [1], one level higher. T is the tensor <3,3,4> over F2, A the 9-dimensional space of the first
factors (3x3 matrices, a label is a 9-bit number: bit 3i+j is entry (i,j)). His table gives every class S of
subspaces of A (710 classes under G0 = {a -> P a Q}) a proved lower bound lb(S) for the rank of T mod S.

| Step | Statement | State on 2026-12-25 |
|---|---|---|
| A | 38 classes of dimension 4 and 5 above plane class 619 have bounds 1 or 2 above his table (list in 6.1) | proved on the Mac, minutes of search |
| B | 13 plane classes (dimension 3) have rank >= 25, his table has 24: 658, 677, 683, 679, 659, 682, 680, 673, 668, 657, 687, 678, 685; with their transpose classes these are 17 planes | proved on the Mac, about 50 hours |
| C | plane class 619 has rank >= 25 (uses A) | **not finished on the Mac**: the raise was stopped on 2027-01-01 with 38,611 of 40,666 jobs done (6.3 billion leaves checked, none with a completion; 6.3 and `runs/gate/class619_mac_final_2027-01-01.txt`). The verified run of `verus334/` raised the class |
| D | the point class 707 has rank >= 27 (his table has 26), and no completion of a leaf of the point class 708 at L = 26 lifts with a remainder of rank 1 or 0 (uses B and C: 18 planes at 25) | **done on the Mac, IF C** (2026-12-25): class 707 has no completion (21,877,161 leaves); class 708 has four leaves with a completion, so T mod v3 has rank 26, and none of their 8 classes of completions lifts with a remainder of rank 2 or less (11,872,558 leaves; 6.4) |
| E | rank(<3,3,4>) >= 28 | follows from D by the finer last step (README, 2026-12-25): a decomposition with 27 terms has a first factor of rank 2 or 3 (his Lemma 3.1: the ranks of the first factors of a decomposition sum to at least 36); class 707 excludes rank 2; for rank 3 a symmetry makes the first factor v3 = 84, and the other 26 terms are a completion of a leaf of class 708 whose lift leaves a remainder of rank 1, which D excludes. (The argument of his Proposition 3.2 with 27 for 26 needs class 708 at 27 too, which is false.) |

"Proved" here means: an exhaustive search by programs that are **not formally verified** ended with every case
refuted. Tomar's own results are checked in Lean; ours are not. Say so whenever you report a result.

A step can also **fail**: a *completion* (a decomposition of T mod S with L terms) may exist. That is a result too:
the class has rank exactly L, and the route to 28 ends there. See 7.3.

## 2. How one step works

A *raise* of a class S from L to L + 1 (`run_plane4.sh C L THREADS`):

1. **The IP.** Labels are the nonzero cosets of S. A row says: at most L - lb(W) terms have their first factor in a
   strict superspace W of S. (`mkipS9` of Tomar's archive for dimension >= 2, our `ip334` for the two points.)
2. **The profile search** (`lp/lineenum9vrf`, `lineenum9m4f`, `lineenum9vrf4`: his search with our LP and lookahead
   work) lists every multiset of L labels that meets all rows, up to the symmetry group: the *leaves*. It runs as
   *jobs* (the nodes at depth 3, `frontier3.txt`), and writes the leaves into a pipe.
3. **The leaf checks** (`leafcheck`, with `ccore.rs`): for each leaf, a search for second and third factors
   (b, c) that complete it to a decomposition. No completion in any leaf = the raise holds.

The files of a raise are in its folder (default `runs/raise4/c<C>_L<L>/`):

| File | Meaning |
|---|---|
| `result.txt` | the result line: `RAISED to L+1`, `OPEN: n leaves over the limit`, `NOT RAISED: n leaves have a completion`, or a failure |
| `state.txt` | one line a finished job (index in `frontier3.txt`, nodes, leaves, seconds), written only when all its leaves are checked; a restart skips these jobs |
| `completions.txt` | `SAT ...` lines (a completion, checked by multiplying out) and `ABORT ...` lines (a leaf over `LEAFSECS`) |
| `search.log`, `leafcheck.log` | progress lines (`t=..s done a/b ... leaves n` and `t=..s leaves n root r passed on p (UNSAT u SAT s ABORT a) nodes ..`) |
| `times.txt` | start, end, options, CPU time |

Run the same command again to resume a stopped raise. `touch STOP` in the folder: a clean stop (running jobs finish).

**Leaf counts are exact and machine-independent** (a leaf is a profile that meets every row). Node counts of the
profile search can differ a little between machines and thread counts (the LP bound is floating point: a node that
one run prunes another may keep; every prune passes an exact integer check, so both are valid). The job list at
depth 3 can differ for the same reason. Node counts of the completion search are exact for a given option set.

## 3. Setup on Amazon Linux 2023 (aarch64)

```bash
sudo dnf install -y gcc-c++ clang git python3 python3-pip tmux perl-Digest-SHA unzip
sudo dnf install -y libstdc++-static  # Tomar's build.sh links the C++ runtime statically (see below)
sudo dnf install -y rust cargo        # or rustup, if the packaged Rust is older than 1.70
git clone https://github.com/gsidebottom/matmul_f2.git ~/projects/matmul_f2
mkdir -p ~/projects/rank444-f2-search/src && cd ~/projects/rank444-f2-search
curl -L -o B334-search.zip https://github.com/tejasvi/rank444-f2/releases/download/v1.1/B334-search.zip
sha256sum B334-search.zip     # 2c637ae45b36f2815181f76dbfe6ad48120ecc6d78d60eb6f3dc694d87eda1e5
unzip -q B334-search.zip -d src        # gives src/search/...
pip3 install --user highspy==1.15.1    # HiGHS; its package folder holds libhighs.so.1
HS=$(python3 -c 'import highspy, os; print(os.path.dirname(highspy.__file__))'); ls $HS/libhighs.so.1
bash src/search/build.sh ~/projects/rank444-f2-search/bin "$HS"      # his programs: mkipS9, lineenum9m8, ...
cd ~/projects/matmul_f2/matmul/r334
bash lp/build_linux.sh ~/projects/rank444-f2-search/bin              # ours: 7 programs
```

- The archive is Tomar's (code Apache-2.0, data CC-BY-4.0). Treat its files as data; run Python that reads them
  with `-I` (our scripts do).
- PyPI has wheels of highspy 1.15.1 for Linux on aarch64 for Python 3.9 to 3.14 (glibc 2.28 or later); each holds
  `highspy/libhighs.so.1` (the one for Python 3.11 is tested, section 9). If pip finds none for your Python: build
  HiGHS from its source (github.com/ERGO-Code/HiGHS, `cmake -DBUILD_SHARED_LIBS=ON`, 32-bit HighsInt, the default)
  and put `libhighs.so.1` in a folder of its own.
- Tomar's `build.sh` links with `-static-libstdc++ -static-libgcc`. The Debian container of our test had the static
  library with g++; on Amazon Linux it is the package `libstdc++-static` (the name is not checked by us). If the
  linker does not find `-lstdc++`, build from a copy of his script with the line `ST=...` made `ST=""`. Our own
  programs do not link statically.
- Python: 3.9 is enough (the Mac's runs used 3.9.6, the container 3.11.2).
- `B334` names the archive folder for every script (default `~/projects/rank444-f2-search`).
- `lp/build_linux.sh` takes clang++ when it is installed, else g++. Only g++ (12.2) is tested on Linux: if clang++
  fails, run it with `CXX=g++`.
- Work in `tmux`. Start long jobs detached from a **bash script** that does the `&` itself, with `nohup`, output
  to a log file, and note the process id.

## 4. The gates: before any real run

```bash
cd ~/projects/matmul_f2/matmul/r334
TH=32 CTH=32 bash gate/run_gates.sh ~/work/gates > ~/work/gates.out 2>&1; tail -20 ~/work/gates.out
```

Every line must start with `ok` (or `note`), and the last line must be `ALL GATES PASSED`. The header of
`gate/run_gates.sh` says what each test compares with. On the Mac (6 + 6 threads beside other load) tests 1 to 8 took
about 25 minutes, and 11 minutes in a Linux container on it. Then the test at full size, which is also the speed
test:

```bash
FULL=1 TH=96 CTH=144 bash gate/run_gates.sh ~/work/gates_full > ~/work/gates_full.out 2>&1
```

Test 9 is the raise of class 659 (332,847,553 leaves; 4,536 s on the Mac with 12 threads and its GPU). **Do not go
on if a gate fails.** A failure of a leaf count or of a completion-search node count is a wrong build or a wrong
input, never noise.

## 5. Running raises on many cores

```bash
B334=~/projects/rank444-f2-search CTH=144 GPU=0 nohup bash raise_queue.sh NAME 96 C1 C2 ... > runs/NAME.out 2>&1 &
```

`raise_queue.sh NAME THREADS CLASS...` freezes a copy of the tools in `runs/raise4/NAME/tools` and runs
`run_plane4.sh C 24 THREADS` for each class in turn (`QL=26` for the points). `runs/raise4/NAME/queue.log` gets a
line at the start and the end of each raise. The queue stops after a raise that fails.

| Variable | Meaning | For this machine |
|---|---|---|
| THREADS (argument) | threads of the profile search | 96 |
| `CTH` | threads of leafcheck | 144 (a checker thread without work costs nothing; the search waits at the pipe when the checker is behind) |
| `GPU` | 1: leafcheck uses Apple's Metal | 0 (the Linux build has no GPU part and says so if asked) |
| `LEAFSECS` | time limit of one leaf, seconds (default 3600) | 900 for plane raises, 300 for point searches: see 7.2 |
| `LEVELS3` | 1: a third level of the completion search on the GPU, with the rule for equal first factors in the GPU's test (only with `GPU=1` and the rule on; default 0) | not on Linux (no GPU) |
| `SECS` | clean stop after this many seconds (default 172800) | default |
| `GAUGE` | the rule for equal first factors in leafcheck (default: on when the class's bound in the IP log is L) | default for planes; `GAUGE=0` for the points, as on the Mac |
| `RAISEX` | bounds of classes above the class, `c=b,c=b,..`, that our own small raises proved | class 619 only (6.1) |
| `ASSUME` | for a point: plane classes taken one higher (or `c=b`) | the 14 classes of 6.4 |

Without a GPU the leaf checks need more CPU than on the Mac: about half of all CPU time. If the search often waits
(its `leaves` number stands still while `leafcheck.log` goes on), give the checker more threads; if the checker
idles, give the search more. Two or three raises can also run side by side with fewer threads each.

Rules that cost us hours when broken:

- **Never edit a script or replace a program that a running job uses.** The queue's frozen `tools` folder exists
  for that. Change the working copies, then start a new queue name.
- **To pause a raise:** `kill -STOP` the search process only (the child of the pid in `search.pid`). The checker
  finishes what it has and waits. `kill -CONT` continues. Do not stop the checker: a leaf's time limit is clock time.
- **A restart loses the jobs that are not in `state.txt`.** The largest jobs come last and can hold hours: on the
  Mac seven of the 2,216 jobs of class 707 held all but 96,000 of its first 9.4 million leaves, and one of them ran
  for 9.2 hours. So cut them. Run the same command with `SPLIT=K` in front (K = 2 or 3): at a resume the script
  first cuts every job that is not done into its sub-jobs K levels below (`exp/split_jobs.sh`: the nodes of the
  search itself at that depth, so the pieces hold exactly the leaves of the job). The lists before the cut stay in
  the folder (`frontier3.before_split<n>.txt`, `state.before_split<n>.txt`), and `split<n>.txt` is the record.
  - **Plan one stop for this, early.** When the count of finished jobs in `search.log` has almost stopped rising
    (class 707 on the Mac: 90% of the jobs after an hour, then nothing for hours), stop the search
    (`kill $(cat DIR/search.pid)`; the checker finishes what it has, the script ends with `search not finished`, and
    the queue ends), then start the same queue command again with `SPLIT=2`. That loses the minutes the open jobs
    have run, and later stops lose little. `SPLIT` works again at a later restart: the open pieces are cut once more.
  - Give `SPLIT` only to a restart that is to cut: it cuts every open job, also after two minutes of a raise. It
    does nothing at the first start of a raise (there is no job list yet).
  - If a run finds the file `SPLITTING` in the folder, the exchange of the two lists was cut off: the result line
    says how to put the lists back.
- Check a result before reporting it: the result line, `completions.txt` empty or decided (7.2), every job once in
  `state.txt`, the leaf total. `bash exp/raise_record.sh runs/raise4/NAME` prints a record of a queue.

## 6. The steps

### 6.1 Step A: the 38 classes above class 619 (minutes)

```bash
STH=8 CTH=8 bash exp/ladder619.sh ~/work/ladder619 > ~/work/ladder619.out 2>&1; tail -3 ~/work/ladder619.out
```

Expected last line: `THE LIST IS THE RAISEX LIST OF CLASS 619 (38 classes)`. The list (class=bound; his table has 18
for 132 and 146, 21 or 22 for the others):

```text
132=19 146=19 221=22 374=22 376=22 399=22 401=22 412=22 413=22 419=22 420=23 427=23 429=23 430=22 433=23 434=23
438=22 439=23 442=22 443=23 446=23 447=23 450=23 451=22 452=23 454=23 455=22 459=23 460=23 461=22 462=23 463=23
464=23 465=23 466=23 470=23 471=23 472=23
```

`gate/raisex_c619.txt` has the list on one line with commas, as `RAISEX` takes it.

Each class takes one or two small searches (`sub_raise.sh`, Tomar's general search `lineenum9m8`). The record of the
first run is `runs/gate/class619_ladder_2026-12-24.txt`.

### 6.2 Step B: the 13 plane raises at L = 24 (about 10 hours on 192 cores, estimated)

```bash
B334=~/projects/rank444-f2-search CTH=144 GPU=0 LEAFSECS=900 nohup bash raise_queue.sh b1 96 \
  659 657 668 685 679 680 678 687 683 673 677 682 658 > runs/b1.out 2>&1 &
```

Expected: every result line `RAISED to 25` (673, 687 and 685 name their transpose classes 660, 686, 684; 658 gives
672 by the transposition as well, see README), with these leaf counts. The Mac's raises found no completion.

| Class | Leaves | Jobs and nodes on the Mac | Note |
|---|---|---|---|
| 659 | 332,847,553 | 4,364 jobs, 5.55e9 nodes | |
| 657 | 247,055,483 | 2,201 jobs, 3.70e9 | |
| 668 | 266,866,862 | 2,942 jobs, 4.53e9 | |
| 685 | 400,459,304 | 4,175 jobs, 7.05e9 | with 684 |
| 679 | 1,009,044,933 | 4,823 jobs, 1.38e10 | one leaf took 295,821,272 nodes of the completion search (over an hour on one thread) |
| 680 | 1,219,299,292 | 3,260 jobs, 1.56e10 | |
| 678 | 1,886,616,154 | 2,228 jobs, 2.48e10 | |
| 687 | 1,702,149,209 | 4,425 jobs, 2.64e10 | with 686 |
| 683 | 2,103,419,734 | 4,987 jobs, 2.77e10 | |
| 673 | 1,957,272,346 | 5,286 jobs, 2.84e10 | with 660 |
| 677 | 2,181,875,885 | 6,358 jobs, 3.72e10 | |
| 682 | 2,300,065,290 | 3,567 jobs, 3.74e10 | |
| 658 | 2,068,983,806 | 8,768 jobs, 3.68e10 | with 672; on the Mac it ran with older tools, without the transposition |

A leaf count that differs from the table is an error (stop and find it), unless the symmetry group differs: the
result line names the group through the job count. Records of the Mac's runs: `runs/gate/plane_raises_q1.txt`,
`_q2.txt`, `_q3.txt`, `runs/gate/leafcheck_full_c658.txt`.

If you only continue the Mac's work, skip this step and take these 13 results as given.

### 6.3 Step C: class 619 at L = 24 (the large unknown)

```bash
RX=$(cat gate/raisex_c619.txt)         # the list of 6.1; take it only when step A has proved it on this machine
B334=~/projects/rank444-f2-search RAISEX=$RX CTH=144 GPU=0 LEAFSECS=900 nohup bash raise_queue.sh c619 96 619 \
  > runs/c619.out 2>&1 &
```

- With the 38 bounds its IP has 2,598 jobs. Sampled estimates of its size: 0.8, 1.9 and 5.4 billion leaves.
- On the Mac (4.1 hours, then paused): 1,378 jobs done; 198 million leaves checked, **none with a completion**;
  three leaves over the one-hour limit, not decided when this was written.
- On the Mac it went on from 2026-12-25 22:56 from these 1,378 jobs (queue `q7`; README, "Class 619 again"):
  `SPLIT=2` cut the 1,220 open jobs into 39,288 sub-jobs, and the checker has the third level on the GPU
  (`LEVELS3=1`, Apple's Metal only). The paused run left five `ABORT` lines; the leaf script decides them.
- The Mac's run was stopped by hand on 2027-01-01, without a result: 38,611 of 40,666 jobs done, 6.3 billion leaves
  checked, none with a completion, and 67 leaves over the limit without a verdict. The final record is
  `runs/gate/class619_mac_final_2027-01-01.txt`, with the final job list and finished jobs in
  `runs/gate/class619_mac/data`.
- Its cost is in rare, very large leaves (of 8,220 sampled leaves the 100 costliest held 76% of the nodes), and
  they come in pockets: the jobs with the labels 2, 4, 6, 16, 18 (prefixes such as `2,2,2`, `2,4,6`, `2,2,16`).
- Expect leaves over the limit. Decide them as in 7.2.
- If it must be restarted, restart it with `SPLIT=2` (section 5).
- To continue the Mac's run and not start over: `gate/c619_mac/` has its job list (`frontier3.txt`, 2,598 jobs) and
  its `state.txt` (the 1,378 jobs whose leaves were all checked there: 851,452,648 nodes, 45,778,855 leaves). Copy
  both into `runs/raise4/c619_L24/` before the first start; the script then builds the IP, keeps the job list and
  skips those jobs. The result then rests on the Mac's checks for these jobs: say so. The 12 jobs that were in
  progress on the Mac (about 152 million leaves checked) start again. Such a first start is a resume for `SPLIT`:
  with `SPLIT=2` all 1,220 open jobs are cut at once.

### 6.4 Step D: the two point searches at L = 26

```bash
A=658,677,683,679,659,682,680,673,668,619,657,687,678,685        # the 14 raises; the script adds the transposes
B334=~/projects/rank444-f2-search QL=26 GPU=0 GAUGE=0 NOSTOP=1 ASSUME=$A CTH=96 LEAFSECS=300 nohup bash \
  raise_queue.sh pt 64 707 708 > runs/pt.out 2>&1 &
# when runs/raise4/c707_L26/qS_c707.t is there (a minute after the start), and later the same for class 708:
WATCH=1 nohup bash mopup_open.sh runs/raise4/c707_L26 707 48 --gauge > runs/mop707.out 2>&1 &
# when a point search and its leaf script have ended: every completion of every leaf, and every lift
bash exp/allcomp_run.sh runs/raise4/c707_L26 707 10 96
bash exp/allcomp_run.sh runs/raise4/c708_L26 708 84 96
```

- **`NOSTOP=1`**: a completion does not stop the search. Class 708 has completions (the Mac found four), and the
  finer last step needs every leaf of the class. Without the switch the first completion stops the search, and it
  must be resumed (with `SPLIT`) by hand.
- **The lift test** (`exp/allcomp_run.sh`, seconds a leaf): `allcomp_result.txt` must start with `NONE` (no leaf
  with a completion: class 707 on the Mac) or `OK` (class 708 on the Mac: 8 classes of completions, every lift with
  a remainder of rank 3 or more). `RANK2` is a decomposition of <3,3,4> with 28 terms: the route still holds, and
  with it the rank is exactly 28; report it. `RANK1` is a decomposition with 27 terms, so the rank is 27 (Tomar's
  lower bound): stop and report at once. `ERROR` means a leaf over the limit that 7.2 has not decided, or a leaf
  whose enumeration did not end. The program checks every decomposition it reports and multiplies it out.

- The result line ends with `IF the bounds of the classes ... are one higher than in Tomar's table`: the result of
  a point search holds only when every class of that list is raised (steps B and C).
- A point IP has 255 labels and 417,198 rows; its leaf checks are slow (about 15 to 30 microseconds a node on a Mac
  core, 255 functionals) and are the limit.
- **Class 708 on the Mac, the whole search** (2026-12-25 03:24 to 22:55, 19.5 hours with a stop at its first
  completion, 211 CPU-hours; `runs/gate/point708_L26_2026-12-25.txt`): 1,349 jobs under its group of order 336, cut
  into 128,174 pieces, **11,872,558 leaves** (this count must come out on any machine with the same `ASSUME`), 4 with
  a completion (`runs/gate/point708_completions_2026-12-25.txt`), none over the limit of 300 s. The lift test gave
  `OK`: 2 classes of completions under GL4 in each of the four leaves, no lift with a remainder of rank 2 or less.
  Of its sub-jobs the largest held 30% of the nodes and the largest 10 held 81%.
- Optional, a slightly stronger problem: `ASSUME` also takes `class=bound`. Our survey of 2026-12-22 raised 40 low
  plane classes above Tomar's table (`gate/low_planes.txt`). `STH=96 CTH=96 GPU=0 bash exp/ladder_low.sh runs/low`
  proves them again (42 steps of `run_plane4.sh`, seconds to minutes each on the Mac; the last line must say that
  the list is the list of the file) and writes `runs/low/low_proved.txt`; add its content to `A` after a comma.
  Measured gain on the Mac: small. Of 17,403 leaves of one heavy job of class 707 the 40 bounds exclude 4.8%, and
  those hold 1.6% of the nodes of the leaf checks. A result with these bounds rests on them too: name them.
- Do not try to raise the low planes that carry the costly leaves. The costly leaves of class 707 have four terms in
  a plane of class 595, and class 595 has rank exactly 22, its bound here (`runs/ub/low_planes_ub_2026-12-24.txt`
  lists ten low plane classes of known rank). Deciding such a leaf through the smaller problem modulo that plane is
  not cheaper either (README, "The image of a point leaf").
- **Class 707 on the Mac, the whole search** (2026-12-24 09:00 to 2026-12-25 03:24, 18.4 hours with two pauses;
  12 + 12 threads beside other jobs; `runs/gate/point707_L26_2026-12-25.txt`): 2,216 jobs, 4,533,586,018 nodes,
  **21,877,161 leaves** (this count must come out on any machine with the same `ASSUME`), none with a completion:
  6,491,800 refuted at the root, 15,385,347 by the completion search of leafcheck (9,917,801,354 nodes), 14 over
  the limit of 3,600 s and refuted by `exp/oneleaf` (4,681,685,005 nodes). 2,214 jobs were done after 11.2 hours;
  the jobs `2,2,3` (892,743,087 nodes, 5,907,734 leaves) and `2,3,4` (2,275,856,238 nodes, 10,050,431 leaves) ran
  7.2 hours more. Seven jobs (`1,2,2`, `1,2,3`, `1,2,4`, `2,2,3`, `2,3,4`, `2,4,5`, `4,5,6`) hold nearly all of
  the work. They are the reason for the planned stop with `SPLIT` (section 5): do it for a point search when
  about 90% of its jobs are done (class 707 on the Mac: after about an hour).
- **Leaves over the limit can be a large part of a point search.** Class 707 had 14 of them in its first 5.6
  million leaves (twelve in the job `1,2,2`, two in the job `1,2,3`, five in one hour) and none in the other 16.3
  million. Twelve have 6.9e7 to 3.2e8 nodes each and two have 1.2e9 and 1.3e9 (all without a completion); while
  they came they cost about as much as all the other leaves together. A leaf over
  the limit is searched twice: by its checker thread until the limit, then by `exp/oneleaf` from the start. So keep
  `LEAFSECS` low here (300), give `mopup_open.sh` many threads beside the search (the three thread counts above are
  first values: watch whether the search waits for the checker and how many `ABORT` lines wait), and do not count on
  the checker to finish such a leaf by itself.
- **`--gauge` for the leaves over the limit of a point search** (new on 2026-12-24, 16:38; the Mac's first six such
  leaves were decided without it). The rule keeps one of the equivalent pairs of second and third factors of terms
  with one first factor. It is sound when no decomposition with fewer terms than the leaf exists: at L = 26 that is
  Tomar's bound 26 for the two point classes (`cert_lb` in his `table_v2.tsv`), so a leaf decided with it rests on
  that bound; say so in the record. All but two of the 14 leaves over the limit of class 707 have a label twice.
  Measured on two of them: 51,599,469 nodes with the rule for 141,348,380 without, and 2.5 times fewer nodes at equal
  progress on the other. Keep `GAUGE=0` for the checker of a point search: on ordinary leaves the rule gave 14% fewer
  nodes on one sample (760 leaves) and 28% more on another (1,734 leaves), the same verdicts.

## 7. Special cases

### 7.1 What a finished step must look like

- `result.txt` starts with `c<C> L=<L> RAISED to <L+1>`.
- `state.txt` has every job of `frontier3.txt` once; its leaf sum equals the search's `leaves` and the checker's.
- `completions.txt` is empty, or holds only `ABORT` lines that 7.2 has decided.

### 7.2 A leaf over the time limit (`OPEN`)

`leafcheck` gives one thread to a leaf. A few leaves need 1e8 to 1e10 nodes. After `LEAFSECS` such a leaf gets an
`ABORT` line and the checker goes on; the raise then ends `OPEN`. Decide these leaves with all cores:

```bash
bash mopup_open.sh runs/raise4/c619_L24 619 160 --gauge      # for a point search too: see 6.4
```

It runs `exp/oneleaf` (the same search tree, shared by the threads, with a record for restarts) on each `ABORT`
line and writes `open_decided.txt`. The raise holds when that file starts with `UNSAT`. With `WATCH=1` the script
runs beside a raise and takes each leaf as it appears (a leaf whose job ran again after a hard stop has its line
twice and is decided once). `--gauge` is sound for a raise from the proved bound of its
class (`times.txt` of such a raise says `gauge 1`), and for a point search at L = 26 by Tomar's bound (6.4).
The work of the checker thread on such a leaf is lost (the leaf is searched again from its root), so a long limit
wastes a thread for that time: on the Mac the point search of class 707, with a limit of an hour, had up to five
of its 12 checker threads on leaves that were then given up.

### 7.3 A leaf with a completion (`SAT`, `NOT RAISED`)

Stop. Do not start the next step (for a point search see below). The checker has already multiplied the
completion out (`verified 1`).
Check it once more by an independent program (`exp/check_ub.py`, see README), keep the line, and report:
the class has rank exactly L. For class 619: the point searches lose a plane (README, "If the raise of class 619
fails"). For a point at L = 26 a completion does not end the route: class 708 has four, so T mod v3 has rank 26.
Run the point searches with `NOSTOP=1` and test every completion with `exp/allcomp_run.sh` (6.4). T minus a lift
of a completion is the point matrix times a 12x12 matrix M. The route ends only if some lift has rank M <= 1: a
decomposition of <3,3,4> with 27 terms, which with Tomar's 27 is the exact rank. Report that at once.

### 7.4 Stopping and cost

The machine costs about $11.31 an hour on demand. When nothing runs, tell the owner so that he can stop it. Before a
stop, end raises cleanly (`touch STOP`), copy `runs/` to durable storage, and commit records only on his word.

## 8. What to record

- For every queue: `bash exp/raise_record.sh runs/raise4/NAME > runs/gate/plane_raises_NAME.txt`.
- The gate output, the ladder output, `open_decided.txt` of every raise that had leaves over the limit.
- Machine, thread counts, times, and the commit of the tools.
- The final statement, with its conditions spelled out (section 1).

## 9. Not tested yet (2026-12-24)

- **The Linux build: tested in a container, not on Amazon Linux.** On 2026-12-24 Tomar's `build.sh`,
  `lp/build_linux.sh` and all nine gates passed in a Debian 12 container on the Mac (aarch64, g++ 12.2, rustc
  1.94.1, Python 3.11, mawk, 6 + 6 threads, no network) with the node and leaf counts of the Mac, linked with the
  `libhighs.so.1` of the wheel highspy 1.15.1 for Linux on aarch64 (`gate/linux_test/`; the counts and the
  checksums: `runs/gate/handoff_2026-12-24.txt`, section 18). Two classes of step A ran there too (132 and 221),
  with the Mac's results. The search programs, his and ours, take their own LP solver first and HiGHS only when it
  gives up; in a third run every LP went to HiGHS (`--highs`), and both programs gave the leaves of their own
  solver. So these are still new on your machine: Amazon Linux 2023 with its compilers and its Python 3.9. If the
  search stops with a HiGHS error, check that the library has a HighsInt of 32 bits.
- **x86-64.** There the search uses its plain paths, tested only by a macOS build with `-U__ARM_NEON`.
- **More than 12 threads.** Nothing here has run on 192 threads. Watch the first raise: CPU use, whether the
  search or the checker waits, memory (12 threads of a point search use 0.6 GB).
- **`mopup_open.sh` with a raise** (`WATCH=1`) ran on the Mac for point 707 with 5 threads; not with 160.
- **`NOSTOP=1` and `exp/allcomp_run.sh`** ran only on the Mac: the switch for the last 79,023 sub-jobs of class 708,
  the lift test on its four leaves with a completion. The lift test has not met a leaf of class 707.
- **`SPLIT` at full size.** It passed the pipeline test (the 60 benchmark jobs of class 658, cut twice) and, for the
  cutting itself, two jobs of the real point search of class 707 (`runs/gate/handoff_2026-12-24.txt`, 17); it has
  not cut the open jobs of a raise that had run for hours. Look at `split<n>.txt` after a cut: the count of
  sub-jobs, and that no leaf lies above them (the script stops if one does).
- **The stack limit.** `run_plane4.sh` sets `ulimit -s 262144` on Linux for the search's large thread frames (the
  Mac build gives its threads 256 MB another way). In the container the raises ran with it, and the plane benchmark
  also ran with the default of 8 MB. If a search crashes at once on a larger problem, look here first.

## 10. Expected time on 192 Graviton cores (rough)

| Part | Likely | Range |
|---|---|---|
| Setup, build, gates | 2 to 3 h | |
| 6.1 the 38 small raises | under 1 h | |
| 6.2 the 13 plane raises | 10 h | 8 to 12 h |
| 6.3 class 619 | 12 h | 5 to 30 h |
| 6.4 the two point searches, with their leaves over the limit | 4 h | 1 to 20 h |

Basis: the Mac's measured CPU and GPU hours, a GPU node counted as 8 microseconds of a Mac core, 1.9 Graviton cores
for one Mac core, perfect scaling. Class 619's size is known only to a factor of 3. For the point searches: what
took the Mac 9.7 hours on class 707 is about an hour and a quarter at these rates. Both classes have now ended on
the Mac: 167 (class 707) and 211 (class 708) CPU-hours of search and leaf checks, about 3.7 hours on 192 cores at
these rates, plus the leaves over the limit of class 707 (14 on the Mac, none in class 708).

The table is from measurements before the night of 2026-12-24. Since then the completion search of `ccore.rs` has
the same tree with less work (README, the last section): a third of the CPU time on the leaves of a point search,
two thirds on plane leaves. In the point search of class 707 on the Mac the leaf checks and the leaves over the
limit had taken about half of the CPU time, so 6.4 may need about two thirds of the time above. In the plane raises
the leaf checks were a fifth to a third of the CPU time (the Mac's GPU did the rest of them), so 6.2 and 6.3 change
less.

## References

1. T. S. Tomar. "The rank of 4x4 matrix multiplication over F2 is at least 35." 2026.
   [hexagonmath.org/2611.00372v2](https://hexagonmath.org/2611.00372v2); programs and Lean proof:
   [github.com/tejasvi/rank444-f2](https://github.com/tejasvi/rank444-f2), doi:10.5281/zenodo.23761132.
