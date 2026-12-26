# The verified run of <3,3,4>: runbook (draft of 2026-12-25)

This is the section for the verified program that `../RUNBOOK.md` does not have yet. It is a draft: the verified
code is complete and its gates pass, but the whole route has not run anywhere (section 6 says what is missing). Read
`README.md` and `PLAN_334.md` first.

## 1. What a run proves

One call of the verified function `rank334_prove` (`src/main_theorem.rs`), made by the driver `rank334`. When the
driver prints `PROVED`, this statement is proved:

> IF every class of Tomar's table (`table_v2.tsv`, the column `cert_lb`; the five classes without a value: 0) has
> its bound, THEN <3,3,4> over F2 has no decomposition with 27 terms or fewer.

The driver, the IP files, the witnesses and the LP oracle are not trusted. With `--set` the statement is about the
changed table; a run for the record has no `--set`, or only bounds that an earlier run of this program printed
(section 5).

## 2. Setup

- Verus 0.2026.11.22.1ce6a59 for the check of the crate (`sh build.sh`: `1461 verified, 0 errors`). The run itself
  needs only cargo: `cargo build --release --offline` in `oracle/`.
- Tomar's archive with its built programs (`B334`, as in `../RUNBOOK.md`, section 3) and the programs of the folder
  above (`ip334`, `iptr.py`): they make the IP files. HiGHS is not needed: the verified run has no LP library.
- Tested on Linux in the container `rust:1.94-bookworm` (aarch64, no network, the dependencies vendored with
  `cargo vendor`): `runs/linux/test.sh`, record `runs/linux/test_2026-12-25.txt`. On a machine with network,
  `cargo build --release` in `oracle/` fetches the dependencies itself. Not tested: more than 4 threads.

## 3. Gates before a run

```bash
sh build.sh                                # 1461 verified, 0 errors
bash runs/s3/bench60.sh                    # the search alone: 78,165 leaves on the 60 jobs of class 658
TH=4 bash runs/s4/gate.sh                  # raises through the ladder and the one call (about 8 minutes)
```

Expected last lines: `S3 BENCHMARK PASSED`, `S4 AND S5 GATES PASSED`. The leaf counts do not depend on the machine
or on the number of threads.

## 4. The run

```bash
bash runs/route/make_route.sh ~/work/route          # the IP files and route.txt (no search; about 2 minutes)
oracle/target/release/rank334 $B334/src/search/inputs/table_v2.tsv ~/work/route/route.txt \
    --threads 192 --record ~/work/rank334.record > ~/work/rank334.log 2>&1
```

The route has, in this order: step A (the 38 classes above class 619, one raise a step, and the steps by the
transposition that the IP of class 619 needs), step B (the 13 plane raises at L = 24 and four planes by the
transposition), step C (class 619), step D (the points 707 and 708 at L = 26), step E (the last step). The ladder
checks every row of every IP against the bounds that it has at that step, so the order matters and a wrong order
fails at once.

Every step ends with one line in the log and in the record: `RAISED class C (bound B now)` with its counts, `BOUND
class C by the transposition`, or `NOT RAISED` with the stage that failed. A leaf count of a plane raise must be the
count of `../RUNBOOK.md`, section 6.2. The count `failed cuts` should be 0; a number above 0 is a fault of the
oracle (it costs time, not soundness) and should be reported.

A step that ends `NOT RAISED` stops the run. Stage 0: a check before the search failed (the bound of the class is
below R, a row without a bound, E is not the class). Stage 5 with open leaves: a leaf has a completion (answer 1:
the class has no higher bound, and the route fails there; answer 2 is a piece whose path could not be taken, which
should not happen).

## 5. Stopping and continuing

Every finished step writes its line to the record at once: `RAISED class C (bound B now)` or `BOUND class C ... (bound
B now)`. Such a line is written only after the verified `Ladder::raise` or `Ladder::mono` has returned true, and then
the contract of the ladder says: under the premise on the table, class C has the bound B. A run that stops ends with
a line that lists all such bounds; a run that is killed has only its step lines, which say the same. A later run
takes the bounds with `--set C=B,..` and a route without the finished steps. Its statement is then about the table
with those bounds; together with the record of the earlier run it gives the statement about Tomar's table. Keep both
records.

There is no restart inside a raise: a raise that is stopped starts again. The long raises (class 619, the two
points) can take many hours on 192 cores (`../RUNBOOK.md`, section 10).

Options for a raise: `--threads N`; `--spill N` (a job of more than N nodes gives its unvisited children back as jobs
of the next round when another thread has no work; default 20,000; `--nospill`); `--maxnodes N` (the node limit of
the first completion search of a leaf, default 2,000,000; a leaf over it is a hard leaf); `--hardmax N` (after the
ordinary rounds every hard leaf is searched on all threads, cut into pieces of at most N nodes; a piece over N is
cut into its children; default 1,000,000). An IP of more than 64 labels (a point) gets the
settings of `../run_plane4.sh` for points by itself (the LP to depth R - 1, the hot rows, the Devex rule, the pass
that stops early); `--plain` switches all tuned settings off.

## 6. Expected time on 192 Graviton cores (rough, 2026-12-25)

From the table of `../RUNBOOK.md`, section 10 (the unverified tools before commit 30d90e0, perfect scaling), with the
ratios measured here on the Mac: the profile search takes 1.72 times the CPU of the unverified search on plane IPs
and 2.0 times on a point IP; the completion search about the same as the `csolve` of that table. In the plane raises
the search was two thirds to four fifths of the CPU time, in the point searches about half.

| Part | Unverified (table) | Verified, likely | Range |
|---|---|---|---|
| Setup, build, gates | 2 to 3 h | 3 h | |
| Step A, the 42 small raises | under 1 h | 1.5 h | |
| Step B, the 13 plane raises | 10 h | 15 h | 12 to 19 h |
| Step C, class 619 | 12 h | 19 h | 8 to 47 h |
| Step D, the two point searches | 4 h | 6 h | 1.5 to 30 h |
| In all | 30 h | 45 h | 25 to 100 h |

At $11.31 an hour that is about $500 (about $280 to $1,100). Not in these numbers: the cost of the rounds on 192
threads (each round ends when its slowest thread ends), and a raise that has to start again. Since stage S7 of the
plan (2026-12-25 14:40) the verified completion search is 1.4 to 1.6 times as fast as the `csolve` of that table on
refuted leaves; that takes roughly a tenth off steps B to D (about 40 hours in all); the table keeps the numbers of
before.

## 7. What is missing (2026-12-25)

0. **The last step does not hold as planned.** The route needs the point classes 707 and 708 at 27 (step D). Commit
   6c9a921 of the main session reports leaves of class 708 at L = 26 with a completion (T mod v3 has rank 26), so
   step D stops with `NOT RAISED` at class 708 and the one call returns false. The main session's finer last step
   (every completion of the leaves of class 708 and a test of every lift) is being built as stage S9 of the plan:
   the lift test, the search in lift mode and the raise of a point in lift mode are verified (S9a, S9b, S9c:
   `raise_v TABLE lift:IP:708` proves that no 26 terms modulo v3 have a small lift); the last step and the one call
   (S9d) are not. Do not start the whole route before they are done.
1. **Speed.** The profile search takes 1.72 times the CPU cycles of the unverified search with its tuned settings on
   the plane benchmark, and about 2 times on the point search of class 707 at L = 25 (the same tree, level by
   level). The verified completion search has the parts g, d, c and b of `../ccore.rs` commit 30d90e0 (stage S7 of
   the plan): 1.6 times as fast as before on point leaves, and still 2.1 to 3.2 times the CPU cycles of the
   unverified search of that commit there (1.4 times on the costly leaves of class 619). Its parts a, e and f are not
   ported.
2. **The pieces of a hard leaf** (done on 2026-12-25) run round by round, and a piece over the limit is searched in
   vain up to the limit before it is cut: on a large leaf that can double the nodes. Not tested on a leaf of more
   than a few million nodes, nor with more than 3 threads.
3. **A restart inside a raise** (stage S7 (a) of the plan).
4. No test with more than 4 threads, no run of the whole route.
