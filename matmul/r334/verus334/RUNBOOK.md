# The verified run of <3,3,4>: runbook (draft of 2026-12-26)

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

- Verus 0.2026.11.22.1ce6a59 for the check of the crate (`sh build.sh`: `1468 verified, 0 errors`). The run itself
  needs only cargo: `cargo build --release --offline` in `oracle/`.
- Tomar's archive with its built programs (`B334`, as in `../RUNBOOK.md`, section 3) and the programs of the folder
  above (`ip334`, `iptr.py`): they make the IP files. HiGHS is not needed: the verified run has no LP library.
- Tested on Linux in the container `rust:1.94-bookworm` (aarch64, no network, the dependencies vendored with
  `cargo vendor`): `runs/linux/test.sh`, records `runs/linux/test_2026-12-25.txt` and, for the code of commit 89e880b,
  `runs/linux/test_2026-12-26.txt`. On a machine with network,
  `cargo build --release` in `oracle/` fetches the dependencies itself. Not tested: more than 4 threads.

## 3. Gates before a run

```bash
sh build.sh                                # 1468 verified, 0 errors
bash runs/s3/bench60.sh                    # the search alone: 78,165 leaves on the 60 jobs of class 658
TH=4 bash runs/s4/gate.sh                  # raises through the ladder and the one call (about 8 minutes)
TH=4 bash runs/s9/gate_last.sh             # the finer last step on a planted table (minutes)
TH=4 bash runs/route/gate_tr.sh            # the transposition in the group of an IP (about 30 minutes)
```

Expected last lines: `S3 BENCHMARK PASSED`, `S4 AND S5 GATES PASSED`, `S9d GATE PASSED`, `TRANSPOSITION GATE
PASSED`. The leaf counts do not depend on the machine or on the number of threads. `runs/route/gate_tr.sh` matters
for the route: `../iptr.py` adds the transposition t(a) = P a^T Q to the group of 12 of its IPs (9 planes of step
B, class 619, both points), and the gate runs the verified group check on such IPs, with P and Q the identity, a
permutation and neither, in the normal mode and in lift mode.

## 4. The run

```bash
bash runs/route/make_route.sh ~/work/route          # the IP files and route.txt (no search; 81 s on the Mac)
oracle/target/release/rank334 $B334/src/search/inputs/table_v2.tsv ~/work/route/route.txt \
    --threads 192 --record ~/work/rank334.record > ~/work/rank334.log 2>&1
```

The route has, in this order: step A (the 38 classes above class 619, one raise a step, and the steps by the
transposition that the IP of class 619 needs), step B (the 13 plane raises at L = 24 and four planes by the
transposition), step C (class 619), step D (the point 707 at L = 26, raised to 27, and the point 708 at L = 26 in
lift mode), step E (the finer last step: 707 at 27, 708 at 26 and no small lift of 26 terms at 708). The ladder
checks every row of every IP against the bounds that it has at that step, so the order matters and a wrong order
fails at once.

Every step ends with one line in the log and in the record: `RAISED class C (bound B now)` with its counts, `NO
LIFT class C (no small lift of N now)` for the raise in lift mode, `BOUND class C by the transposition`, or `NOT
RAISED` (`NOT PROVED no lift of` in lift mode) with the stage that failed. Since 2027-01-01 a route may also have
the step `mono C C2`: class C gets the bound of class C2 when a map a -> P a Q, or a -> P a^T Q, sends the
representative of C into the representative of C2. Its line is `BOUND class C by a containment in class C2`; when
there is no such map, the route stops with a line that says so. The route of the whole run has no such step
(`runs/mono` has its gate and a route that uses it). A leaf count of a plane raise must be the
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

### A run from step C on (2026-12-27: the second pass)

The code before 2026-12-27 searched the hard leaves after the rounds one after the other, each on all threads.
Class 619 has many of them (section 6), so step C of that code can spend days there with most cores idle. To run
step C again with the second pass: stop the run (its `rank334` process; keep its record and log), then

```bash
git pull && (cd oracle && cargo build --release)
# the bounds of the finished steps (59 lines: the 42 steps of A and the 17 of B), and the route from step C on
SETS=$(sed -nE 's/^step [0-9]+: (RAISED|BOUND) class ([0-9]+) .*\(bound ([0-9]+) now\).*/\2=\3/p' ~/work/rank334.record | paste -sd, -)
echo "$SETS" | tr ',' '\n' | wc -l
sed -n '/^# step C/,$p' ~/work/route/route.txt > ~/work/route/route_C.txt
oracle/target/release/rank334 $B334/src/search/inputs/table_v2.tsv ~/work/route/route_C.txt --set "$SETS" \
    --threads 192 --record ~/work/rank334_C.record > ~/work/rank334_C.log 2>&1
```

The route file must stay in the folder of the IP files (their names are read from it). A class that step A raised
twice has two lines in the record; `--set` takes them in order, so the second bound holds. The record of the first
run and that of this one together give the statement about Tomar's table (section 5 above). Before the run,
`TH=32 bash runs/second/gate_second.sh ~/work/gsec` (minutes) tests the second pass on the machine; its tests 6 to 8
need the files of the main session's run of class 708 on the Mac and are skipped where they are missing.

Options for a raise: `--threads N`; `--spill N` (a job of more than N nodes gives its unvisited children back as jobs
of the next round when another thread has no work; default 20,000; `--nospill`); `--maxnodes N` (the node limit of
the first completion search of a leaf, default 2,000,000; a leaf over it is a hard leaf); `--secondmax N` (since
2026-12-27: after the ordinary rounds, the second pass searches all hard leaves again, each on one thread, all
threads at once, with the node limit N; default 300,000,000; 0, or a value not above `--maxnodes`: no second
pass); `--hardmax N` (every hard leaf that is left is searched on all threads, one after the other, cut into
pieces of at most N nodes; a piece over N is cut into its children; default 1,000,000); `--liftmax N` (the node limit of every leaf of a lift step, in the
place of `--maxnodes` and `--hardmax`; default: none. Lift mode cannot cut a leaf into pieces, so a hard leaf there
would be searched again after the rounds on one thread while the other threads wait; with `--liftmax` every leaf of
a lift step is searched to its end in its job, and a leaf over N ends the step with NOT PROVED. Before 2026-12-26 a
lift step took `--maxnodes` and then `--hardmax`, below it, so no hard leaf of a lift step could be refuted). An IP of more than 64 labels (a point) gets the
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
| Step D, the two point searches | 4 h | 6 h | 1.5 to 30 h (see below) |
| In all | 30 h | 45 h | 25 to 100 h |

At $11.31 an hour that is about $500 (about $280 to $1,100). Not in these numbers: the cost of the rounds on 192
threads (each round ends when its slowest thread ends), and a raise that has to start again. Since stage S7 of the
plan (2026-12-25 14:40) the verified completion search is 1.4 to 1.6 times as fast as the `csolve` of that table on
refuted leaves; that takes roughly a tenth off steps B to D (about 40 hours in all); the table keeps the numbers of
before.

Step D is larger than the table says. On the Mac the unverified search of class 707 at L = 26 took 166.6
CPU-hours for its search and leaf checker (`../runs/gate/point707_L26_2026-12-25.txt`; two of its jobs held 70% of
the nodes) and about 45 thread-hours of `exp/oneleaf` for its 14 hardest leaves; that of class 708 took about 211
CPU-hours and ended on 2026-12-25 at 22:55 with 11.9 million leaves, 4 of them with a completion
(`../runs/raise4/c708_L26/times.txt`). The verified searches take about twice that: step D is about 850 CPU-hours,
4.5 hours on 192 cores if the work spreads well. Lift mode does not change this: the leaf checks of that run ran
without the rule for equal first factors, as lift mode does, and took 6.8 of its about 210 CPU-hours, and on 7,755
sampled leaves lift mode took 1.03 to 1.08 times the CPU of the verified normal mode, with the same node count on
every leaf (`runs/s9/measure_lift708.txt`, `measure_lift708_big.txt`). The work of class 708 is very uneven: 3 of
its 128,174 jobs took about 10 hours of one thread each and hold 93% of its leaves, so on 192 cores the time of
step D depends on how well the spill splits them.

**The hard leaves of class 619** (2026-12-27). The unverified run of class 619 on the Mac has many leaves far above
the node limit: in the first 1.17 billion leaves of its present run its leaf checker stopped 205 at 900 s, and
those decided so far needed 1.4e8 to 2.6e9 nodes each. From that tail, and from the rate of hard leaves of step A
on the Mac (30 in 1.57 million leaves), class 619 has roughly 20,000 to 50,000 leaves over 2,000,000 nodes. That
is an estimate, not a count. The code before 2026-12-27 searched each of them alone on all threads after the rounds:
a few seconds each while most threads wait for the largest piece of the round, so one to four days. The second
pass searches them all at once, one a thread; the few hundred over 300,000,000 nodes still go to the pieces, half
a minute to a minute each on 192 threads. By the same estimate the hard leaves then need 3e11 to 9e11 nodes of the
completion search, 3 to 10 hours of the 192 cores, most of it the search itself. One real leaf of class 619 over
the time limit, 157.6 million nodes, took 2 rounds of pieces and 7.3 minutes on 4 threads of the Mac
(`runs/m619/hardleaf_test.txt`).

## 7. What is missing (2026-12-26)

0. **The finer last step is new and has run only on a planted table.** Commit 6c9a921 of the main session found
   leaves of class 708 at L = 26 with a completion (T mod v3 has rank 26), so class 708 cannot be raised to 27.
   The route now ends with the finer last step of stage S9 of the plan (all verified): class 708 at L = 26 in lift
   mode (no 26 terms modulo v3 have a small lift) and `lastfine 707 708`. The raise of class 708 in lift mode has
   run only at L = 25 (no leaf), and the whole way of the finer last step only on a table with the 17 planes planted
   at 26 (`runs/s9/gate_last.sh`), where the point IP has no solution. Lift mode cannot cut a hard leaf into
   pieces, so a lift step searches every leaf to its end in its job, with the node limit `--liftmax` (default:
   none; `runs/s9/gate_hardlift.sh`); a very large leaf holds one thread for its time.
1. **Speed.** The profile search takes 1.72 times the CPU cycles of the unverified search with its tuned settings on
   the plane benchmark, and about 2 times on the point search of class 707 at L = 25 (the same tree, level by
   level). The verified completion search has the parts g, d, c and b of `../ccore.rs` commit 30d90e0 (stage S7 of
   the plan): 1.6 times as fast as before on point leaves, and still 2.1 to 3.2 times the CPU cycles of the
   unverified search of that commit there (1.4 times on the costly leaves of class 619). Its parts a, e and f are not
   ported.
2. **The pieces of a hard leaf** (done on 2026-12-25) run round by round, and a piece over the limit is searched in
   vain up to the limit before it is cut: on a large leaf that can double the nodes. Tested on one leaf of class
   619 of 157.6 million nodes (2026-12-26: 10% more nodes than `exp/oneleaf`, 7.3 minutes on 4 threads), not with
   more than 4 threads. Since 2026-12-27 the second pass takes every hard leaf up to `--secondmax` nodes first, all
   at once (`runs/second/gate_second.txt`); tested on the Mac with 4 threads only.
3. **A restart inside a raise** (stage S7 (a) of the plan).
4. No test with more than 4 threads, no run of the whole route. On 2026-12-26 `make_route.sh` made the route on the
   Mac (57 raises, 1 raise in lift mode, 4 steps by the transposition, the finer last step; 58 IP files), and the
   transposition in the groups of its IPs passed the verified group check (`runs/route/gate_tr.txt`).
