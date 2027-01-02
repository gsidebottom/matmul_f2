# verus334: the <3,3,4> search verified with Verus

A Rust crate, verified with Verus, for one statement: **if every class of Tomar's table of <3,3,4> has the bound
of that table, then <3,3,4> over F2 has no decomposition with 27 terms or fewer.** It is to replace the unverified
tools of the folder above (`../RUNBOOK.md`) for the run on a large machine. `PLAN_334.md` has the theorem, the
trusted base, the design, the stages with their gates, and the state under "Status".

**The verified code for the whole statement is there. The statement itself is not proved yet**: that needs the long
run of the route (58 raises, 4 steps by the transposition and the last step; class 619 and the two point searches
take many hours on 192 cores).

## State (2026-12-25, 11:00)

The one call `rank334_prove` (`src/main_theorem.rs`) verifies with `--no-cheating`. It has no precondition, and its
contract names only the table: when it returns true and every class of the table has its bound (`tomar_premise`),
<3,3,4> has rank 28 at least (`rank_ge_28`, `src/top.rs`). The stages of the plan:

- **S1, the base** (done): first factors of 9 bits, second and third factors of 12 bits, a target of 108 rows, the
  statement, decompositions modulo a subspace (`src/quot.rs`), the check of a symmetry (`src/ip_sym.rs`).
- **S2, the completion search** (done): `src/ksearch.rs` and the modules it names. It has the three rules of
  `../ccore.rs`. On every leaf without a completion of the gate files it has the verdict and the node count of
  `../csolve --pairsym --gauge`, and before stage S7 it took 1.3% to 2.7% more CPU cycles.
- **S3, the profile search** (gate passed; 20 of 20 negative controls rejected): a small verified search
  (`src/ip_dfs.rs`) that takes every bound from an oracle without a contract and checks it (`src/ip_cert.rs`: weak
  duality in 64-bit integers). The oracle is a port of Tomar's LP search to safe Rust (`oracle/`). On the 60
  benchmark jobs of class 658 it lists the 78,165 leaves of the unverified search, with 1.72 times the CPU cycles of
  that search in its tuned setting; on the point search of class 707 at L = 25 it has the same tree level by level,
  with 2.0 times the CPU time.
- **S4, the raise and the ladder** (verified; gates passed; 48 negative controls): jobs and threads in rounds with
  the spill (`src/ip_run.rs`, `src/ip_par.rs`: a long job gives its unvisited children back as jobs of the next round
  when another thread has no work), the leaf of a raise (`src/kleaf.rs`), one hard leaf on all threads in pieces
  (`src/kpiece.rs`, `src/ip_hard.rs`), the map modulo a subspace with the way back from the quotient
  (`src/qmap.rs`), the entry point of a search (`src/ip_entry.rs`), the raise (`src/raise.rs`), the ladder
  (`src/ladder.rs`). Class 640 from 23 to 24 through the verified ladder: 247,623 leaves, the count of the
  unverified raise, all refuted. Step A of the route (42 raises) through the one call: every leaf count as in the
  unverified record, 79 minutes on 3 threads of this Mac.
- **S5, the last step and the one call** (verified; the driver is written): `src/flat.rs`, `src/last.rs`,
  `src/main_theorem.rs`.
- **S6, speed and the run** (in progress): the tuned settings and the point settings of the unverified search are
  ported; the pieces of a hard leaf; `runs/route/make_route.sh` writes the route of the whole run; both crates build
  and pass a test on Linux (`runs/linux/`); `RUNBOOK.md` here is a draft with an estimate of the time.
- **S7, the speedups of `../ccore.rs` commit 30d90e0 in the completion search** (parts g, d, c and b; gate passed;
  24 of 24 negative controls rejected): the count ends early or finds a contradiction among the tight equations
  (`src/kcontra.rs`, checked); a child's first test reads information derived from the parent's, with every derived
  vector and solution checked (`src/kvirt.rs`); the rank of M + b c^T from the rank of M by the rank-one rule, proved
  (`src/rank1.rs`, `src/rankex.rs`). The same tree and every output line on the 14 leaf sets of that commit's gates;
  1.6 times as fast on point leaves, 1.4 on the costly leaves of class 619, 1.6 on plane leaves; still 1.4 to 3.2
  times the CPU cycles of the unverified search of that commit. Not ported: its parts a, e and f.
- **S9, the finer last step** (S9a to S9d verified, gates passed; not run on the real class 708 at L = 26): the main session found completions
  of class 708 at L = 26 (commit 6c9a921), so the last step needs, for class 708, that no completion of a leaf has a
  lift with a remainder of rank 1 or 0. S9a: the lift test with a proof (`src/lift.rs`; 4,095 certificates found by an
  unproved elimination, each checked). S9b: the completion search in lift mode (a completion that passes the test
  ends its node), with the node and completion counts of the unverified `../exp/allcomp` on the four leaves of class
  708. S9c: the raise of a point in lift mode (`src/raise_lift.rs`, `Ladder::raise_lift`): every group element of
  the point IP is checked as a symmetry of <3,3,4> that fixes the point, and the raise proves `no_lift(v, R)`: no R
  terms modulo v have a small lift. S9d: the finer last step (`theorem_last_fine` in `src/last.rs`: v2 at 27, v3 at
  26 and no small lift of 26 terms at v3) as a step of the one call; the route ends with `lift 708` and `lastfine
  707 708`. Since 2026-12-26 a lift step searches every leaf to its end in its job, with the node limit `--liftmax`
  (default: none), as lift mode cannot cut a hard leaf into pieces (`runs/s9/gate_hardlift.sh`).
- **The second pass over the hard leaves** (2026-12-27; verified; for step C, class 619): a leaf over `--maxnodes`
  nodes in its first completion search is a hard leaf. Before, all hard leaves waited for the end of the rounds and
  were then searched one after the other, each on all threads in pieces; class 619 has an estimated 20,000 to 50,000
  of them, so that took days with most cores idle. Now the second pass runs them as jobs, each on one thread, all
  threads at once, with the node limit `--secondmax` (default 300,000,000), and only the leaves above it go to the
  pieces (`run_pass` and `run_threads` in `src/ip_par.rs`). `RUNBOOK.md`, section 5, has the way to run step C again
  with it.

## Checking it

```bash
sh build.sh
```

Expected: `verification results:: 1468 verified, 0 errors`. It needs Verus 0.2026.11.22.1ce6a59 (`VERUS` names the
binary; default `~/tools/verus/verus-arm64-macos/verus`) and runs with `--no-cheating`. `NT` sets the threads
(default 4).

The programs that are not verified are in the crate `oracle/` (safe Rust only): `cargo build --release --offline`
there builds the drivers.

| Program | What it does |
|---|---|
| `oracle/target/release/rank334 TABLE ROUTE` | the one call on a route file: a raise, a step by the transposition, a step by a containment (`mono`, since 2027-01-01) or the last step a line |
| `oracle/target/release/raise_v TABLE STEP..` | steps of the verified ladder, each `IP_FILE:CLASS` or `tr:C:C2` |
| `oracle/target/release/ipsearch IP FRONTIER JOBS` | the profile search alone on jobs of a frontier file |
| `target/release/examples/ksolve_v` | the completion search alone on a file of leaves (`--pieces NT B`: as hard leaves, in pieces on NT threads) |

The gates need Tomar's archive (`B334`, as the scripts of the folder above), the programs of the folder above, and
cargo with the three Verus crates in its cache (`--offline`).

| Stage | Gate | Negative controls | Records |
|---|---|---|---|
| S1 | `bash runs/s1/run.sh` | `bash runs/s1/controls.sh` (7 faults) | `runs/s1/gate.txt`, `runs/s1/controls.txt` |
| S2 | `bash runs/s2/run.sh`, `bash runs/s2/sample658.sh`, `bash runs/s2/speed.sh` | `bash runs/s2/controls.sh` (24 faults) | `runs/s2/gate.txt`, `gate_c658.txt`, `speed.txt`, `controls.txt` |
| S3 | `bash runs/s3/bench60.sh`, `bash runs/s3/small.sh` | `bash runs/s3/controls.sh` (20 faults) | `runs/s3/bench60.txt`, `small.txt`, `controls.txt` |
| S4, S5 | `bash runs/s4/gate.sh` (`FULL=1` adds the point search) | `python3 runs/s4/controls.py` (48 faults) | `runs/s4/gate.txt`, `runs/s4/controls.txt` |
| S6 | `bash runs/s6/pieces.sh` (the pieces of a hard leaf), `bash runs/linux/test.sh` (in a Linux container) | `python3 runs/s6/controls.py` (17 faults) | `runs/s6/pieces.txt`, `runs/s6/controls.txt`, `runs/linux/test_2026-12-25.txt` |
| S7 | `bash runs/s7/gate.sh` (14 leaf sets, every output line against `runs/s7/vbase`) | `python3 runs/s7/controls.py` (24 faults) | `runs/s7/gate.txt`, `runs/s7/controls.txt` |
| S9a, S9b | `bash runs/s9/gate_lift.sh` (the lift test), `bash runs/s9/gate_search.sh` (the search in lift mode) | `python3 runs/s9/controls_lift.py` (9 faults), `python3 runs/s9/controls_search.py` (9 faults) | `runs/s9/gate_lift.txt`, `gate_search.txt`, `controls_lift.txt`, `controls_search.txt` |
| S9c | `bash runs/s9/gate_raise.sh` (point raises in lift mode, about 12 minutes; `FULL=1` adds class 708, about 62), `bash runs/s9/gate_liftjobs.sh` (the threads on the four leaves of class 708 at L = 26 with a completion) | `python3 runs/s9/controls_raise.py` (14 faults) | `runs/s9/gate_raise.txt`, `gate_raise_708.txt`, `gate_liftjobs.txt`, `controls_raise.txt` |
| S9d | `bash runs/s9/gate_last.sh` (the one call through the finer last step on a planted table, minutes), `bash runs/s9/gate_hardlift.sh` (hard leaves in lift mode and the limit `--liftmax`, about 15 minutes) | `python3 runs/s9/controls_last.py` (10 faults) | `runs/s9/gate_last.txt`, `controls_last.txt`, `gate_hardlift.txt` |
| Second pass | `bash runs/second/gate_second.sh` (raises with forced hard leaves, every leaf count as before; the four leaves of class 708) | `python3 runs/second/controls_second.py` (8 faults) | `runs/second/gate_second.txt`, `controls_second.txt` |
| Route | `bash runs/route/gate_tr.sh` (the transposition that `../iptr.py` adds to the group of 12 IPs of the route, through the verified raises, about 30 minutes), `bash runs/linux/test.sh` in the container `rust:1.94-bookworm` | | `runs/route/gate_tr.txt`, `runs/linux/test_2026-12-26.txt` |

A control plants one fault in a copy of the crate and expects Verus to reject it.

## What is trusted

The statement (`src/top.rs`, `tomar_premise` in `src/main_theorem.rs`, `lb_ok` in `src/quot.rs`: about 60 lines),
Tomar's table as the driver reads it, Verus with the specifications of vstd, the Rust compiler and the machine.
Not trusted: the IP files, the witnesses, the LP oracle, the job lists and the drivers. They are safe Rust
(`#![forbid(unsafe_code)]`), and verified code checks everything it takes from them. A fault there can make a run
slow or make it fail; it cannot make the call return true.

## Where the code comes from

The base, the canonicity test, the model of an IP, the orbit argument and the ladder are taken over from the
verified proof of <3,3,3>, `../../r22/tomar_port_2026-12-08/verus_ckern`, with the dimensions changed. New here: the
completion search (it mirrors `../ccore.rs`), the profile search with certificates, the way back from the quotient,
the premise of the rule for equal first factors as a hypothesis, the case of rank one and the last step.
