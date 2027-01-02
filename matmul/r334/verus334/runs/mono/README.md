# A route step for a containment, and the three raises of `../caps` with it (2027-01-01)

Greg: "yes, add the containment step to the driver". It is the offer under "Not done" of `../caps/README.md`.

**The change.** A route of the driver `rank334` may have the step `mono C C2`: class C gets the bound of class C2
when a map a -> P a Q, or a -> P a^T Q, sends the representative of C into the representative of C2. The change is
48 lines in two files of the driver, which is not verified: `mono_sym` in `../../oracle/src/route.rs` finds the map,
and `../../oracle/src/bin/rank334.rs` has the step and its lines. No file of the verified crate changes. The
verified ladder had the step before (`Ladder::mono` in `../../src/ladder.rs`), and the driver offered it only for
the transposition (`tr`). The driver finds the map and no more: the verified call checks that the map is a symmetry
of <3,3,4> and that it sends the one representative into the other, and only then does it give the bound.

**The result.** The three values that `../caps` set by hand are now steps of the verified call. With the contract
of `rank334_prove` (see `../caps/README.md`, "What is proved"):

- **A.** IF every class has the bound of Tomar's table without its value for class 690 (`table_v2.tsv`, the column
  `cert_lb`, no value: 0, and `--set 690=0`), THEN R(689) >= 23, R(690) >= 23, R(412) >= 22 and R(706) >= 25.
- **B.** The same IF 605 classes of dimension 2 to 8 have their `cert_lb` and nothing else is known: the table of
  call B has 0 for the 105 other classes. The 605 are class 412 at 21 and the 604 other classes that a row of the
  four IPs names (`rec/set_min.txt`).

No raise of the classes 689, 690 and 706 had a leaf, as in `../caps`.

## The runs

`make.sh` makes the IP files with `../caps/make.sh` (they have the sha256 values of `../caps/rec/sha256.txt`) and
writes the route. `run.sh` runs the driver on it twice, on 4 threads at nice 10: call A with `--set 690=0`, call B
with the smallest table.

| step | the line of both calls | counts |
|---|---|---|
| `mono 689 596` | BOUND class 689 by a containment in class 596 (bound 22 now) | |
| `mono 690 601` | BOUND class 690 by a containment in class 601 (bound 22 now) | |
| `mono 706 691` | BOUND class 706 by a containment in class 691 (bound 24 now) | |
| `raise 689` at L = 22 | RAISED class 689 (bound 23 now) | no job, no node, no leaf |
| `raise 690` at L = 22 | RAISED class 690 (bound 23 now) | no job, no node, no leaf |
| `raise 412` at L = 21 | RAISED class 412 (bound 22 now) | 62 jobs, 61,130 leaves, all refuted; A: 495,207 nodes, 506.2 s; B: 495,220 nodes, 499.4 s |
| `raise 706` at L = 24 | RAISED class 706 (bound 25 now) | one job, 4 nodes, 4 cuts, no failed cut, no leaf |

Both calls end with the line "bounds above the table at the end ...: 412=22,689=23,690=23,706=25" and then "NOT
PROVED: the call returned false" with the exit code 1: the route has no last step (`rec/mono.record`,
`rec/mono_min.record`). The node count of the search of class 412 differs from run to run, because its threads
give jobs back at other moments. Its leaf count does not.

## Gates

- **The new step** (`gate.sh`, record `gate.txt`: 8 checks, all passed):
  - the three containments above;
  - a containment that needs the transposition: the line class 689 lies in no plane of class 601, and its
    transpose does, so class 689 gets the 22 of class 601;
  - a containment that gives nothing new (the point class 707 in the line class 691): the step passes and no bound
    is above the table;
  - three containments that do not hold (a plane class in a line class, a line class in another line class, a point
    of rank two in a line of matrices of rank one): each route stops at the step with the line "no map", and no
    bound is above the table;
  - a step by the transposition keeps its words;
  - a class that is not in the table stops the program before the call.
- **The driver as before** (regression): `../s4/gate.sh` and `../s9/gate_last.sh` passed again with the changed
  driver. Their records `../s4/gate.txt` and `../s9/gate_last.txt` have the date of this day now; the leaf counts are
  those of 2026-12-27. `../route/gate_tr.sh` runs the other driver, `raise_v`, which did not change, and was not run.
- **The build**: `cargo build --release --offline` gives the 4 warnings of `../../oracle/src/lpo.rs` that it gave
  before the change, and none for the two changed files.
- **The verified crate**: no file of `../../src` changed, and after the runs `sh build.sh` gave `1471 verified, 0
  errors` again (`rec/verus.txt`).
- **The programs**: the driver of these runs has the sha256 of `rec/run.txt` and `gate.txt`. Before the change, a
  new build of the unchanged source gave the sha256 of `../caps/rec/run.txt` again, so the driver of `../caps` was
  the program of that source.

## Files

- `gate.sh` and `gate.txt`; `make.sh`, `run.sh`: the scripts, as they ran.
- `rec/`: `route_mono.txt`, `set_min.txt` (the smallest table, c=b for every class), `sha256_mono.txt`,
  `sha256_check.txt` (the IP files against the record of `../caps`), `run.txt`, `mono.record` (call A),
  `mono_min.record` (call B), `verus.txt`. The standard output of each call was the lines of its record.
- Not in the repository: the four IP files, as in `../caps`.

## Not done

- The other driver, `raise_v`, has no such step.
- No run on Linux with the changed driver (`../linux/test.sh`). The run on the AWS machine used the driver before
  this change, and the route of the whole run has no step `mono`.
- The 4 warnings of `../../oracle/src/lpo.rs` are left as they were. With cargo the verified crate gives 217
  warnings of its own, for imports that only its proofs use.
