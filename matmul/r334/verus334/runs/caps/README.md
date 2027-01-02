# Three raises without a leaf, by the caps of the class table (2027-01-01)

The paper session asked for them for its analysis of <3,4,4> over F2 (`matmul/r344`, in the repository since commit
e76365f of this day). Its question to Greg: "Want me to ask the analysis session to build the exact certificate, and the Verus session
to run the three raises in the verified program?" Greg: "Yes".

**Result.** The verified driver `rank334` raised class 689 and class 690 from 22 to 23, and class 706 from 24 to
25. No one of these three raises had a leaf. A fourth raise, class 412 from 21 to 22, is a raise of step A of the
route (`../route/make_route.sh`) that the raise of class 706 needs: 61,130 leaves, none with a completion.

The crate is the source of commit 49e9f84, the code of the run on the AWS machine. No file of it changed.
After the runs, `sh build.sh` on this source gave `1471 verified, 0 errors` (Verus 0.2026.11.22.1ce6a59 with
`--no-cheating`, `rec/verus.txt`), the count of that commit.

## What is proved

A run is one call of `rank334_prove` (`../../src/main_theorem.rs`). Its contract has the line
`tomar_premise(bases@, bounds@) ==> tomar_premise(bases@, res.1@)`: IF every class has the bound of the table that
the call takes, THEN every class has the bound of the table that the call returns. A class with the subspace S
*has the bound l* (`lb_ok` in `../../src/quot.rs`, Tomar's R(S) >= l) when every decomposition of <3,3,4> modulo S
whose first factors are outside S, with nonzero second and third factors, has l terms at least.

The driver is not verified. It reads the files, finds the witnesses and prints the lines. The verified call checks
every row of every IP against the bounds of its ladder, and it checks every bound that the LP oracle gives.

The table of the run is Tomar's `table_v2.tsv`, the column `cert_lb` (no value: 0), with three values changed by
`--set 689=22,690=22,706=24`:

| class | basis | `cert_lb` | in the run | why this value |
|---|---|---|---|---|
| 689 | 1,2 | no value | 22 | the line lies in a plane of class 596, which has 22 |
| 690 | 1,8 | 23 | 22 | the paper session: the 23 is from Tomar's search and is not in his Lean table; the line lies in a plane of class 601, which has 22 |
| 706 | 1 | no value | 24 | the point lies in a line of class 691, which has 24 |

A subspace of S' has the bound of S' at least. So the three values follow from the table. In this run that step is
on paper: `--set` makes the three values premises (see "Not done").

The call returned `412=22,689=23,690=23,706=25` above its table (`rec/rank334.record`, the line "bounds above the
table at the end"). So: **IF every class has the bound of the changed table, THEN R(689) >= 23, R(690) >= 23,
R(412) >= 22 and R(706) >= 25.** The driver's last line is "NOT PROVED: the call returned false", with the exit
code 1: the route has no last step, so the call does not reach the statement about <3,3,4> itself.

## The steps

`make.sh` writes the IP files with `mkipS9` of Tomar's archive and `--raise` for every class: the bound that the
ladder of the verified call has when it takes that step. `run.sh` runs the driver on 4 threads at nice 10.

| step | class | L | IP: labels, rows | model: elements, rows | jobs | nodes | leaves | completion nodes | time |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 689 | 22 | 127, 29,211 | 37, 2,948 | 0 | 0 | 0 | 0 | 0.3 s |
| 1 | 690 | 22 | 127, 29,211 | 37, 2,948 | 0 | 0 | 0 | 0 | 0.3 s |
| 2 | 412 | 21 | 31, 373 | 68, 341 | 62 | 495,258 | 61,130 | 299,530,557 | 488.3 s |
| 3 | 706 | 24 | 255, 417,198 | 42, 11,847 | 1 | 4 | 0 | 0 | 2.1 s |

- **Classes 689 and 690: no job.** The verified split of the search (`split_jobs` in `../../src/ip_run.rs`) returns
  the jobs with the contract that every feasible canonical solution of the model lies in a job. It returned no job.
- **Class 706: one job, 4 nodes, no leaf.** The LP oracle cut each of the 4 nodes, and the verified code checked
  each cut (cuts 4, failed cuts 0). The paper session expected a search that branches: the linear relaxation at the
  root is above 24.
- **Class 412: 61,130 leaves, all refuted.** 6 leaves went over the node limit of the first search (2,000,000) and
  the second pass refuted them: 250,721,149 and 48,809,408 completion nodes.

## The table that each result is conditional on

The premise of the run is the whole changed table. `used.sh` lists the classes that the rows of each IP name
(`rec/used.txt`). `min.sh` then ran each raise again in a call of its own, with the bound 0 for every class that
its IP does not name. A class with the bound 0 is no premise. Every call gave the result of the run again, with
the same counts of jobs, leaves and completion nodes (`rec/min.txt`; the search of class 412 had 495,298 nodes,
not 495,258: its threads give jobs back at other moments):

| call | result | its premise: the class itself and the classes that the rows of its IP name |
|---|---|---|
| 1 | R(689) >= 23 | R(689) >= 22, and 197 classes of dimension 3 to 8 at their `cert_lb`. Of dimension 3: 595=21, 596=22, 597=21, 598=22, 599=22, 600=22 |
| 2 | R(690) >= 23 | R(690) >= 22, and 197 classes of dimension 3 to 8 at their `cert_lb`. Of dimension 3: 595=21, 601=22, 603=22, 604=22, 605=21, 606=22 |
| 3 | R(412) >= 22 | R(412) >= 21, its `cert_lb`, and 51 classes of dimension 5 to 8 at their `cert_lb` |
| 4 | R(706) >= 25 | R(706) >= 24, the results of the calls 1 to 3, and 604 other classes of dimension 2 to 8 at their `cert_lb`. Of dimension 2: 691=24, 692=23, 693=24, 694=24, 695=24, 696=24 |

The premises of the calls 1 to 3 lie inside the premise of call 4. Together: IF R(689) >= 22, R(690) >= 22,
R(706) >= 24, and 605 classes of dimension 2 to 8 have their `cert_lb` (class 412 at 21 and 604 others), THEN
R(689) >= 23, R(690) >= 23, R(412) >= 22 and R(706) >= 25. These are 608 of the 710 classes. The 102 other classes
are used by no call: class 709, the point classes 707 and 708, the line classes 697 to 705, 37 plane classes, 41
classes of dimension 4, 10 of dimension 5, one of dimension 6, and class 0.

So no result uses the point classes 707 and 708, class 709, the value 23 that `cert_lb` has for class 690, or a
bound that our route raised, but 412 = 22. The plane classes 594 and 602 and class 0 have no bound in the table, and
the IPs give them none: their rows have the cap L.

## Cross-checks

- The numbers of the paper session: 34 labels with a positive cap in the IP of class 689 and in the IP of class 690
  (33 with the cap 1, and one with the cap 22 in a plane without a bound), and 42 in the IP of class 706. The
  classes of dimension 3 in the rows of the two line classes are the ones it names, at its bounds.
- The IP of class 412 equals the IP `a_c412_L21.txt` of `../route/make_route.sh` byte for byte, and the leaf count
  61,130 is the count of the unverified route for this class (`../../../runs/sub619/s412_L21/result.txt`).
- `cargo build --release --offline` in `../../oracle` compiled nothing: the driver is built from the sources as
  they are. `rec/run.txt` has its sha256 and the sha256 of `table_v2.tsv`.
- `used.sh` made every IP again and compared it with the IP that ran: equal.

## Files

- `make.sh`, `run.sh`, `used.sh`, `min.sh`: the scripts, as they ran.
- `rec/`: `route.txt`, `table.txt` (the changed table, a class a line), `raise_<step>.txt` (the `--raise` list of
  each IP), `make.log`, `sha256.txt` (of the route, the tables and the four IP files), `run.txt`, `rank334.record`
  (the driver's lines; its standard output was the same lines), `used.txt`, `verus.txt`, and of `min.sh`:
  `set_min_<step>.txt` (the table of each call), `route_min_<step>.txt`, `min_<step>.record`, `min.txt`.
- Not in the repository: the four IP files (1.6 MB for each line class, 30.8 MB for class 706, 9 kB for class
  412). `make.sh` writes them again from Tomar's archive, and `rec/sha256.txt` names them.

## Not done

- The three changed values of the table are premises, not steps. The verified ladder has a step for a containment
  (`Ladder::mono` in `../../src/ladder.rs`: a symmetry maps the representative of class c into the representative
  of class c2, so class c gets the bound of c2). The driver offers it only for the transposition (`tr`). A route
  step for a containment needs a change of the driver alone, which is not verified code. It was not made: the
  paper session asked for no change of the program without a word first. Made later on this day, on Greg's word:
  `../mono` has the step, its gate, and these raises with the three values as steps.
- No comparison with the record of the run on the AWS machine, which raised class 412 too: that record is not on
  the Mac.
- No run on Linux. The leaf counts do not depend on the machine.
