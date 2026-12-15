# Job 639 of class 487, run again in 6,050 parts (2026-12-11)

The class run of 487 (`../c487.jobs`, split 5, 14 threads) started at
09:28:51.  By 13:05 it had finished 54,906 of its 54,907 jobs.  The last
job, 639, ran alone on one thread from about 10:30, and 13 cores were
idle.  Its share of the class is 138,077,035 solutions: his number of
leaves of class 487 (2,458,846,611) minus the solutions of the other
54,906 jobs (2,320,769,576).  At the speed of the jobs around it, 110 to
165 microseconds a solution, it needed 2 to 4 more hours.

## The parts

`ipenum_dump.rs` is a copy of `../../../ipenum.rs` with three options:
`--dump-job J --dump-depth D --dump-out FILE`.  It rebuilds job J of the
split, searches below it to depth D only, and writes the nodes of depth D
as a prefix file of `--prefixes` ("k vectors elements").  It also prints
the nodes of the levels above D.  Job 639 has 1, 10, 58 and 716 nodes at
depths 5 to 8, 785 in all, and 6,050 nodes at depth 9 (`dump.txt`,
`j639_d9.txt`).

`run.sh` gives the 6,050 prefixes to the binary of the class run
(`../ipenum_bin`), with the options of the class run: the same order,
`--complete --E 84,10 --maxnodes 1000000`, 13 threads.  Every count of
job 639 is then a sum over the parts.  The node count also adds the 785
nodes above depth 9, because each part counts only its own root and the
nodes below it.  The check value of a job is the wrapping sum of the
values of its leaves, so the check value of job 639 is the wrapping sum
over the parts.

The order is the file that `../order_487.chosen` names.  That record
holds the path on the machine of the class run.  Since 2026-12-15,
`run.sh` takes the part of that path after the folder of this port.  So
it works from any copy of the repository, and
`verus_ckern/runs/any_copy` has the test.

## The check on finished jobs (`check_on_finished_jobs.txt`)

Jobs 637, 636, 649 and 642 of the class run were cut the same way at
depths 7 and 8, and 636 and 649 also at depth 9.  The prefixes were run
with the binary of the class run.  In all ten cases, the sums of the parts
equal the line of the job in `../c487.jobs` in seven counts: nodes,
solutions, check value, refuted, satisfiable, over the node limit, and
completion nodes.  All prefixes are nodes of the search.

## The splice (`splice.sh`)

`splice.sh` checks that the run in parts ended, that every part has one
finished line, and that the solutions of the parts and of the other
54,906 jobs add up to his number.  It also checks that every solution is
refuted or over the limit, and that none is satisfiable.  With `apply`, it
then does three things:

1. It appends the over-the-limit solutions of the parts to `../c487.hard`.
2. It appends one line for job 639 to `../c487.jobs`.  The line holds the
   sums, and a 12th field `parts:j639/c487_j639.jobs` names its source.
   The readers of the job log read the first 11 fields only.
3. It stops the class run's own job 639, PID 34376.

`run_classes.sh` then goes on as after any end of ipenum.  The kernel
gets `../c487.hard`, and the result line of class 487 comes from
`../c487.jobs`.
