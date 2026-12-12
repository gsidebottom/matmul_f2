# The rank-one phase of the rank-22 search on the GPU: a prototype (2026-12-10)

Greg asked on 2026-12-10 whether part of the route can run on the GPU, and
then: "Yes, prototype it."  This directory holds the prototype.  It runs
the part of ../admis/admis.rs that holds almost all of its nodes, the
rank-one phase, on the GPU of the Apple M4 Pro with Metal.  It gives the
nodes, the sets and the check value of the sets of admis, subproblem by
subproblem.  Then Greg: "Integrate the GPU search into admis."  The kernel
`gpu5` is now part of admis: `admis search --gpu` (../admis/gpu_lib.rs,
../admis/README.md, section "On the GPU").

## What runs on the GPU

admis takes the matrices of rank three, then those of rank two, then those
of rank one.  The rank-one phase begins at the first matrix of rank one
(`dfs_tail` in admis.rs).  There all candidates are bits of one 64-bit
word, a row of the family is a 64-bit mask with what is left of its
capacity, and a node costs a pass over the rows that can still bind.  In
the three jobs measured first, all but a few hundred of the 12 million
nodes of each job are in this phase.

A **subproblem** is a node of the rank-one phase whose list of live group
elements has at most 64 elements: the elements that can still make a
completion non-canonical.  The list can only get shorter along a path, so
everything below such a node is a subproblem of its own.  It holds:

- the number of matrices still to choose, and the candidates (a word);
- the rows that can still bind, each with what is left of its capacity;
- the rank-one matrices chosen above it, and the live group elements as
  permutations of the 64 bits of the word;
- the matrices of rank three and two of the set, for the check value.

A set below the subproblem is canonical when no live permutation maps its
rank-one part to a smaller one.  admis tests this step by step with first
differences; the GPU tests every child against every permutation from
scratch.  The two tests reject the same children (the gate below checks
it).

## The programs

- `make_probe.py` writes `admis_probe.rs`: admis.rs with a probe that
  changes no decision of the search.  With `--dump FILE` it writes every
  subproblem with the nodes, the sets and the check value that admis counts
  below it (the record format is in the head of make_probe.py).  The
  probe also counts the share of the rank-one phase below subproblems.
- `tailgpu.rs` reads such a file and searches every subproblem again:
  - `cpu`: the recursion of admis's `dfs_tail` (the reference);
  - `gpu5`: the GPU version of this prototype (below);
  - `gpu`, `gpu2`, `gpu4`: earlier GPU versions, kept for comparison;
  - `stream`: how fast the GPU reads rows; `selftest`.

  Every mode compares its counts with the records, subproblem by
  subproblem, and exits with an error when one differs.

Build (macOS):

    python3 make_probe.py
    rustc --edition 2021 -O -C target-cpu=native admis_probe.rs -o admis_probe
    rustc --edition 2021 -O -C target-cpu=native tailgpu.rs -o tailgpu

The Metal calls go through the Objective-C runtime, as `sim_gpu.rs` of the
and_i_try repository does; no crate is needed.  The kernels are compiled
when a run starts.

## The GPU version (`gpu5`)

One SIMD group (32 GPU threads) for each node.  The 32 lanes go over the
node's rows, 32 consecutive rows at a time, so that every read is
coalesced and every row is read once for all the children of the node.
Lane l keeps what belongs to the candidates l and l + 32.  For each block
of 32 rows the group loops over the children still alive and reduces over
the lanes.  A node takes four passes over its rows:

1. what each candidate forbids (the rows with one place left);
2. the look-ahead of admis, ended when every child is dead;
3. the two-row bound (`--dual2`), for the children where it can decide;
4. the rows of each child that survives, written in place by a prefix sum
   over the lanes.

A node that needs one or two more matrices reads its rows once and counts
its sets and their check value.

The host keeps the nodes by level, the number of matrices still to choose.
Every child gets its own list of rows in a region of a row arena for its
level, and the lists of a batch are released as soon as the batch is
searched.  The deepest level with a full batch goes first.

## Gates

For every subproblem, the nodes, the number of sets and the check value of
the sets (admis's FNV-1a sum over the 22 matrices of each set) must equal
the record that admis wrote.

- The 15 jobs of `runs/probe3/dump_sample.sh` (jobs 4, 105, 515 and, per
  part of the frontier, three random jobs of 5e6 to 4e7 nodes and one of
  more than 1e8; a big job's dump holds the subproblems it finished in 300
  s): 3,387 subproblems, 367,264,967 nodes, 7,212,565 sets.  `gpu5` gives
  every record exactly, check values included (`tailgpu gpu5` on the 15
  dumps together).  In all 15 jobs every node of the rank-one phase lies
  below a subproblem (`runs/probe3/*.log`, the probe's line).
- Inside admis, against the job log of the run without the line cap: see
  ../admis/runs/gpu_2026-12-11/ (50 jobs, every line equal).

## Development, measured on jobs 4, 105 and 515

The CPU was busy with a 14-thread job during all of these runs.  CPU means
the reference `cpu` on one thread, which runs as fast a node as admis.  The
numbers come from the builds of tailgpu.rs of that evening, each run once;
the source here has every version.

| version | what it does | job 4 | job 105 | job 515 |
|---|---|---|---|---|
| cpu, one thread | the recursion of admis | 18.3 s | 28.5 s | 53.5 s |
| gpu | a thread a node, reading the rows of the subproblem | 41.3 s | | |
| gpu2 | a thread a node, a list of rows for every node, one arena of 16 GB | 2.7 s | 4.4 s | 14.1 s |
| gpu4 | two kernels a level: a thread a node, then a thread a child; a region of an 8 GB arena for each level | 1.50 s | 2.19 s | 4.37 s |
| gpu5 | a SIMD group a node, the lanes over the rows | 0.94 s | 1.15 s | 1.93 s |

(Wall time of the whole run of the program on the subproblems of the job.)

What decided the speed:

- Reading the rows is the cost.  Version gpu read the whole row list of a
  subproblem at every node: 3,400 ns a node, slower than one CPU thread.
- With a list for every node (gpu2), the arena filled up when the lists
  of a level were long, and the batches became small.  A region for each
  level, released as soon as its batch is done (gpu4), fixed that.
- gpu4 read the list of a node once for each child: 13e9 rows for job 4
  at 140 GB/s.  The `stream` test reads rows at 200 to 220 GB/s with a
  million threads, and at 34 GB/s with a thousand.
- gpu5 reads each list once for each pass, coalesced: 7.2e9 rows for job
  4.  On these three jobs it spends 0.58, 0.74 and 1.50 s on the GPU; the
  rest of the wall time is the host waiting between rounds.

On the 15 dumps together (3,387 subproblems, 367 million nodes), `gpu5`
takes 59 to 65 s of GPU time, 160 ns a node; a larger arena (12 GB against
4 GB) cut the dispatches from 24,637 to 8,399 and the wall time from 82 to
67 s.  Reading the rows is no longer the limit there (70 GB/s, against
200 GB/s in the `stream` test).

## How much of the rank-22 stage this phase is

`runs/split/summary.txt`: the search alone against the search with the
root test and the completion search on every set, one thread, jobs 4, 105
and 515.  The leaf work (root test and completions) is 65%, 27% and 5% of
the time of these jobs.  Weighted by the thread-hours of the three parts of
the frontier in the run without the line cap, the search is about 80% of
the stage (about 235 of its 289 CPU-hours) and the leaf work about 20%.

## Not done

- The comparison against all 14 cores of the CPU on an idle machine.
- Certificates: as for the rest of the route, none are written.
