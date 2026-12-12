# admis --gpu: the gates (2026-12-10 night)

Each run is the search of case II without the line cap, with the root test
and the completion search on every set, as `../nocap_full/run.sh`, on some
of its 5,406 jobs.  `../gpu_gate.sh` compares every line of the job log with
the line of the same job in `../nocap_full/nocap_full.jobs`: all fields but
the seconds must be equal (nodes, sets, sets that pass the root test, final
sets, their check value, the final sets that respect the 441 line rows and
their check value, and the completions: refuted, satisfiable, over the
limit, nodes), and every job must have its line, once.

During every run the CPU also ran a 14-thread job (the class raises); the
runs used 1 to 3 CPU threads (`ADMIS_THREADS`).  Times are not those of an
idle machine.

| run | jobs | binary | options | result |
|---|---|---|---|---|
| j4 | 4 | 1 | --gpu | equal |
| j105 | 105 | 1 | --gpu | equal |
| j515 | 515 | 1 | --gpu | equal |
| r500 | 500-531 | 1 | --gpu | 32 of 32 equal |
| r500s | 500-531 | 1 | --gpu --gpu-steal | 32 of 32 equal (72 subproblems searched on the CPU) |
| cpu515 | 515 | 2 | no --gpu | equal: the CPU path is unchanged |
| r500t | 500-531 | 4 | --gpu | 32 of 32 equal |
| s15 | 15 sampled jobs | 4 | --gpu | 15 of 15 equal |
| fail | 500-503 | 4 | --gpu --gpu-arena-mb 1 | 3 jobs fail on the GPU and get no line, 1 job equal, the run goes on: as designed |

The 15 sampled jobs: 4, 105, 515, and per part of the frontier three random
jobs of 5e6 to 4e7 nodes and one of more than 1e8: 25, 84, 86, 35 (jobs
0-99), 208, 235, 464, 293 (100-499), 989, 1855, 2014, 1325 (500-5405).
Together 2,149,562,230 nodes, 66,324,161 sets, 12,468,142 final sets.

Binaries (built from `../../admis.rs`, `../../gpu_lib.rs`, `../../ckern_lib.rs`
at the time):

1. the first version: arena 8 GB, a dispatch sized for children with twice
   the rows of their parents, a batch up to half a level's region;
2. as 1 with a 12 GB arena, children sized at the rows of their parents, a
   batch up to a quarter of a region, the GPU thread in the scheduling
   class of user-interactive work;
3. as 2 with `--jobs`;
4. as 3 with a failed GPU batch failing its jobs only.  The source in this
   repository builds binary 4 byte for byte.

## Times

| run | full run without the GPU (thread-s) | CPU threads | wall | CPU (user + system) | GPU busy | GPU dispatches |
|---|---|---|---|---|---|---|
| r500 | 10,164 | 3 | 588 s | 1,330 s | 223 s | 103,350 |
| r500s | 10,164 | 3 | 628 s | 1,508 s | 298 s | 101,611 |
| r500t | 10,164 | 3 | 575 s | 1,338 s | 197 s | 17,736 |
| s15 | 14,638 | 3 | 1,973 s | 4,825 s | 214 s | 20,349 |

The wall times include about 20 s for the top of the tree.  With three CPU
threads the work at the sets (root test and completion search, about 70 us a
set on the loaded machine) is what the runs wait for; the GPU searched the
2.15e9 nodes of s15 in 214 s, about 100 ns a node.
