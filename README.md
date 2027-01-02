# matmul_f2

Tools that find bounds on the rank of matrix multiplication over the
field with two elements, F2, and schemes that reach them, fast, on one
desktop machine. The first target is the tensor of 3x3 matrix
multiplication, written <3,3,3>. Its rank over F2 is 23: Laderman's
scheme [1] has 23 multiplications, and Tomar proved that no scheme has
fewer [2]. This work builds on his proof, his programs and his data.

## Background

The tensor <n,m,p> describes the product of an n x m matrix and an
m x p matrix. Its rank over F2 is the least number of multiplications in
a bilinear algorithm, a scheme, that computes this product over F2. We
call n x m x p the multiplication shape of this product.

- A scheme with r multiplications proves the upper bound r.
- A lower bound needs a proof that no shorter scheme exists. Over F2
  such a proof can be a finite search, but the searches are large.
- The rank does not change when n, m and p are permuted. So <3,3,4>,
  <3,4,3> and <4,3,3> have the same rank, and so do <3,4,4>, <4,3,4>
  and <4,4,3>.

The best bounds over F2 that we know of, as of 1 January 2027:

| Multiplication shape, and its permutations | Lower bound | Upper bound |
|---|---|---|
| <3,3,3> | 23 [2] | 23 [1] |
| <3,3,4> | 28 [13] | 29 [7] |
| <3,4,4> | 32 [6] [13], 31 [5] | 38 [7] |
| <3,3,6> | 34 [11] | 42 [12] |
| <4,4,4> | 39 [6], 35 [5] | 47 [7] |

- For <3,3,3>, the lower bound rose three times in 2026: to 20 (Wang
  [4], an automated proof with a table of 496 classes of subspaces), to
  22 (Rudich and Rousseau [3], who settle 359 of the 496 classes
  exactly) and to 23 (Tomar [2], who builds on their table). The proofs
  of [2] and [3] are checked in Lean.
- Tomar's proof [2] is a computer search whose certificates are checked
  in Lean. His programs, data and proofs are in two repositories,
  [rank333-f2](https://github.com/tejasvi/rank333-f2) and
  [rank333-f2-kernel](https://github.com/tejasvi/rank333-f2-kernel). His
  paper reports 478,076 vCPU-hours on 139 rented machines for the proof
  with compiled checks, and his run records give 20.95 hours. That
  figure covers the searches, their certificates and the checks.
- Tomar [5] proved 27 for <3,3,4> with two searches of half an hour each
  on 180 vCPUs, and from it 31 for <3,4,4> and 35 for <4,4,4>. Wu and
  Peng [6] raised the last two to 32 and 39 by a counting argument that
  uses his table of 710 classes for <3,3,4>.
- Sun [13] raised the 27 for <3,3,4> to 28, by another counting argument
  that needs no large search. It takes the 23 and class bounds for
  <3,3,3> from Tomar's Lean proof. On paper, the 28 gives 32 for <3,4,4>
  and 36 for <4,4,4>.
- Tomar's bounds and Sun's 28 are checked in Lean 4. Wu and Peng's
  argument is a proof on paper, and Python and C++ programs check its
  finite steps; no proof assistant checks it. Where a lower bound has
  two entries in the table, the second is the best bound checked in
  Lean.
- The upper bounds 29 and 38 come from schemes with integer
  coefficients, which also hold over F2. The 47 for <4,4,4> is a scheme
  over F2. Fawzi et al. [7] list all three.
- Yang [8] and Tsyganov, Parkina, Samsonov and Rakhuba [9] prove lower
  bounds for <n,2,m> and <3,2,m> over every field.
- For <3,3,6>, the lower bound 34 is Bläser's bound
  R(<n,m,n>) >= 2mn + 2n - m - 2 for m >= n >= 3, over every field [11],
  as Wang [4] quotes it, taken for <3,6,3>. We know of no bound for this
  multiplication shape that is specific to F2. The upper bound 42 is a
  scheme with integer coefficients by Kauers and Moosbauer [12].
  Smirnov's scheme with 40 terms needs the coefficient 1/2, so it does
  not hold over F2 [12].

## Aim

To build tools that find rank bounds and schemes over F2 fast, on one
desktop machine: an Apple M4 Pro with 10 performance cores, 4 efficiency
cores and a GPU.

1. The first milestone is to run the searches of Tomar's proof of 23
   again with about 500 CPU-hours, about a thousandth of the compute of
   his published run. That run also wrote certificates and checked them
   in Lean, which these programs do not do yet (see "What this is not").
2. The next targets are three multiplication shapes in the table above
   whose rank is not known: <3,3,4> (28 or 29), <3,4,4> (32 to 38) and
   <4,4,4> (39 to 47), for lower bounds and for shorter schemes.

The programs here use Tomar's mathematics, his tables and his exact
counts, which serve as their gates. They would not exist without his
work.

## Toward other multiplication shapes

- Rudich and Rousseau's table [3]: the class searches here could rebuild
  its 496 bounds from the bottom up, gated on their 359 exact values.
  That would give the bound 22 for <3,3,3> with these programs.
- <3,3,4> and its permutations: the first factors are the same 511
  nonzero 3 x 3 matrices as for <3,3,3>. Tomar's table of 710 classes
  for <3,3,4> [5] takes the place of the table of 496 classes. The
  completion search needs the other two factors in dimension 12 instead
  of 9. The folder [matmul/r334](matmul/r334/README.md) has programs for
  this multiplication shape and the records of their runs.
- <4,4,4>: the first factors are the 65,535 nonzero 4 x 4 matrices.
  These programs do not reach that size as they are.
- Schemes: most searches here only refute. `matmul/r334/exp/flipub.rs`
  searches for schemes by flips and reductions [10], for quotients of
  <3,3,4>.

## What is here

A second set of search programs for the searches of Tomar's proof, written
from the definitions in his paper, and the records of their runs. Each
program is gated on exact counts from his proof.

| Part of his proof | Program here | Result so far |
|---|---|---|
| Search at rank 22, cases I and I' | `admis` with `ckern` inside | his 3,580 and 146,319 admissible sets, every one refuted; 0.3 CPU-hours |
| Search at rank 22, case II, with the line cap | `admis` | his 75,177,701 admissible sets, 54 CPU-hours |
| Search at rank 22, case II, without the line cap | `admis` with `ckern` inside | 470,028,396 final sets, every one refuted, his 75,177,701 among them; 289.3 CPU-hours |
| The same search with its rank-one phase on the GPU | `admis --gpu` (Metal) | the job log of the run above, line for line, on all 5,406 jobs; 56.25 CPU-hours and 5.05 GPU-hours, 7.3 hours on the machine instead of 21.1 |
| The point (his Theorem 3.1) | `ipenum` with `ckern` inside | his 7,409,768 coset profiles, every one refuted; 4.75 CPU-hours |
| Completion search at the leaves | `ckern` | his search tree, node for node, 7 to 12 times faster |
| Class raises, 21 large classes | `ipenum` with `ckern` inside | his 6,180,960,325 leaves, class by class, every one refuted; 152.6 CPU-hours, 16 hours on the machine |
| Class raises, 66 small classes | `decode_lean_ip.py`, then `ipenum` with `ckern` inside | his 16,528,928 leaves, as three sums by dimension, every one refuted; 3.6 CPU-hours |

Each part of the route has run once in full without the GPU: cases I
and I', case II without the line cap, the point, and the 87 other class
raises. Then case II ran again with the GPU.

## Cost so far

The runs used 14 threads on the M4 Pro, except the 66 small classes,
which used 4. CPU-hours are user plus system time from `/usr/bin/time`.
GPU-hours are the time on the GPU that `admis` measures. The records are
in the `runs/` folders of `admis/`, `point/` and `classes/` under
`matmul/r22/tomar_port_2026-12-08/`.

| Part of the route | CPU-hours | GPU-hours | CPU + GPU hours | Elapsed | Ran (2026) |
|---|---|---|---|---|---|
| Search at rank 22, case II, without the line cap | 289.3 | 0 | 289.3 | 21 h 07 min | 12-09 23:56 to 12-10 21:03 |
| Search at rank 22, cases I and I' | 0.29 | 0 | 0.29 | 6.5 min | 12-11 13:39 to 13:45 |
| The point | 4.75 | 0 | 4.75 | 27.5 min | 12-10 21:05 to 21:32 |
| Class raises, 21 large classes | 152.6 | 0 | 152.6 | 16 h 07 min | 12-10 21:32 to 12-11 13:39 |
| Class raises, 66 small classes | 3.61 | 0 | 3.61 | 1 h 29 min | 12-10 20:24 to 21:53 |
| **The route without the GPU** | **450.6** | **0** | **450.6** | **37 h 49 min** | 12-09 23:56 to 12-11 13:45 |
| Search at rank 22, case II, with the GPU | 56.25 | 5.05 | 61.3 | 7 h 18 min | 12-11 13:45 to 21:03 |
| **The route with case II on the GPU** | **217.5** | **5.05** | **222.6** | **about 24 h** | not run as one sequence |

- The elapsed time of the route without the GPU is measured from the
  first start to the last end. The small classes ran beside case II,
  the point and the large classes, so they add no elapsed time.
- The elapsed time of the route with the GPU is the sum of its parts:
  7 h 18 min, 6.5 min, 27.5 min and 16 h 07 min.
- With the GPU, case II took 2.9 times less elapsed time and 5.1 times
  less CPU time. In the second half of that run the CPU was almost idle,
  so the class raises can run beside it.
- The 450.6 CPU-hours include about 2.7 CPU-hours for a run of job 639
  of class 487 that was stopped and then run again in parts.
- The route uses the search of case II without the line cap. The search
  with the line cap (54 CPU-hours) is not part of it.

### Compared with Tomar's numbers

Tomar's published run used 478,076 vCPU-hours of rented capacity: 139
cloud machines over 20.95 hours [2]. It paid for the searches, their
certificates and the compiled check in Lean, and its records give no
split by phase. To compare the searches alone, his programs were built
and timed on this machine (`matmul/r22/tomar_port_2026-12-08/README.md`
and `enum/README.md` there). Their cost by phase is estimated from
samples:

| Part of the route | His programs as written, on this machine (CPU-hours, estimated) | These programs (CPU-hours, measured) |
|---|---|---|
| Search at rank 22, case II | 7,500 to 9,400, with the line cap | 289.3 without the line cap; with the GPU 56.25, plus 5.05 GPU-hours |
| Search at rank 22, cases I and I' | a few (case I alone: 0.18) | 0.29 |
| The point | 400 to 2,700 | 4.75 |
| Class raises, 21 large classes | 590 to 780 | 152.6 |
| Class raises, 66 small classes | not estimated | 3.61 |
| Line cap (his compiled proof) or plane caps (his kernel proof) | 14,500 to 26,000, or 1,400 to 2,000 | not needed |
| **All** | **10,000 to 15,000 (kernel proof) or 23,000 to 39,000 (compiled proof)** | **450.6; with the GPU 217.5, plus 5.05 GPU-hours** |

- His programs build here only with plain-loop stand-ins for AVX-512
  instructions, so they run slower here than on the machines they were
  written for. In the point, they ran 2.5 times slower than on his
  AVX-512 machine.
- The estimates are for his searches without certificates. His programs
  also write certificates; these programs do not.
- These programs use his mathematics, his tables and his counts. They
  gain from the order of their searches, from a search without the line
  cap, and from a faster completion search that walks his search tree
  node for node.
- His run took 20.95 hours on 139 machines. This route took 37 h 49 min
  on one machine without the GPU, and its parts add up to about 24 hours
  with the GPU.

## What this is not

It is not a proof.

- The programs write no certificates, and there is no checker. Tomar's
  proof records a reason for every discarded branch and checks all of
  them in Lean.
- The evidence that the programs are right is that their counts equal
  his, and that the completion kernel gives his node count on every
  sampled instance.
- In the run without the line cap, his count covers only the sets that
  respect the line cap, 16% of the final sets.
- The mathematics of his paper and the table of Rudich and Rousseau are
  taken as given. That includes his Corollary 4.6 on the ranks of the
  first factors, which the search of case II uses as his search does
  (`admis --typecut`). The corollary rests on a computation of his
  (Proposition 4.5) that these programs do not repeat.

## Layout

The paths are those of the `logic` repository, from which this work was
copied.

- `doc/matmul_plan.md`: the working notes, newest entry first. They are
  dense and are written during the work.
- `matmul/r22/tomar_port_2026-12-08/`: all programs and run records.
  - `README.md`, `shim/`, `flagsI.txt`, `flagsII.txt`, `runs/`: his search
    at rank 22 and his completion search, built and measured on an arm64
    Mac.
  - `enum/`: his enumeration program built here, and its measurements on
    the plane caps, the line classes and the point.
  - `leafreasons/`: his completion search in Rust, with a record of what
    each refutation uses.
  - `admis/`: the second search for the admissible sets.
  - `point/`: `ipenum`, the same search for coset profiles, and the
    point.
  - `kernel/`: `ckern`, the completion kernel.
  - `classes/`: the class raises.

Each directory has a README with the method, the gates and the numbers.
The scripts under `runs/` are records of what was run. They hold the
paths of the machine they ran on.

## Build

The Rust programs are single files without dependencies:

    rustc --edition 2021 -O -C target-cpu=native admis.rs -o admis
    rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o ipenum
    rustc --edition 2021 -O -C target-cpu=native ckern.rs -o ckern
    rustc -O -C target-cpu=native leafreasons.rs -o leafreasons

`admis.rs` and the `ipenum.rs` of `classes/` include `ckern_lib.rs` from
their own directory.

## Inputs

The programs read Tomar's tables and instance files. Clone his two
repositories and unpack what the READMEs name: the capacity rows of
`rank333-f2/data/tables` and the instance files of
`rank333-f2-kernel/inputs/e1g`. The run scripts unpack them on first use.

The 66 small classes have no instance files. `classes/decode_lean_ip.py`
writes them from the Lean constants of `rank333-f2`. It also reads 75
tables of his data archive, `rank333-f2-v1.0-data-lean.tar.zst` (1.08 GB,
Zenodo record 23236154): the rows and the group of the 9 small plane
classes, and a second copy of the rows of the other 57 classes, which it
compares with the Lean constants.

## License and provenance

Apache License 2.0, see `LICENSE`. `NOTICE` lists what is derived from
Tomar's repositories, which carry the same license.

The first commit is a copy from the `logic` repository at its commit
865f0aa6 of 2026-12-09. The earlier history of this work is there.

## References

1. J. D. Laderman. "A noncommutative algorithm for multiplying 3x3
   matrices using 23 multiplications." Bulletin of the American
   Mathematical Society 82(1):126-128, 1976.
   [doi:10.1090/S0002-9904-1976-13988-2](https://doi.org/10.1090/S0002-9904-1976-13988-2)
2. T. S. Tomar. "The rank of 3x3 matrix multiplication over F2 is 23."
   2026. [arXiv:2610.11823](https://arxiv.org/abs/2610.11823). Programs,
   data and Lean proofs: [rank333-f2](https://github.com/tejasvi/rank333-f2),
   [rank333-f2-kernel](https://github.com/tejasvi/rank333-f2-kernel) and
   [doi:10.5281/zenodo.23236154](https://doi.org/10.5281/zenodo.23236154).
3. I. Rudich and L.-M. Rousseau. "Lower Bound of 22 for 3x3 Matrix
   Multiplication over the Integers." 2026.
   [arXiv:2610.01639](https://arxiv.org/abs/2610.01639)
4. C. Wang. "Automated Lower Bounds for Bilinear Complexity over Finite
   Fields." 2026. [arXiv:2603.07280](https://arxiv.org/abs/2603.07280)
5. T. S. Tomar. "The rank of 4x4 matrix multiplication over F2 is at
   least 35." 2026.
   [hexagonmath.org/2611.00372v2](https://hexagonmath.org/2611.00372v2)
6. P. Wu and Q. Peng. "Lower bounds of 32 and 39 for binary matrix
   multiplication." 2026.
   [hexagonmath.org/2612.00461v1](https://hexagonmath.org/2612.00461v1)
7. A. Fawzi, M. Balog, A. Huang et al. "Discovering faster matrix
   multiplication algorithms with reinforcement learning." Nature
   610:47-53, 2022.
   [doi:10.1038/s41586-022-05172-4](https://doi.org/10.1038/s41586-022-05172-4)
8. J. Yang. "New lower bounds on tensor rank of (n,2,m) matrix
   multiplication with GPT-6." 2026.
   [arXiv:2609.14393](https://arxiv.org/abs/2609.14393)
9. A. Tsyganov, U. Parkina, S. Samsonov and M. Rakhuba. "A lower bound
   for <3,2,m> matrix multiplication." 2026.
   [arXiv:2609.22054](https://arxiv.org/abs/2609.22054)
10. M. Kauers and J. Moosbauer. "Flip Graphs for Matrix Multiplication."
    2022. [arXiv:2212.01175](https://arxiv.org/abs/2212.01175)
11. M. Bläser. "On the complexity of the multiplication of matrices of
    small formats." Journal of Complexity 19(1):43-60, 2003.
    [doi:10.1016/S0885-064X(02)00007-9](https://doi.org/10.1016/S0885-064X%2802%2900007-9)
12. M. Kauers and J. Moosbauer. "Some New Non-Commutative Matrix
    Multiplication Algorithms of Size (n,m,6)." 2023.
    [arXiv:2306.00882](https://arxiv.org/abs/2306.00882)
13. W. Sun. "A lower bound of 28 for binary 3x3 by 3x4 matrix
    multiplication." Manuscript and Lean 4 proof, 3 December 2026.
    [github.com/Lotus-in-Igne/rank334-f2](https://github.com/Lotus-in-Igne/rank334-f2)
