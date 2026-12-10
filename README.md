# matmul_f2

Matrix multiplication over the field with two elements, F2. The work
here is about one number: the rank of the tensor of 3x3 matrix
multiplication over F2, written <3,3,3>.

## Background

That rank is 23.

- The upper bound is Laderman's algorithm of 1976, with 23 products.
- The lower bound is due to Tejasvi Singh Tomar, "The rank of 3x3 matrix
  multiplication over F2 is 23" (2026, arXiv:2610.11823). It rests on the
  bound 22 of Rudich and Rousseau (arXiv:2610.01639).
- Tomar's proof is a computer search whose certificates are checked in
  Lean. His programs, data and proofs are in two repositories:
  [rank333-f2](https://github.com/tejasvi/rank333-f2) and
  [rank333-f2-kernel](https://github.com/tejasvi/rank333-f2-kernel).
- His paper reports 478,076 vCPU-hours on 139 rented machines for the
  proof with compiled checks. That figure covers the searches, their
  certificates and the checks.

## Aim

To reach the lower bound 23 again with about 500 CPU-hours on one desktop
machine, an Apple M4 Pro with 10 performance cores and 4 efficiency
cores. That is 1000 times less than the published figure.

## What is here

A second set of search programs for the searches of Tomar's proof, written
from the definitions in his paper, and the records of their runs. Each
program is gated on exact counts from his proof.

| Part of his proof | Program here | Result so far |
|---|---|---|
| Search at rank 22, cases I and I' | `admis` | his 3,580 and 146,319 admissible sets, in minutes |
| Search at rank 22, case II, with the line cap | `admis` | his 75,177,701 admissible sets, 54 CPU-hours |
| Search at rank 22, case II, without the line cap | `admis` with `ckern` inside | running since 2026-12-09, about 250 CPU-hours expected |
| The point (his Theorem 3.1) | `ipenum` | his 7,409,768 coset profiles, 3.8 CPU-hours |
| Completion search at the leaves | `ckern` | his search tree, node for node, 7 to 12 times faster |
| Class raises, 21 large classes | `ipenum` with `ckern` inside | one class done, the others estimated at 110 to 130 CPU-hours |
| Class raises, 66 small classes | none yet | no instance files; a few CPU-minutes once they exist |

On the same machine his own search programs, without certificates, cost
about 15,000 to 20,000 CPU-hours. That figure is extrapolated from
samples, and his AVX-512 code runs here through plain-loop stand-ins.

## What this is not

It is not a proof.

- The programs write no certificates, and there is no checker. Tomar's
  proof records a reason for every discarded branch and checks all of
  them in Lean.
- The evidence that the programs are right is that their counts equal
  his, and that the completion kernel gives his node count on every
  sampled instance.
- In the run without the line cap, his count covers only the sets that
  respect the line cap, about one fifth of the final sets.
- The mathematics of his paper and the table of Rudich and Rousseau are
  taken as given.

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
`rank333-f2-kernel/inputs/e1g`.

## License and provenance

Apache License 2.0, see `LICENSE`. `NOTICE` lists what is derived from
Tomar's repositories, which carry the same license.

The first commit is a copy from the `logic` repository at its commit
865f0aa6 of 2026-12-09. The earlier history of this work is there.
