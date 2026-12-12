# leancal: the completion search in compiled Lean 4 (2026-12-11)

## Result

- Compiled Lean 4 runs the completion search of `../kernel/ckern.rs` 4.5 to 5.4 times slower than the Rust
  program. Table 2 gives the times.
- The Lean program passes the gate on five families of instances. The verdicts and the node counts are equal to
  those of ckern, instance by instance (Table 1).
- A theorem that `native_decide` proves gets the compiled speed. It checks the 20,000 leaves of plane class 460 in
  2.16 to 2.20 s, and the executable needs 2.08 to 2.14 s.
- The Lean kernel (`decide`) is 2 to 4 million times slower than compiled Lean. It needs 8.2 GB of memory for a
  leaf of one node (Table 4).
- The route of this repository costs 450.6 CPU-hours in Rust without the GPU. In compiled Lean under
  `native_decide`, it costs 2,000 to 2,400 CPU-hours, if the other searches of the route port with the same ratio.

## Terms

- The *completion search* takes the first factors a_1, .., a_R of R terms and a target tensor. It finds nonzero
  b_l and c_l such that the sum of the terms a_l ⊗ b_l ⊗ c_l is the target. Or it shows that there are none.
  `../kernel/README.md` describes it.
- A *leaf* is one instance of the completion search: a set of first factors that an enumeration leaves.
- A *node* is one call of the depth-first search of the completion search.
- *Compiled Lean* is Lean code that the Lean compiler translates to C, and that clang compiles to machine code [2].
- `native_decide` is a Lean tactic. It proves a decidable statement because compiled code evaluates the statement
  to true. The proof gets one axiom, which says that this evaluation is correct.
- `decide +kernel` is a Lean tactic. The Lean kernel evaluates the statement itself, and the proof gets no new
  axiom.
- *ckern* is the Rust program `../kernel/ckern.rs`. *leancal* is the Lean program of this folder.

## The code

Lean v4.33.0 and lake build the code. The code uses only the core library of Lean, not Mathlib.

| file | content |
|---|---|
| `Leancal/Kern.lean` | the search: the 512-bit sets, the tables, the target, `load`, `root_alive`, `dfs` |
| `Leancal/Run.lean` | the reading of a target and of instances from text, and the loop over the instances |
| `Main.lean` | the executable `leancal`, with the options of ckern and `--root` and `--repeat` |
| `NativeCheck.lean` | a theorem about the 20,000 leaves of class 460, proved with `native_decide` |
| `ref/ckern_root.rs` | the reference for `--root`: it calls `../classes/ckern_lib.rs` as `../admis` does |
| `kernel/` | the kernel test: `Gen460.lean`, `make_leaf.sh`, `make_two.sh`, `run_leaves.sh`, `watch.sh` and the logs |
| `gate.sh`, `time_pass.sh`, `time_long.sh`, `summarize.sh` | the gate and the timing passes |
| `inputs/` | the target of class 460 and the instances of the families |
| `runs/` | the records of the gate, of the timing passes and of the interpreter |

`Leancal/Kern.lean` follows ckern.rs function by function. The tree of the search is the same. At every node
leancal chooses the same term, and it tries the candidate pairs in the same order. The killer table carries over
from one leaf to the next, as in ckern with one thread. The differences come from Lean:

1. A 512-bit set is a structure of eight `UInt64` words. Rust keeps `[u64; 8]` in place. Lean puts the structure
   on the heap, and it updates the structure in place when it holds the only reference to it [3].
2. Lean has no unboxed arrays of `u16` or `u64`. Thus a residual matrix is nine `UInt16` in an `Array UInt16`. The
   counts u(X), the levels and the validity flags are bytes in a `ByteArray`. Rust keeps the flags as bits.
3. An entry of an echelon basis packs the vector, its combination and its pivot in one `UInt32`.
4. The state of the search is a value. Every function takes the state and returns it. Lean updates the state in
   place when no other reference to it exists.
5. All recursion is structural, on a fuel argument or on a count. Thus the kernel can evaluate the same
   definitions.

The code has no proofs. A verified search needs a proof that a refuted leaf has no completion.

A first version had one copy in the search loop. In `apply`, it wrote the new level of a functional and read the
old level in one update of the state. The compiler did the write first and kept a second reference to the array
for the read. Thus `ByteArray.set!` copied the array of levels at every functional. The compiler's IR showed the
extra reference.

Now the code reads the old level in a step of its own. A scan of the IR finds no other `set!` on an array with a
second reference in the search. The fix saved 2% to 4% of the time on families A and C, and 7% to 9% on family B.
All numbers below are for the fixed version, except where a section says otherwise.

## The gate

Table 1 lists the families. In each family every instance is UNSAT in both programs. `gate.sh` compares the
node files of the two programs byte for byte: one line an instance, with the verdict and the node count.

Table 1. The gate.

| family | instances | nodes | reference | node files |
|---|---|---|---|---|
| A. plane class 460, the first 20,000 leaves (`q460_20k.a`) | 20,000 | 203,610 | ckern | equal |
| B. full tensor, 3,000 sets of the rank-22 search (`ts3k.txt`) | 3,000 | 64,060 | ckern | equal |
| C. plane class 460, the leaves of the first 4 jobs (`q460.a`) | 306,094 | 4,284,592 | ckern | equal |
| A with the root test first | 20,000, of which the root test refutes 13,661 | 189,937 | `ckern_lib.rs` | equal |
| B with the root test first | 3,000, of which the root test refutes none | 64,060 | `ckern_lib.rs` | equal |

Family A is the benchmark of `../kernel/README.md`. Family C contains family A: the 20,000 leaves are the first
lines of `q460.a`. The target of class 460 has 63 functionals and the symmetry of GL3. The target of family B is
the full tensor, with 511 functionals and the symmetry. The first version also passed the five gates.

## The times

Both programs ran on one thread on the Apple M4 Pro, on an otherwise idle machine. Each pass has three rounds,
and each round runs the programs one after the other. A sampler wrote the four busiest processes every 2 s. In
the passes of families A and B it saw no other process above half a core. In the pass of family C it saw
RustRover at 1.0 to 1.4 cores for about 6 s. The rounds of a pass agree within 2%, and the two passes of families
A and B agree within 1%.

The search times come from the programs. ckern prints them with two decimals. The cycles and the instructions
come from `/usr/bin/time -l` and include the whole process. The ratios pair the runs of one round.

Table 2. Times on one thread. Families A and B: two passes of three rounds. Family C: one pass of three rounds.

| family | ckern, s | leancal, s | Lean/Rust, search time | Lean/Rust, cycles |
|---|---|---|---|---|
| A. class 460, 20,000 leaves | 0.46 | 2.085 to 2.142 | 4.53 to 4.66 | 4.60 to 4.66 |
| B. full tensor, 3,000 sets | 0.55 to 0.56 | 2.917 to 2.974 | 5.27 to 5.41 | 5.16 to 5.28 |
| C. class 460, 306,094 leaves | 10.75 to 10.90 | 51.86 to 52.49 | 4.79 to 4.82 | 4.78 to 4.80 |

The `native_decide` theorem on family A takes 2.16 to 2.20 s. This time includes the reading of the 1.2 MB of
leaves and the set-up of the target.

Lean runs 6.6 times as many instructions as Rust in families A and C, and 8.8 times in family B. It runs more
instructions a cycle, so the time ratio is smaller.

## Where the time goes

The macOS profiler `sample` took the function at the top of the stack once a millisecond. Table 3 groups the
functions of the two programs by part of the search. The ratio columns convert the shares to Rust time units.
Each is the Lean share, times the Lean/Rust ratio of the family in cycles, divided by the Rust share. Rust compiles
`rank9` into `classify`, `pre_x` into `count`, and `apply` and `unapply` into `dfs`. Thus the parts are
approximate.

Table 3. The shares of the time, families C and B.

| part | C: Rust | C: Lean | C: Lean/Rust | B: Rust | B: Lean | B: Lean/Rust |
|---|---|---|---|---|---|---|
| classify, with the ranks | 35% | 24% | 3.3 | 60% | 46.5% | 4.1 |
| count and list, with x for Res x = b | 39% | 32% | 3.9 | 17% | 11.6% | 3.5 |
| the information of a residual | 21% | 12.5% | 2.9 | 15% | 8.6% | 3.0 |
| dfs, with apply and unapply | 4% | 10.4% | 12 | 7% | 23.9% | 18 |
| allocation, freeing, reference counts | 0% | 17.3% | | 0% | 7.1% | |
| copies, loading, other | 0.5% | 3.9% | | 1.4% | 2.3% | |

Before the memory management, the parts of the search cost Lean 2.9 to 4.1 times what they cost Rust. The part
with `apply` and `unapply` costs 12 to 18 times.

For every functional that the term touches, `apply` changes nine rows of the residual and nine rows of its
transpose. Rust does this in vector registers. Lean does it with 18 reads and 18 writes of a boxed array. Each access tests the bounds, and each write
also tests that no other reference exists.

A term with first factor a touches the functionals X with X(a) = 1: 256 in family B and 32 in families A and C. Thus family B has the highest ratio. A
packed layout of the residuals can make the flips cheaper in Lean. I did not measure that.

One experiment on the first version changed nothing. Lean computes `UInt64.log2` with a loop in its runtime, and
Rust uses one `clz` instruction. A smear and a popcount in place of `log2` gave 2.21 s in place of 2.18 s on
family A. I kept `log2`.

## native_decide and the interpreter

`NativeCheck.lean` states that the search refutes every one of the 20,000 leaves of family A, with 203,610 nodes.

```lean
theorem class460_20k : checkText (include_str "inputs/q460.t") (include_str "inputs/q460_20k.a") 203610 = true := by
  native_decide
```

The library `Leancal` is precompiled (`precompileModules` in `lakefile.toml`). Thus `native_decide` calls the
compiled search, and the theorem takes 2.16 to 2.20 s. The axioms of the theorem are `propext`,
`Classical.choice`, `Quot.sound` and `class460_20k._native.native_decide.ax_1_1`. The last one is the axiom of
`native_decide`.

Without a compiled library, Lean evaluates the definitions with its interpreter. The interpreter took 81.3 s on
the first 2,000 leaves of family A (`runs/interpreter`, 50,645 nodes). Compiled Lean took 0.515 to 0.520 s, and
ckern 0.11 s (`runs/first2000`). Thus the interpreter is about 157 times slower than compiled Lean.

## The kernel

The kernel test evaluates the same definitions with `decide +kernel`. One row of the table hyp0, which is 512
parities, takes the kernel 200 ms, and the table has 512 rows. I did not run the set-up of the tables and of the
target in the kernel. `kernel/Gen460.lean` writes the tables and the target of class 460 as Lean literals, and the
kernel then evaluates only the search. `kernel/watch.sh` stops a check when its memory passes 24 GB.

Table 4. The kernel on leaves of family A.

| statement | nodes | kernel time | peak memory | compiled Lean |
|---|---|---|---|---|
| leaf 0 is UNSAT | 1 | 21.0 s | 8.2 GB | 5.1 to 5.3 µs |
| leaves 0 and 1 are UNSAT, one solver | 1 + 1 | 31.3 s | 11.4 GB | 10.3 to 10.7 µs |
| leaf 13045 is UNSAT (first version) | 3 | I stopped it after 208 s | 36.9 GB | |

The first version gave 20.7 s and 35.3 s for the first two rows. Thus the second leaf adds 10.3 to 14.6 s.
Compiled Lean solves leaf 0 in 5.13 to 5.33 µs: `runs/leaf0_repeat` solves it 16,384 times. Thus the kernel is 2
to 4 million times slower than compiled Lean on these leaves. Leaf 13045 grew to 36.9 GB in 3.5 minutes, and I
stopped it.

The kernel has three costs that compiled code does not have:

- An array is a list. A read at index i walks i cells, and a write at index i builds i new cells. The level store
  of the search has 19,008 entries in one array.
- A `UInt64` operation unfolds through `BitVec` and `Fin` to an operation on `Nat`.
- The kernel keeps the terms that it builds. Thus the memory grows with every write.

A search for the kernel needs other data structures, for example bit sets as `Nat` and no arrays. I did not
write one.

## What this gives for a Lean proof of the route

The route of this repository costs 450.6 CPU-hours in Rust without the GPU, in 37 h 49 min on this Mac
(`../../../../README.md`, "Cost so far"). A Lean proof runs on the CPU, so the GPU run does not apply. The
measured ratios give:

- With `native_decide` and a precompiled library: 450.6 × 4.53 = 2,041 and 450.6 × 5.41 = 2,438, thus about
  2,000 to 2,400 CPU-hours. The Rust runs used 11.9 cores on average. At that rate the Lean route takes 7 to 9
  days on this Mac.
- Tomar's certified run took 478,076 vCPU-hours [1]. The Lean route takes about 1/200 of that.
- With the interpreter: about 157 times more, thus 320,000 to 380,000 CPU-hours.
- With the kernel (`decide`): the route has more than 5 × 10^9 leaves. Case II has 470,028,396, and classes 490
  and 487 have 2,323,373,706 and 2,458,846,611. The kernel needs 10 s or more for a leaf of one node. That is more
  than 1.5 million CPU-years.

The estimate leaves out three things:

1. The proofs. A proof that the search is sound can need simpler code, and simpler code can be slower.
2. The enumerations. The route also runs `../admis` for case II, and `../classes/ipenum.rs` and `../point` for the
   classes and the point. Only the completion search is ported. The estimate assumes the same ratio for them.
3. The reductions. Tomar's Lean development proves that the cases cover the theorem [1]. A Lean proof of the
   route needs those reductions too.

## How to reproduce

```sh
lake build                                    # the executable leancal and the library
./gate.sh runs/gate                           # builds bin/ckern and bin/ckern_root, then the gate of Table 1
zstd -d -k inputs/q460.a.zst                  # family C, 306,094 leaves
Q460_ALL=$PWD/inputs/q460.a ./gate.sh runs/gate
./time_pass.sh runs/time_pass3                # families A and B, three rounds, with native_decide
./time_long.sh runs/time_long2 $PWD/inputs/q460.a
lake build NativeCheck                        # the theorem with native_decide
yes "$(head -1 inputs/q460_20k.a)" | head -16384 > leaf0_16k.a
.lake/build/bin/leancal --target inputs/q460.t leaf0_16k.a
head -2000 inputs/q460_20k.a > first2000.a
lake env lean $PWD/runs/interpreter/Interp2000.lean
lake env lean --run kernel/Gen460.lean > kernel/Data460.lean
kernel/make_leaf.sh 0 1 && kernel/watch.sh 24 1500 lake env lean kernel/Leaf0.lean
kernel/make_two.sh && kernel/watch.sh 24 1500 lake env lean kernel/Leaves01.lean
```

`q460.a` has the sha256 0fd208176add9b821c074b5ad50583aedebcca5cdda82ed3a347919d21b45ac0. Tomar's enumeration
program `cpp/enum/lineenum9qe.cc` [1] wrote it on 2026-12-09. It holds the leaves of the first 4 of the 579 jobs
of the frontier of class 460.

## Records

| folder | content |
|---|---|
| `runs/gate` | Table 1: the summary `gate.txt`, the outputs, the node files of ckern; for family C the sha256 of the node file |
| `runs/time_pass1`, `runs/time_pass2` | Table 2, families A and B: the outputs of `/usr/bin/time -l` and the sampler |
| `runs/time_long1` | Table 2, family C |
| `runs/leaf0_repeat`, `runs/first2000` | leaf 0 solved 16,384 times, and the first 2,000 leaves, by both programs |
| `runs/interpreter` | the first 2,000 leaves in the interpreter |
| `kernel/runs` | Table 4: the outputs of the kernel checks; `leaf13045.out` and `run_leaves.log` are of the first version |

## References

1. T. S. Tomar. "The rank of 3x3 matrix multiplication over F2 is 23." 2026.
   [arXiv:2610.11823](https://arxiv.org/abs/2610.11823). Programs, data and Lean proofs:
   [rank333-f2](https://github.com/tejasvi/rank333-f2) and
   [doi:10.5281/zenodo.23236154](https://doi.org/10.5281/zenodo.23236154).
2. L. de Moura and S. Ullrich. "The Lean 4 Theorem Prover and Programming Language." CADE-28, LNCS 12699,
   625-635, 2021. [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37)
3. S. Ullrich and L. de Moura. "Counting Immutable Beans: Reference Counting Optimized for Purely Functional
   Programming." IFL 2019. [arXiv:1908.05647](https://arxiv.org/abs/1908.05647)
