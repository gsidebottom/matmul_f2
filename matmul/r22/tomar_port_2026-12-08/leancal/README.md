# leancal: the completion search in compiled Lean 4 (2026-12-11)

## Result

- Compiled Lean 4 runs the completion search of `../kernel/ckern.rs` 3.4 to 3.8 times slower than the Rust
  program. Table 2 gives the times.
- The first port, commit 8a8aed9, ran 4.6 to 5.3 times slower. Two changes made the Lean code faster: packed
  residual matrices, and updates of the 512-bit sets in place. Table 4 lists the versions.
- The Lean program passes the gate on five families of instances. The verdicts and the node counts are equal to
  those of ckern, instance by instance (Table 1).
- A theorem that `native_decide` proves gets the compiled speed. It checks the 20,000 leaves of plane class 460 in
  1.71 to 1.74 s, and the executable needs 1.63 to 1.67 s.
- The Lean kernel (`decide`) runs this code 2 to 5 million times slower than compiled Lean. It needs 8.2 GB of
  memory for a leaf of one node (Table 5).
- A second version, `Leancal/KNat.lean`, is written for the kernel: one natural number for each set and each table.
  The kernel checks leaf 0 with it in about 2 ms, not in 21.3 s. One elimination handles the residuals of all
  functionals at once, and one computation counts the candidate pairs of a term for all its functionals. A count
  computes the information about a functional only when it needs it. The kernel follows hints that the compiled
  search writes, so it runs no scans.
- On the first 100 leaves the kernel is about 390 times slower than compiled Lean and 1,200 times slower than ckern
  (Table 8). `KNat.lean` passes the gate on families A and B.
- Certificates of emptiness make the kernel 2.9 times faster on these leaves: 3.3 s, about 380 times ckern. A dead
  node with a certificate needs no elimination and no count. The certificates pass the gate on families A and B
  (Table 9).
- The route of this repository costs 450.6 CPU-hours in Rust without the GPU. In compiled Lean under
  `native_decide`, it costs 1,500 to 1,750 CPU-hours, if the other searches of the route port with the same ratio.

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
| `Leancal/Kern.lean` | the search: the 512-bit sets, the packed residuals, the tables, the target, `load`, `root_alive`, `dfs` |
| `Leancal/Run.lean` | the reading of a target and of instances from text, and the loop over the instances |
| `Main.lean` | the executable `leancal`, with the options of ckern and `--root`, `--repeat` and `--knat`; with `--knat`, also `--improve`, `--hints-in`, `--hints-out`, `--certs`, `--certs-out` and `--certs-in` |
| `Leancal/KNat.lean` | the search written for the kernel: every set, table and state in natural numbers; one elimination for the residuals of all functionals (`elimAll`); one count for all functionals of a term (`pairSet`); the information about a functional computed when a count needs it (`refresh`, `spaces`); the hints of the compiled search (`nodeFollow`); the check of the certificates of emptiness (`certCheck`) |
| `Leancal/KNatRun.lean` | the target of `Kern.lean` in the layout of `KNat.lean`, and the loop over the instances |
| `Leancal/KCert.lean` | the writer of the certificates of emptiness (compiled code only) |
| `NativeCheck.lean` | a theorem about the 20,000 leaves of class 460, proved with `native_decide` |
| `ref/ckern_root.rs` | the reference for `--root`: it calls `../classes/ckern_lib.rs` as `../admis` does |
| `kernel/` | the kernel tests: `Gen460.lean`, `make_leaf.sh`, `make_two.sh` and `run_leaves.sh` for `Kern.lean`; `GenK460.lean`, `GenKLeaves.lean` (also with certificates), `make_kleaves.py`, `run_kleaves.sh` and `ab_kper.sh` for `KNat.lean`; `watch.sh`; the logs |
| `gate.sh`, `time_pass.sh`, `time_long.sh`, `summarize.sh` | the gate and the timing passes |
| `knat_gate.sh` | the gate of `KNat.lean`, compiled, on families A and B |
| `inputs/` | the target of class 460 and the instances of the families |
| `runs/` | the records of the gate, of the timing passes and of the interpreter |

`Leancal/Kern.lean` follows ckern.rs function by function. The tree of the search is the same. At every node
leancal chooses the same term, and it tries the candidate pairs in the same order. The killer table carries over
from one leaf to the next, as in ckern with one thread. The differences come from Lean:

1. A 512-bit set is a structure of eight `UInt64` words. Rust keeps `[u64; 8]` in place. Lean puts the structure
   on the heap, and it updates the structure in place when it holds the only reference to it [3].
2. Lean has no unboxed arrays of `u16` or `u64`. Thus a residual matrix and its transpose are four `UInt64` words
   in one structure for each functional. The section "The versions" describes this packing. The counts u(X), the
   levels and the validity flags are bytes in a `ByteArray`. Rust keeps the flags as bits.
3. An entry of an echelon basis packs the vector, its combination and its pivot in one `UInt32`.
4. The state of the search is a value. Every function takes the state and returns it. Lean updates the state in
   place when no other reference to it exists.
5. All recursion is structural, on a fuel argument or on a count. Thus the kernel can evaluate the same
   definitions.

The code has no proofs. A verified search needs a proof that a refuted leaf has no completion.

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
the full tensor, with 511 functionals and the symmetry. Every version of Table 4 passed the five gates.

## The times

Both programs ran on one thread on the Apple M4 Pro, on an otherwise idle machine. Each pass has three rounds,
and each round runs the programs one after the other: ckern, the Lean version of commit a1e6854 and this version.

A sampler wrote the four busiest processes every 2 s. In the passes of families A and B, other processes went
above half a core in 3 samples, about 6 s in all. In the pass of family C they did so in 14 samples, about 28 s in
all, at up to 1.9 cores. Among them were Verus runs of another session, Spotlight and RustRover. The runs of this
version in that pass agree within 0.4%.

The rounds of a pass agree within 4%, and the two passes of families A and B agree within 1%. The search times
come from the programs. ckern prints them with two decimals. The cycles and the instructions come from
`/usr/bin/time -l` and include the whole process. The ratios pair the runs of one round.

Table 2. Times on one thread. Families A and B: two passes of three rounds. Family C: one pass of three rounds.

| family | ckern, s | leancal, s | Lean/Rust, search time | Lean/Rust, cycles | a1e6854: Lean/Rust, cycles |
|---|---|---|---|---|---|
| A. class 460, 20,000 leaves | 0.48 to 0.49 | 1.629 to 1.671 | 3.39 to 3.46 | 3.41 to 3.49 | 4.01 to 4.09 |
| B. full tensor, 3,000 sets | 0.59 to 0.60 | 2.174 to 2.260 | 3.68 to 3.83 | 3.69 to 3.83 | 4.02 to 4.06 |
| C. class 460, 306,094 leaves | 11.29 to 11.35 | 39.30 to 39.47 | 3.46 to 3.50 | 3.50 to 3.52 | 4.26 to 4.34 |

The `native_decide` theorem on family A takes 1.71 to 1.74 s. This time includes the reading of the 1.2 MB of
leaves and the set-up of the target.

Lean runs 4.8 and 4.9 times as many instructions as Rust in families C and A, and 6.1 times in family B. It runs
more instructions a cycle, so the time ratio is smaller.

## Where the time goes

The macOS profiler `sample` took the function at the top of the stack once a millisecond. Table 3 groups the
functions of the two programs by part of the search. The ratio columns convert the shares to Rust time units.
Each is the Lean share, times the Lean/Rust ratio of the family in cycles, divided by the Rust share. Rust compiles
`rank9` into `classify`, `pre_x` into `count`, and `apply` and `unapply` into `dfs`. Thus the parts are
approximate.

Table 3. The shares of the time, families C and B.

| part | C: Rust | C: Lean | C: Lean/Rust | B: Rust | B: Lean | B: Lean/Rust |
|---|---|---|---|---|---|---|
| classify, with the ranks | 35% | 29.5% | 2.9 | 60% | 58% | 3.7 |
| count and list, with x for Res x = b | 39% | 38.5% | 3.5 | 17% | 14% | 3.1 |
| the information of a residual | 21% | 15% | 2.5 | 15% | 10% | 2.6 |
| dfs, with apply and unapply | 4% | 5.7% | 4.9 | 7% | 12.5% | 6.8 |
| allocation, freeing, reference counts | 0% | 8% | | 0% | 3% | |
| copies, loading, other | 0.5% | 3.2% | | 1.4% | 2.0% | |

Before the memory management, the parts of the search cost Lean 2.5 to 6.8 times what they cost Rust. The
memory management takes 8% of Lean's time on family C and 3% on family B. The part that costs Lean most is the
part with `apply` and `unapply`, at 4.9 to 6.8 times Rust.

## The versions

Table 4 lists the versions of the Lean code, with their Lean/Rust ratios in cycles. Each version passed the five
gates. Each ratio comes from passes that also ran the next version, or from passes of its own.

Table 4. The versions.

| version | change | A | B | C |
|---|---|---|---|---|
| 8a8aed9 | the port | 4.58 to 4.66 | 5.16 to 5.28 | 4.78 to 4.83 |
| a1e6854 | packed residual matrices | 4.01 to 4.09 | 3.98 to 4.07 | 4.26 to 4.34 |
| this version | updates of the 512-bit sets in place | 3.41 to 3.49 | 3.69 to 3.83 | 3.50 to 3.52 |

### One copy of an array, before 8a8aed9

A version before commit 8a8aed9 wrote the new level of a functional in `apply`. It read the old level in the same
update of the state. The compiler did the write first and kept a second reference to the array for the read. Thus
`ByteArray.set!` copied the array of levels at every functional. Now the code reads the old level in a step of its
own. The fix saved 2% to 9% of the time.

### Packed residual matrices, a1e6854

Commit 8a8aed9 kept a residual matrix as nine `UInt16` in an `Array UInt16`, as ckern keeps `[u16; 9]`. A flip
then took 18 reads and 18 writes of a boxed array. The part with `apply` and `unapply` cost Lean 12 to 18 times
what it costs Rust. Commit a1e6854 keeps the matrix Res(X) and its transpose in four `UInt64` words of a
structure `Res`:

- Row y of Res(X) is a 9-bit vector. The word `r0` holds rows 0 to 6 at bits 9y to 9y + 8, and `r1` holds rows 7
  and 8. The words `t0` and `t1` hold the rows of the transpose in the same way.
- The flip Res(X) += b c^T adds c to every row y with b_y = 1. Thus it XORs spread(b) × c into `r0` and `r1`.
  Here spread(b) puts bit y of b at bit 9y. The product has no carries, because the copies of c lie 9 bits apart.
- For rows 0 to 6, spread(b) is one multiplication and one mask: seven copies of b, 8 bits apart.
- The rank and the two eliminations read the rows from the words with a shift and a mask.

With the flip inlined into `Array.modify`, the compiler read the fields of the old structure before `modify`
cleared its slot in the array. The test for a unique reference always failed, and every flip allocated a new
structure. Now `Res.flip` is a function call (`@[noinline]`), and the structure is updated in place.

The packing cut Lean's cycles by 11.6% on family A, 23% on family B and 10.7% on family C. Rust spends 4% to 7% of
its time in the part with the flips. The same packing in Rust can save at most that part. Thus the ratio of this
version to a packed Rust is at most about 3.7 to 4.1. I did not measure a packed Rust.

### The 512-bit sets in place, this version

The counts intersect a running 512-bit set with sets that the level store holds, for example
`cb.and st.rowC[slot]!`. With `and` inlined, the compiler tried to reuse the cell of the stored set, which the array
still holds. The test for a unique reference failed. Thus the compiler freed the running set and allocated a new
one at every step.

Now `andAcc` and `andnAcc` take the stored set as a borrowed argument (`@&`), and they are not inlined. Only the
running set can give its cell, and it does when nothing else holds it. The memory management fell from 20% to 8%
of Lean's time on family C, and from 9.3% to 3% on family B. Lean's cycles fell by 14.7% on family A, 6.6% on
family B and about 18% on family C. Rust has no allocation here.

### Two experiments without an effect

- Lean's runtime computes `UInt64.log2` with a loop. A smear and a popcount in its place gave 2.21 s in place of
  2.18 s on family A. I kept `log2`.
- `load` gives the search the residuals of the target again for every leaf, as ckern does. A version without this
  step gave the same times. I kept the step.

## native_decide and the interpreter

`NativeCheck.lean` states that the search refutes every one of the 20,000 leaves of family A, with 203,610 nodes.

```lean
theorem class460_20k : checkText (include_str "inputs/q460.t") (include_str "inputs/q460_20k.a") 203610 = true := by
  native_decide
```

The library `Leancal` is precompiled (`precompileModules` in `lakefile.toml`). Thus `native_decide` calls the
compiled search, and the theorem takes 1.71 to 1.74 s. The axioms of the theorem are `propext`,
`Classical.choice`, `Quot.sound` and `class460_20k._native.native_decide.ax_1_1`. The last one is the axiom of
`native_decide`.

Without a compiled library, Lean evaluates the definitions with its interpreter. The interpreter took 75.1 s on
the first 2,000 leaves of family A (`runs/interpreter`, 50,645 nodes). Compiled Lean took 0.392 to 0.397 s, and
ckern 0.12 s (`runs/first2000`). Thus the interpreter is about 190 times slower than compiled Lean.

## The kernel

The kernel test evaluates the same definitions with `decide +kernel`. One row of the table hyp0, which is 512
parities, takes the kernel 200 ms, and the table has 512 rows. I did not run the set-up of the tables and of the
target in the kernel. `kernel/Gen460.lean` writes the tables and the target of class 460 as Lean literals, and the
kernel then evaluates only the search. `kernel/watch.sh` stops a check when its memory passes 24 GB.

Table 5. The kernel on leaves of family A.

| statement | nodes | kernel time | peak memory | compiled Lean |
|---|---|---|---|---|
| leaf 0 is UNSAT | 1 | 21.3 s | 8.2 GB | 4.6 to 5.0 µs |
| leaves 0 and 1 are UNSAT, one solver | 1 + 1 | 32.0 s | 11.4 GB | 9.2 to 10.0 µs |
| leaf 13045 is UNSAT (an earlier version) | 3 | I stopped it after 208 s | 36.9 GB | |

The earlier versions gave 20.7 to 21.1 s and 31.3 to 35.3 s for the first two rows. Thus the second leaf adds 10.3
to 14.6 s. Compiled Lean solves leaf 0 in 4.59 to 5.01 µs: `runs/leaf0_repeat` solves it 16,384 times. Thus the
kernel is 2 to 5 million times slower than compiled Lean on these leaves. Leaf 13045 grew to 36.9 GB in 3.5
minutes, and I stopped it.

The kernel has three costs that compiled code does not have:

- An array is a list. A read at index i walks i cells, and a write at index i builds i new cells. The level store
  of the search has 19,008 entries in one array.
- A `UInt64` operation unfolds through `BitVec` and `Fin` to an operation on `Nat`.
- The kernel keeps the terms that it builds. Thus the memory grows with every write.

A search for the kernel needs other data structures. The next section describes one.

## A search for the kernel

`Leancal/KNat.lean` (2026-12-12) is a second version of the search, for the kernel. The kernel computes natively,
with GMP, on natural numbers: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.land`, `Nat.lor`, `Nat.xor`, the two
shifts, `Nat.beq`, `Nat.ble` and `Nat.pow`. Each of them takes one step on numbers of any size. Thus this version
keeps every set, table and state in natural numbers.

- A subset of F2^9 is one number of 512 bits. A table is one number, with its entries at a fixed distance in bits.
- The residuals of all functionals are one number, with 324 bits for each functional. An assignment changes all of
  them with one multiplication and one xor.
- One elimination handles the residuals of all functionals at once (`elimAll`). Lane X of a number is its bits 324X
  to 324X + 323, as in the residuals. Each lane takes the pivot that the elimination of one residual takes. Thus
  each lane ends with the same rows. A child of a node takes two eliminations of nine steps.
- The rank of lane X must then move from bit 324X to bit 8X. The remainder modulo 2^316 - 1 moves 32 lanes at a
  time, because 2^(324X) = 2^(8X) modulo 2^316 - 1.
- One computation counts the candidate pairs of a term for all its functionals (`pairSet`). Lane i is then bits
  512i to 512i + 511. The tight functionals of the term take the first lanes, and its slack functionals the next
  ones. For one b, `pairSet` gives the set of the c that pair with b, in about 80 operations on one number. The
  version before looped over the functionals, with about 30 operations for each tight functional.
- In `pairSet`, `applyMap` gives x for b in each lane of a tight functional. Then `oddAll` gives the set {c : c.x
  odd} in each lane. It is the sum modulo 2 of the sets {c : c_j = 1}, for the bits j of x. A slack functional
  gives its row space, or all c if b is in its column space. A fold of five steps then intersects 32 lanes. A term
  with more than 32 functionals, in family B, takes a loop.
- The position k of a single bit 2^k comes from a table. For k < 512 the numbers 2^k differ modulo 523, so the
  remainder gives the entry. A second table, modulo 1031, gives X from 2^(8X). A popcount took about 15
  operations, and a table takes four.
- A count needs the *information* about each tight or slack functional of its term. That is the column space and
  the row space, and the maps b -> x and c -> y. A child does not compute the information about the functionals
  that it changes. It marks them stale, and it keeps its two eliminations. A count computes the information about
  the stale functionals of its term (`refresh`). The search passes the node on, from count to count and to the
  children.
- On the first 100 leaves, the children changed 65,537 tight or slack functionals. The counts read only 33,151 of
  them (`runs/knat_lazy/lazy_sim.txt`). The version before computed the information of all 65,537.
- `spaces` gives the column space and the row space of a residual with no loop. The version before (`kmask`) took
  a loop step for each free row, twice a functional.
- In `spaces`, one multiplication moves the nine rows of an elimination to nine lanes of 512 bits. The rows of the
  row elimination go to the even lanes, and those of the column elimination to the odd lanes. `oddAll` then gives
  the set {v : v.k odd} for the combination k of each free row. A fold of 32 lanes gives the union of the even
  lanes and that of the odd lanes. A space is the complement of its union.
- `oddAll` multiplies bit j of each lane by the set {v : v_j = 1} of one lane, shifted down by j bits. That takes
  two operations for each bit, not four.
- The kernel follows *hints* (`nodeFollow`). The compiled search scans as ckern does. For each node it records a
  hint: the term that it branches on, or a term with no candidate pair. Six bits hold a hint, and one number holds
  the hints of a leaf. The kernel then runs no scans: one count for a dead node, one list for any other node.
- The hints need no trust. The kernel checks that a hint names an unassigned term. A completion assigns a candidate
  pair to every unassigned term, so branching on any of them is complete. A count of 0 for one of them leaves no
  completion. A wrong hint thus gives a false theorem, or a node count other than that of ckern.
- The symmetry of the root applies as in the scans: at depth 0, to a term alone in its group. So do the pairs of
  terms with one first factor, which are non-decreasing along the term index. That holds in any order of branching.
- A node with no completion often has several terms with no candidate pair, 5 or 6 at the median. The hint of such
  a node names the one whose count costs the kernel least (`improveHints`). The estimate is 85 µs for each value
  that the count visits, and 130 µs for each functional whose information it computes.
- On the first 100 leaves, the counts of the 4,301 dead nodes then visit 13,208 values, not 54,763. They compute
  the information of 27,517 functionals, not 31,842 (`runs/knat_hints/dead_costs.txt`). A dead node has no
  children, so its hint does not change the node count.
- The Rust program ckern writes the same hints, with `--hints-out` (`../kernel/ckern.rs`). On a tie of cost, both
  programs take the lowest term. Thus the hints depend neither on the killer table nor on the number of threads.
- On 300 leaves of class 460 and 30 sets of the full tensor, the hints of ckern equal those of compiled
  `KNat.lean`. The search by the hints of ckern gives the node count of the scans on all 23,000 instances of the
  gate (`../kernel/runs/hints_out_2026-12-13`).
- The search passes its state down the tree. Thus it never undoes an assignment.
- The code calls the functions of `Nat` directly, not through the type classes of `+` and `&&&`. It branches with
  `bif`, not with `if`. In a kernel loop of 20,000 steps, a step took 6.3 µs with `bif` and 12 µs with `if`. With
  `if` and the type classes, a step took 32 µs (`kernel/calib/CalibIf.lean`).
- A step of a loop is one step of `Nat.rec`. In two runs of `kernel/calib/CalibLoop.lean`, a step of a structural
  recursion cost the kernel 7.9 to 8.7 µs. A step of `Nat.rec` with four operations cost 3.2 to 3.4 µs. Compiled
  code runs a lazy copy of the loop (`implemented_by`), because the compiled `Nat.rec` builds all its steps first.
- `Nat.log2` is not native in the kernel of Lean 4.33. Its definition takes one step of `Nat.rec` for each bit. The
  search needs only the position of a single bit. It gets the position from a popcount, or it divides by the bit.

The information about a functional differs in form from that of `Kern.lean`, but not in effect. For a tight
functional, the search needs an x with Res x = b for each b in the column space. Any such x gives the same set {c in
the row space : c.x = 1}. Two such x differ by a vector of the right kernel. `KNat.lean` takes x from a fully reduced
basis. Thus x is a linear function of b, and 16 operations compute it.

The first version of `KNat.lean` (commit 2af64fa) eliminated one residual at a time. In leaf 2 it did 1,902
eliminations of nine steps, 46 a node.

Table 6 gives the gate. `knat_gate.sh` runs `KNat.lean` compiled, as `leancal --knat`. Before the search,
`leancal --knat` compares `elimAll` with the elimination of one residual at a time, on the residuals of the target.
It also compares `spaces` with `kmask`, one free row at a time. Both families pass these tests.

After the search, `leancal --knat` runs the search by the hints. It compares the verdict and the node count of each
instance with the scans. With `--improve` it takes the cheapest dead terms first, as the theorems do. That takes
about 0.15 s a leaf.

Compiled, `KNat.lean` is slow: it takes 0.5 ms a node on family A, and leancal takes 8 µs. Compiled code keeps a
number of 64 bits or more on the heap, and every operation on it allocates a new one.

Table 6. The gate of `KNat.lean`, compiled, one thread.

| family | instances | nodes | node files equal to ckern | scans | search by the hints |
|---|---|---|---|---|---|
| A. class 460, 20,000 leaves | 20,000 | 203,610 | yes | 109 s | 74 s |
| B. full tensor, 3,000 sets | 3,000 | 64,060 | yes | 154 s | 119 s |

The search by the hints gave the verdict and the node count of the scans on all 23,000 instances. Two programs of
another session used one core each during this gate (`runs/knat_hints`). On a quiet machine, the version with
`refresh` passed the gate in 106 s and 149 s (`runs/knat_lazy`). The version with `pairSet` passed it in 124 s and
193 s (`runs/knat_count`), and the version with `elimAll` in 163 s and 236 s (`runs/knat_lanes`). The first version
passed it in 222 s and 401 s (`runs/knat`).

A second check compared `pairSet` with a loop over the functionals, one at a time, with `applyMap` and `oddSet`. It
ran at every count and at every list of candidate pairs, for every b or c that the search goes through. On the
first 300 leaves of family A, 3,420,479 sets from 54,540 counts were equal. On the first 30 sets of family B, 40,792
sets from 1,763 counts were equal. The lists gave no difference either (`runs/knat_count/pairset_check.txt`). The
same check passes with the `oddAll` of two operations a bit (`runs/knat_lazy/pairset_check.txt`).

A third check compares the information that a count reads with the information computed again from the residual
of the node. It uses one elimination and `kmask` for each functional, as the set-up of the target does. Thus it
checks `refresh`, `spaces` and the stale set. On the first 300 leaves of family A, 635,054 reads in 57,799 counts
and lists were equal. On the first 30 sets of family B, 32,368 reads were equal (`runs/knat_lazy/lazy_check.txt`).

With the hints, the third check also covers the search by the hints and the choice of the cheapest dead terms. It
found no difference in 913,464 reads on family A, 42,468 on family B, and 824,180 with the cheapest dead terms
(`runs/knat_hints/lazy_check.txt`).

`kernel/GenK460.lean` writes the target of class 460 in this layout as Lean literals.

`kernel/GenKLeaves.lean` writes one theorem for each leaf. The theorem of leaf i says that the search by its hints
is UNSAT, with the node count of ckern. The compiled search writes the hints, with the killer table that leaves 0
to i-1 leave, and then takes the cheapest dead terms. With `hints=FILE`, it takes the hints that ckern wrote. It
checks the hints of each leaf before it writes the theorem.

Thus the theorems of different leaves do not depend on each other. Before the hints, each theorem took the killer
table that leaf i-1 leaves, and it checked the next killer table.

Two theorems with a wrong hint are false (`kernel/runs/hints_negative.txt`). In one, the root says that its branching
term has no candidate pair. In the other, a child names the term that the root assigned.

Table 7. `KNat.lean` in the kernel, on the first leaves of family A. The memory is the peak resident memory of the
Lean process.

| check | nodes | kernel time | memory |
|---|---|---|---|
| leaf 0, `Kern.lean` (Table 5) | 1 | 21.3 s | 8.2 GB |
| leaf 0, with `Nat.log2` | 1 | 58 ms | 0.44 GB |
| leaves 0 and 1 in one theorem, with `Nat.log2` | 1 + 1 | 0.95 s | 0.47 GB |
| leaves 0 to 9 in one theorem, with `Nat.log2` | 851 | stopped at 297 s | 25 GB |
| leaves 0 to 3, one theorem a leaf, with `Nat.log2` | 1, 1, 41, 118 | 59 ms, 67 ms, 13.3 s, 32.4 s | 10.8 GB in leaf 4 |
| leaves 0 to 9, one theorem a leaf, first version | 851 | 20.4 s | 2.0 GB |
| leaves 0 to 99, one theorem a leaf, first version | 4,379 | 102 s | 3.1 GB |
| leaves 0 to 9, one theorem a leaf, `elimAll` | 851 | 9.0 s | 1.5 GB |
| leaves 0 to 99, one theorem a leaf, `elimAll` | 4,379 | 42.7 to 43.2 s | 2.4 GB |
| leaves 0 to 9, one theorem a leaf, `pairSet` | 851 | 5.5 s | 1.4 GB |
| leaves 0 to 99, one theorem a leaf, `pairSet` | 4,379 | 29.4 to 29.8 s | 2.0 GB |
| leaves 0 to 9, one theorem a leaf, `refresh` | 851 | 3.7 s | 1.2 GB |
| leaves 0 to 99, one theorem a leaf, `refresh` | 4,379 | 20.1 to 20.4 s | 1.7 GB |
| leaves 0 to 9, one theorem a leaf, hints | 851 | 2.0 s | 1.0 GB |
| leaves 0 to 99, one theorem a leaf, hints | 4,379 | 10.3 to 10.6 s | 1.2 GB |
| leaves 0 to 99, one theorem a leaf, certificates | 4,379 | 3.31 to 3.32 s | 0.6 GB |

- With the first version and with `elimAll`, leaf 0 takes 4.4 to 5.1 ms, and leaf 1 takes 5.4 to 5.8 ms. With
  `pairSet`, they take 3.9 to 4.3 ms and 4.0 to 4.3 ms. With `refresh`, they take 4.0 to 4.1 ms and 4.1 to 4.2 ms.
  With the hints, they take 2.1 ms and 1.3 ms.
- `#print axioms` lists only `propext` for these theorems (`kernel/runs/KPer_0_2_axioms.txt`). A theorem with a
  wrong node count fails with the message "decide proved that the proposition is false".
- The kernel keeps every term that it reduces until the end of a theorem. Thus the memory of one theorem grows with
  its work. One theorem for 10 leaves passed 24 GB, and `watch.sh` stopped it. With one theorem a leaf, the memory
  stays at 3.1 GB or less.
- Without `Nat.log2` the kernel is 12 to 15 times faster. `set_option diagnostics true` showed the cause: 29,881
  steps of `Nat.rec` for 122 calls of `Nat.log2` (`kernel/runs/diag_leaves01_log2.txt`).
- `kernel/ab_kper.sh` checked the 100 leaves in two rounds that alternate the two versions. The first version took
  104.6 and 105.6 s, and the version with `elimAll` took 42.7 and 43.2 s: 2.4 to 2.5 times less.
- Two more rounds compared `elimAll` (commit 39c0553) with `pairSet` (`kernel/runs/ab_pairset`). `elimAll` took
  43.3 and 42.7 s, and `pairSet` took 29.4 and 29.8 s: 1.43 to 1.47 times less. In all four checks a program of
  another session used one core. In the second check of `pairSet`, the RustRover editor also used one core. The
  times of `elimAll` equal those of the earlier rounds.
- The next numbers use the least time of each leaf in these rounds. A leaf of at most one node takes 3.2 to 12.8 ms
  in both versions. The median over 30 such leaves is 7.1 ms. A leaf of 20 or more nodes takes 4.9 to 28 ms a node
  with `elimAll`, with the median 6.7 ms. The first version took 15.6 to 42 ms a node, with the median 20.2 ms.
- With `pairSet`, a leaf of 20 or more nodes takes 4.1 to 14.3 ms a node, with the median 5.3 ms. It is 1.09 to
  2.21 times faster than with `elimAll`, with the median 1.25. The median leaf of at most one node takes 5.1 ms,
  not 6.9 ms.
- Two more rounds compared `pairSet` (commit 3b4c3c5), the first step of this version, and this version
  (`kernel/runs/ab_lazy2`). `pairSet` took 29.7 and 29.8 s, the first step 21.3 and 21.5 s, and this version 20.4
  and 20.1 s. Thus this version is 1.46 to 1.48 times faster than `pairSet`. The first step had `refresh` and the
  first forms of `spaces` and `oddAll` (`KNat_step1.lean`).
- With `refresh`, a leaf of 20 or more nodes takes 2.4 to 11.2 ms a node, with the median 3.6 ms. It is 1.25 to
  2.03 times faster than with `pairSet`, with the median 1.46. The median leaf of at most one node takes 4.9 ms,
  not 5.2 ms.
- Two more rounds compared the version before the hints (commit 6ae33b2), the plain hints and this version
  (`kernel/runs/ab_hints`). The plain hints name the dead terms of the scans. Commit 6ae33b2 took 20.6 and 20.5 s,
  the plain hints 15.5 and 15.5 s, and this version 10.6 and 10.3 s. Thus this version is 1.94 to 1.99 times
  faster than commit 6ae33b2. Two programs of another session used one core each in all six checks.
- With the hints, a leaf of 20 or more nodes takes 1.7 to 3.7 ms a node, with the median 2.1 ms. It is 1.14 to
  4.26 times faster than with commit 6ae33b2, with the median 1.78. The median leaf of at most one node takes
  1.5 ms, not 5.1 ms.
- The theorems now take the hints of ckern. They differ from those of the rounds above in 6 dead hints of 2 leaves,
  all ties of equal cost. On a quiet machine the kernel checked the 100 leaves in 9.65 s and 1.2 GB
  (`kernel/runs/KPer_0_100_hints.out`).
- The last row of Table 7 has the certificates of emptiness: see that section.

Table 8. The first 100 leaves of family A (4,379 nodes), one thread.

| program | time | kernel time / time |
|---|---|---|
| ckern | 8.7 ms | 1,180 to 1,220 |
| leancal (`Kern.lean`), compiled | 26.8 to 27.2 ms | 380 to 400 |
| `KNat.lean`, compiled, by the hints | 1.13 s | 9.1 to 9.4 |
| `KNat.lean` in the kernel, by the hints | 10.3 to 10.6 s | 1 |

ckern prints its time in steps of 0.01 s. Thus both programs ran the 100 leaves 100 times in one file. In three
runs, ckern took 0.87 s each time, and leancal took 2.78 to 2.82 s. The leancal row is the least of 200 passes.
The compiled `KNat.lean` row gives two runs of the search by the hints (`runs/knat_hints/time100.txt`).

The hints are computed before the clock starts. The cheapest dead terms of the 100 leaves took 5.8 s.

The ckern binary is the one that `gate.sh` built on 2026-12-11. A later version of `../kernel/ckern.rs` prints the
schemes that it finds, and it has the same search.

The version before the hints (commit 6ae33b2) gave 2,310 to 2,340 times ckern and 740 to 760 times leancal. It gave
11 to 12 times its compiled code. Compiled, its scans took 1.73 to 1.77 s, and the search by the plain hints 1.50 s.

The version of `KNat.lean` with `pairSet` gave 3,380 to 3,430 times ckern, 1,080 to 1,110 times leancal and 14 times
its compiled code. Compiled, it took 2.15 to 2.18 s in runs that alternate with this version, and the first step
1.84 to 1.87 s. The version with `elimAll` gave 4,900 to 5,000 times ckern, 1,570 to 1,610 times leancal and 16
times its compiled code. Compiled, it took 2.60 to 2.65 s. The first version gave 11,800 times ckern, 3,800 times
leancal and 26 times its compiled code. Compiled, it took 4.04 to 4.11 s.

The diagnostics of the kernel show where the time goes (`kernel/runs/diag_*.txt`). In leaf 2 (41 nodes), the
first version took 31,646 steps of `Nat.rec`, `elimAll` 12,888, `pairSet` 7,631, `refresh` 4,156, and the hints
1,899. In leaf 72 (53 nodes), the counts of `elimAll` called `applyMap` 21,754 times and `oddSet` 24,810 times. With
`pairSet` the leaf takes 11,499 steps of `Nat.rec`, not 44,617, and 645 ms, not 1.48 s. With `refresh` it takes
6,718 steps and 474 ms, and with the hints 2,627 steps and 118 ms.

Three variants of the version before the hints (commit 6ae33b2) each do one part twice (`kernel/runs/twice`). The
second time starts from copies of the inputs, so the kernel cannot take the result from its cache. On the first 100
leaves that version took 19.6 and 19.9 s. With every `pairSet` twice it took 27.2 and 27.4 s, and with the
information twice 24.0 and 24.2 s. With the elimination of the columns twice it took 21.2 and 21.4 s.

Thus `pairSet` cost that version about 7.5 s, the information about 4.3 s, and an elimination about 1.5 s. With the
hints, most `pairSet` calls of the scans are gone. By the estimate of the hints, the dead nodes now cost about 1.1 s
for their values and 3.6 s for their information.

## Certificates of emptiness

`KNat.lean` also checks *certificates of emptiness* (2026-12-15). A certificate shows that a term of a dead node
has no candidate pair. The kernel checks it from the residual of the node. Thus a dead node with a certificate
computes no elimination, no information and no count.

Before the certificates, a dead node took about 2.2 ms in the kernel. The count of its dead term read the ranks of
the node, and the spaces and the maps of about 6 functionals. These need the elimination of the columns and of the
rows of all lanes. The kernel computes a field of a node only when something reads it. A certificate reads only
the residual, the counts u, and four numbers that the parent leaves.

### What a certificate shows

The lemma: for a matrix R, rank(R + b c^T) < rank R if and only if three conditions hold. The vector b is in the
column space of R, and c is in its row space. Also c.x = 1 for an x with R x = b, and any such x gives the same c.x.

Let a term have the first factor a, and let X be a functional with a.X odd. The term is one of the u(X) unassigned
terms with X(a_l) = 1. Let rank Res(X) >= u(X). A completion that gives the pair (b, c) to the term leaves u(X) - 1
terms for the rest. So the rank must drop, and b and c meet the three conditions for Res(X).

A certificate holds 9-bit vectors in lanes of 512 bits, one vector a lane. Each lane belongs to one functional X with
a.X odd and rank Res(X) >= u(X). From the side of b, the lanes are:

- lanes E: vectors w with w^T Res(X) = 0. Then w.b = 0 for a candidate b, so the lane excludes the values b with
  w.b odd. The values that no lane E excludes form the set B. b = 0 is no value: the search takes b nonzero.
- a group of 4 lanes for each value v of B. Lanes P hold x with Res(X) x = v, an odd number of them. Lanes K hold k
  with Res(Y) k = 0, so c.k = 0 for a candidate c. The vectors of a group sum to 0. A pair (v, c) would give
  1 = c.(the sum of the lanes P) = c.(the sum of the lanes K) = 0.
- linear groups: one group for each value of a basis of B, all of one shape. A shape is the functionals and the
  kinds of the 4 lanes. The sum of the groups of some basis values refutes the sum of these values.

From the side of c, the certificate is the same with the transposes. Lanes E then hold k with Res(X) k = 0, and they
exclude values of c. The value c = 0 is excluded too, because c.x = 1 for a lane P.

### Ranks without an elimination

The kernel must also see rank Res(X) >= u(X) for each functional of the certificate. The node does not compute its
ranks. It keeps the ranks of its parent and the last assignment (a_p, b_p, c_p). Let d = u_p(X) - rank_p(X) at the
parent.

If the last assignment does not change Res(X), the node has the rank and the u of the parent, and d = 0 is needed.
Otherwise u drops by 1, and the rank changes by at most 1. Then d = 0 is enough. A difference d = 1 needs a rank
that does not drop, and d = 2 needs a rank that grows.

Witness lanes show this from the residual of the node:

- Wb1: w^T Res(X) = c_p^T and w.b_p = 1. Then w^T Res_p(X) = 0, so b_p is not in the column space of the parent.
- Wc1: Res(X) k = b_p and c_p.k = 1. Then c_p is not in the row space of the parent.
- Wc0 and Wb0: Res(X) x = b_p with c_p.x = 0, and y^T Res(X) = c_p^T with y.b_p = 0. Then b_p and c_p are in the
  spaces of the parent, and c_p.x = 0.

The rank does not drop with Wb1, with Wc1, or with Wc0 and Wb0. It grows with Wb1 and Wc1. The certificates of the
first 100 leaves use a functional 13,888 times: 3,634 times with no witness, 6,535 times with one and 3,719 times
with two.

### The check in the kernel

`certCheck` reads a record of the certificate stream of the leaf. The record holds the side, the vectors, the kinds
of the lanes, and for each functional the mask of its lanes. The functionals fill their lanes with their residuals.

Then one computation gives, in every lane, the product of the vector with the rows or the columns of the residual
(`lanesTimes`). One comparison checks all products: 0 for lanes E and K, the value for lanes P, c_p or b_p for
witness lanes. `oddAll` gives the values that the lanes E exclude, and two folds check the sums of the groups.

The first version tested with `&&` and took 0.71 ms a certificate (`kernel/runs/certs_parts/first_version`). Each
`&&` and `bif` costs the kernel several steps of `Bool.casesOn`. The current version adds every test to one error
number with native operations: 1 - (1 - x) is 1 for x > 0, and d - bonus is 0 exactly when d <= bonus. On leaf 58,
the case splits of `Bool` fell from 25,700 to 9,274 (`kernel/runs/diag_leaf58_certs_*.txt`), and a certificate
costs about 0.46 ms.

The certificates need no trust. A wrong certificate makes the theorem false. In compiled code, 13 kinds of wrong
records failed and the unchanged record passed (`runs/knat_certs/negative.txt`). In the kernel, four theorems with
a wrong certificate are false (`kernel/runs/certs_negative.txt`). `#print axioms` lists only `propext`.

One kind found an error in an earlier version of the check. A functional beyond the last one (X >= xl) reads a
residual of 0, so its lanes E pass and exclude values. That version tested the functionals with a mask that ends at
xl, and it accepted such a record. This version tests that every functional of the record has a.X odd.

### The certificates that the compiled code writes

`Leancal/KCert.lean` writes the certificates. It is compiled code, and the theorems do not refer to it: the search
takes it as a function, as it takes `cheapestDead`. For each dead node it tries each unassigned term and both sides.

- The lanes E are a basis of the space orthogonal to B0. B0 is the intersection of the column spaces of the tight
  functionals of the term. The lanes come from the left kernels, one functional at a time, the one that adds most
  first.
- For each nonzero value of B0, the smallest refutation of at most 4 lanes. If it gives fewer groups, one shape for
  a basis of B0.
- The witness lanes of each functional of the certificate.

It takes the certificate with the fewest lanes plus 4 for each functional. A certificate has at most 32 lanes. A
node without one keeps the count, with the cheapest dead term. A Python version (`runs/knat_certs/gen_certs.py`)
writes the same records on the first 100 leaves.

On the first 100 leaves of family A, 4,033 of the 4,301 dead nodes get a certificate. They have 17.1 lanes and 3.4
functionals on average, and 1,712 of them are linear. Of the 268 nodes without one, 30 are roots of a leaf, where the
symmetry applies. In the other 238, every dead term leaves values that no shape of at most 4 lanes refutes. Most of
them need a slack functional.

Table 9 gives the gate. `runs/knat_certs/gate_certs.sh` runs `leancal --knat --improve --certs` on families A and
B, in 5 chunks each. For every instance, the search with the certificates gives the verdict and the node count of
the scans. It reads every certificate.

Table 9. The gate of the certificates, compiled.

| family | instances | nodes | node files equal to ckern | dead nodes with a certificate | with the count |
|---|---|---|---|---|---|
| A. class 460, 20,000 leaves | 20,000 | 203,610 | yes | 160,645 | 31,519 |
| B. full tensor, 3,000 sets | 3,000 | 64,060 | yes | 57,514 | 3,249 |

In family A, 16% of the dead nodes keep the count, and in the first 100 leaves 6%. Thus the kernel times below,
which are of these 100 leaves, are better than the family as a whole would give. The certificates of family A have
15.8 lanes and 3.3 functionals on average.

### The kernel with certificates

Two rounds alternated three checks of the first 100 leaves (`kernel/runs/ab_certs`). The committed version
(0956f9e) took 9.54 and 9.56 s and 1.2 GB with the hints of ckern. This version took 9.66 and 9.73 s with the same
theorems: the new fields of a node cost 1 to 2%. With the certificates it took 3.31 and 3.32 s and 0.6 GB. Thus the
certificates make the kernel 2.9 times faster.

Variants that skip or double one part price the parts (`kernel/runs/certs_parts`). This version took 3.32 and
3.33 s in these rounds. The checks of the certificates take about 1.85 s, and the counts of the 268 nodes without
one about 0.86 s. The rest takes about 0.62 s: the inner nodes, the residuals of the children and the steps of the
search. In the check, the loop over the functionals takes about 0.52 s and the last tests 0.31 s. The exclusion by
the lanes E takes 0.21 s, and the groups 0.18 s.

The compiled code writes the certificates slowly: 25 s for the 100 leaves, 5.8 ms a dead node. That is about 2,900
times the search of ckern. On family B it takes 100 to 150 ms a node, because a term of the full tensor has up to
256 tight functionals.

Next steps, not tried:

- Certificates with slack functionals and more lanes, for the 238 nodes that keep the count (about 0.86 s).
- Fewer operations a functional in `certCheck`: the loop over the functionals is the largest part.
- A writer of the certificates in ckern, for the time of the route.

## What this gives for a Lean proof of the route

The route of this repository costs 450.6 CPU-hours in Rust without the GPU, in 37 h 49 min on this Mac
(`../../../../README.md`, "Cost so far"). A Lean proof runs on the CPU, so the GPU run does not apply. The
measured ratios give:

- With `native_decide` and a precompiled library: 450.6 × 3.39 = 1,528 and 450.6 × 3.83 = 1,726, thus about
  1,500 to 1,750 CPU-hours. The Rust runs used 11.9 cores on average. At that rate the Lean route takes 5 to 6
  days on this Mac.
- Tomar's certified run took 478,076 vCPU-hours [1]. The Lean route takes about 1/300 of that.
- With the interpreter: about 190 times more, thus 290,000 to 330,000 CPU-hours.
- With the kernel (`decide`) and `Kern.lean`: the route has more than 5 × 10^9 leaves. Case II has 470,028,396, and
  classes 490 and 487 have 2,323,373,706 and 2,458,846,611. This code needs 10 s or more for a leaf of one node.
  That is more than 1.5 million CPU-years.
- With the kernel and `KNat.lean` with certificates: 3.31 to 3.32 s on the first 100 leaves, about 380 times
  ckern (8.7 ms). For the whole route that is 450.6 × 380 = 171,000 CPU-hours, about 20 CPU-years. That is about a
  third of the time of Tomar's proof for the kernel, about 530,000 vCPU-hours [4]. His kernel checks the
  certificates that his searches write, and does not run the searches. The kernel here also takes hints and
  certificates from a search: compiled `KNat.lean` writes them.
- The first version of `KNat.lean` gave 5.3 million CPU-hours, and the version with `elimAll` 2.2 million. The
  version with `pairSet` gave 1.5 million, the version before the hints 1.04 million, and the hints 540,000.

The estimate leaves out four things:

1. The proofs. A proof that the search is sound can need simpler code, and simpler code can be slower.
2. The enumerations. The route also runs `../admis` for case II, and `../classes/ipenum.rs` and `../point` for the
   classes and the point. Only the completion search is ported. The estimate assumes the same ratio for them.
3. The reductions. Tomar's Lean development proves that the cases cover the theorem [1]. A Lean proof of the
   route needs those reductions too.
4. The search that writes the hints and the certificates. ckern writes the hints with `--hints-out`, at 1.8 to 3.0
   times the instructions of its search (`../kernel/runs/hints_out_2026-12-13`). Compiled `KNat.lean` took 5.8 s
   for the hints of the first 100 leaves, and `KCert.lean` 25 s for their certificates, about 2,900 times ckern.

## How to reproduce

```sh
lake build                                    # the executable leancal and the library
./gate.sh runs/gate                           # builds bin/ckern and bin/ckern_root, then the gate of Table 1
zstd -d -k inputs/q460.a.zst                  # family C, 306,094 leaves
Q460_ALL=$PWD/inputs/q460.a ./gate.sh runs/gate
# an earlier version, for the last column of Table 2 (a1e6854) or for Table 4 (8a8aed9)
mkdir -p /tmp/leancal_a1e6854 && git archive a1e6854 . | tar -x -C /tmp/leancal_a1e6854
(cd /tmp/leancal_a1e6854 && lake build leancal)
OLD=/tmp/leancal_a1e6854/.lake/build/bin/leancal ./time_pass.sh runs/time_pass3
OLD=/tmp/leancal_a1e6854/.lake/build/bin/leancal ./time_long.sh runs/time_long2 $PWD/inputs/q460.a
lake build NativeCheck                        # the theorem with native_decide
yes "$(head -1 inputs/q460_20k.a)" | head -16384 > leaf0_16k.a
.lake/build/bin/leancal --target inputs/q460.t leaf0_16k.a
head -2000 inputs/q460_20k.a > first2000.a
lake env lean $PWD/runs/interpreter/Interp2000.lean
lake env lean --run kernel/Gen460.lean > kernel/Data460.lean
kernel/make_leaf.sh 0 1 && kernel/watch.sh 24 1500 lake env lean kernel/Leaf0.lean
kernel/make_two.sh && kernel/watch.sh 24 1500 lake env lean kernel/Leaves01.lean
./knat_gate.sh runs/knat_hints                # KNat.lean, compiled: Table 6
lake env lean --run kernel/GenK460.lean > kernel/K460.lean
lake env lean --run kernel/GenKLeaves.lean 0 100 > kernel/KPer_0_100.lean
kernel/watch.sh 24 3600 lake env lean kernel/KPer_0_100.lean            # Table 7, last row
# the version before the hints (6ae33b2), the plain hints and this version in alternate rounds
mkdir -p /tmp/leancal_6ae33b2 && git archive 6ae33b2 . | tar -x -C /tmp/leancal_6ae33b2
(cd /tmp/leancal_6ae33b2 && lake build Leancal && lake env lean --run kernel/GenK460.lean > kernel/K460.lean &&
  lake env lean --run kernel/GenKLeaves.lean 0 100 > kernel/KPer_0_100.lean)
lake env lean --run kernel/GenKLeaves.lean 0 100 plain > /tmp/KPer_0_100_plain.lean
kernel/runs/ab_hints/run.sh /tmp/KPer_0_100_plain.lean /tmp/leancal_6ae33b2 kernel/runs/ab_hints
# pairSet (3b4c3c5), the first step of refresh and refresh (6ae33b2) in alternate rounds, from the copy of 6ae33b2
mkdir -p /tmp/leancal_3b4c3c5 && git archive 3b4c3c5 . | tar -x -C /tmp/leancal_3b4c3c5
mkdir -p /tmp/leancal_step1 && git archive 6ae33b2 . | tar -x -C /tmp/leancal_step1
cp kernel/runs/ab_lazy2/KNat_step1.lean /tmp/leancal_step1/Leancal/KNat.lean
for d in /tmp/leancal_3b4c3c5 /tmp/leancal_step1; do (cd $d && lake build Leancal leancal); \
  cp /tmp/leancal_6ae33b2/kernel/K460.lean /tmp/leancal_6ae33b2/kernel/KPer_0_100.lean $d/kernel/; done
/tmp/leancal_6ae33b2/kernel/runs/ab_lazy2/run.sh /tmp/leancal_step1 /tmp/leancal_3b4c3c5 /tmp/ab_lazy2
# the version with elimAll (39c0553) and pairSet: kernel/ab_kper.sh in a copy of 3b4c3c5, with a copy of 39c0553
# as OLD and OUTDIR kernel/runs/ab_pairset; the first version (2af64fa) and elimAll: the same in a copy of 39c0553
# the variants that do one part twice, of 6ae33b2 (kernel/runs/twice): in the copy of 6ae33b2
(cd /tmp/leancal_6ae33b2 && python3 kernel/runs/twice/make_variants.py /tmp/leancal_twice)  # then build them
/tmp/leancal_6ae33b2/kernel/runs/twice/run.sh /tmp/leancal_twice /tmp/twice
python3 runs/knat_count/pairset_check.py /tmp/leancal_check   # pairSet against the loop: see the script
python3 runs/knat_lazy/lazy_check.py /tmp/leancal_lazy        # the information against kmask: see the script
.lake/build/bin/leancal --knat --improve --target inputs/q460.t a100.a   # runs/knat_hints/time100.txt
# the hints of ckern (../kernel/runs/hints_out_2026-12-13/run.sh has the gate of the option)
CKERN_THREADS=10 bin/ckern --hints-out q460_20k.hints --target inputs/q460.t inputs/q460_20k.a
.lake/build/bin/leancal --knat --hints-in q460_20k.hints --target inputs/q460.t inputs/q460_20k.a
lake env lean --run kernel/GenKLeaves.lean 0 100 hints=q460_20k.hints > kernel/KPer_0_100.lean
# the certificates of emptiness: the gate (Table 9; the certificate files stay in /tmp/knat_certs)
runs/knat_certs/gate_certs.sh /tmp/knat_certs
.lake/build/bin/leancal --knat --improve --certs --certs-out a100.certs --target inputs/q460.t a100.a
python3 runs/knat_certs/cert_negative.py $PWD/.lake/build/bin/leancal a100.certs a100.a /tmp/neg inputs/q460.t
lake env lean --run kernel/GenKLeaves.lean 0 100 certs=a100.certs > kernel/KCert_0_100.lean   # 7 s
# (the argument certs writes the same file without a100.certs, in 7 min: lean --run is slow on KCert.lean)
kernel/watch.sh 24 1200 lake env lean kernel/KCert_0_100.lean           # Table 7, last row
python3 kernel/runs/certs_negative.py kernel/KCert_0_100.lean a100.certs /tmp/KCert_neg.lean
kernel/watch.sh 8 300 lake env lean /tmp/KCert_neg.lean                 # kernel/runs/certs_negative.txt
# commit 0956f9e (before the certificates) and this version, with the hints of ckern in kernel/KPer_0_100.lean
mkdir -p /tmp/leancal_0956f9e && git archive 0956f9e . | tar -x -C /tmp/leancal_0956f9e
(cd /tmp/leancal_0956f9e && lake build Leancal && lake env lean --run kernel/GenK460.lean > kernel/K460.lean)
kernel/runs/ab_certs/run.sh /tmp/leancal_0956f9e kernel/KCert_0_100.lean kernel/runs/ab_certs
python3 kernel/runs/certs_parts/make_variants.py /tmp/certs_parts     # then lake build Leancal in each copy
kernel/runs/certs_parts/run.sh /tmp/certs_parts kernel/KCert_0_100.lean kernel/runs/certs_parts
python3 kernel/make_kleaves.py 0 10 kernel/KLeaves_10.lean             # one theorem for 10 leaves
kernel/run_kleaves.sh KLeaves_10
```

`q460.a` has the sha256 0fd208176add9b821c074b5ad50583aedebcca5cdda82ed3a347919d21b45ac0. Tomar's enumeration
program `cpp/enum/lineenum9qe.cc` [1] wrote it on 2026-12-09. It holds the leaves of the first 4 of the 579 jobs
of the frontier of class 460.

## Records

| folder | content |
|---|---|
| `runs/gate` | Table 1: the summary `gate.txt`, the outputs, the node files of ckern; for family C the sha256 of the node file |
| `runs/time_pass1`, `runs/time_pass2` | Table 2, families A and B: the outputs of `/usr/bin/time -l` and the sampler; `leancal_old` is commit a1e6854 |
| `runs/time_long1` | Table 2, family C |
| `runs/leaf0_repeat`, `runs/first2000` | leaf 0 solved 16,384 times, and the first 2,000 leaves, by both programs |
| `runs/interpreter` | the first 2,000 leaves in the interpreter |
| `kernel/runs` | Tables 5 and 7: the outputs of the kernel checks; `leaf13045.out` and `run_leaves.log` are of an early version; `KLeaves_*`, `KBase` and `KPer_0_10_log2` are of `KNat.lean` with `Nat.log2`; `KLeaves_100.out` is a check that I stopped after 43 s; `KPer_0_10.out` and `KPer_0_100.out` are of the first version of `KNat.lean`; `KPer_0_10_lanes.out` is of the version with `elimAll`; `KPer_0_100_new_*`, `KPer_0_100_old_*` and `KPer_0_100_ab.log` are the alternate rounds of `ab_kper.sh` (new: `elimAll`, old: the first version); `KPer_0_10_pairset.out` is of the version with `pairSet`; `ab_pairset/` holds the alternate rounds of `pairSet` (new) and `elimAll` (old); `KPer_0_10_lazy.out` is of this version; `ab_lazy2/` holds the alternate rounds of this version (new), of its first step (`KNat_step1.lean`) and of `pairSet` (old); `twice/` holds the runs of three variants that do one part twice; `KPer_0_10_hints.out` is of the hints; `ab_hints/` holds the alternate rounds of the hints (cheap), the plain hints (plain) and commit 6ae33b2 (old); `hints_negative.txt` holds the theorems with a wrong hint; `KPer_0_100_hints.out` is of the theorems with the hints of ckern; `diag_*.txt` are the unfold counts of the kernel; `ab_certs/` holds the alternate rounds of commit 0956f9e and of this version with the hints, and of this version with the certificates; `certs_parts/` holds the variants that price the parts of the certificate check; `certs_negative.txt` holds the theorems with a wrong certificate and the axioms |
| `runs/knat` | Table 6: the gate of the first version of `KNat.lean` |
| `runs/knat_lanes` | Table 6: the gate of `KNat.lean` with `elimAll`; `time100.txt`: the first version and `elimAll`, compiled |
| `runs/knat_count` | Table 6: the gate of `KNat.lean` with `pairSet`; `time100.txt`: `elimAll` and `pairSet` compiled; `pairset_check.py` and `pairset_check.txt`: the check of `pairSet` against the loop over the functionals |
| `runs/knat_lazy` | Table 6: the gate of `KNat.lean` with `refresh`; `time100.txt`: `pairSet`, the first step of `refresh` and `refresh` compiled; `lazy_check.py` and `lazy_check.txt`: the check of the information; `pairset_check.txt`: the check of `pairSet` with this `oddAll`; `lazy_sim.py` and `lazy_sim.txt`: the information that the counts read |
| `runs/knat_hints` | Table 6: the gate of this version, with the search by the hints; `time100.txt`: Table 8, the search by the hints compiled; `dead_costs.txt`: the counts of the dead nodes; `lazy_check.txt`: the check of the information with the hints |
| `runs/knat_certs` | Table 9: `gate_certs.sh`, `gate.txt`, the outputs of the chunks, `certs.sha256` (the certificate files are not kept), `summary.py`; `negative.txt` and `cert_negative.py`: the wrong records; `gen_certs.py`, `f2.py` and `make_dump.py`: the Python version of `KCert.lean` and the trace that it reads |
| `kernel/calib` | the loop costs of the kernel in the section "A search for the kernel" |

The records of the earlier versions are in the history of this folder: commits 8a8aed9 and a1e6854.

`gate.sh` builds `ref/ckern_root.rs` with `../classes/ckern_lib.rs` as the working tree has it. Two versions of that
file give the same node files for the root test. The first one has the sha256 5f7b9113 and comes from commit
b620b8e. The second one has the sha256 cf2799c0 and adds the fields `sol` and `sol_ok` for the scheme print. The
gate of this version used the second one.

## References

1. T. S. Tomar. "The rank of 3x3 matrix multiplication over F2 is 23." 2026.
   [arXiv:2610.11823](https://arxiv.org/abs/2610.11823). Programs, data and Lean proofs:
   [rank333-f2](https://github.com/tejasvi/rank333-f2) and
   [doi:10.5281/zenodo.23236154](https://doi.org/10.5281/zenodo.23236154).
2. L. de Moura and S. Ullrich. "The Lean 4 Theorem Prover and Programming Language." CADE-28, LNCS 12699,
   625-635, 2021. [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37)
3. S. Ullrich and L. de Moura. "Counting Immutable Beans: Reference Counting Optimized for Purely Functional
   Programming." IFL 2019. [arXiv:1908.05647](https://arxiv.org/abs/1908.05647)
4. T. S. Tomar. rank333-f2-kernel: the proof of [1] checked by the Lean kernel alone.
   [github.com/tejasvi/rank333-f2-kernel](https://github.com/tejasvi/rank333-f2-kernel), README, "Compute".
