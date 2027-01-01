/-
Leancal/KNat.lean: the completion search of Leancal/Kern.lean, written for the Lean kernel.

The kernel computes natively (with GMP) on natural numbers: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.land`,
`Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.beq`, `Nat.ble` and `Nat.pow` take one step on numbers
of any size.  It unfolds everything else: `Nat.log2` takes one `Nat.rec` step a bit, an `Array` is a list, a `UInt64`
operation unfolds through `BitVec` and `Fin`, a type class operation unfolds its instances, and a structural recursion
builds a table of earlier results at every step.  So this version
- keeps every set, table and state in natural numbers: a subset of F2^9 is a number of 512 bits, and a table puts its
  entries at a fixed distance in bits;
- calls the `Nat` functions directly (`a +ₙ b` is `Nat.add a b`) and branches with `bif` (`cond`);
- loops with `iter`, one `Nat.rec` step a step;
- keeps the residuals of all functionals in one number, so an assignment is one multiplication and one xor;
- eliminates the residuals of all functionals at once, in that number (`elimAll`), so a child takes two
  eliminations of nine steps, not one elimination for each functional that the assignment changes;
- counts the candidate pairs of a term for all its functionals at once (`pairSet`): for each b, one computation on
  one number gives the c that pair with b, with no loop over the tight and the slack functionals;
- computes the information about a functional only when a count reads it (`refresh`), and the column space and the
  row space of a residual with no loop (`spaces`);
- passes the state of the search down the tree and from one count to the next, so no assignment is undone, and a
  node computes the information about a functional at most once;
- follows hints that the compiled search records (`nodeFollow`): for each node, the term to branch on or a term with
  no candidate pair, so the kernel runs no scans.  For a dead node the compiled search names the dead term whose
  count costs the kernel least (`cheapestDead`).  The hints need no trust.
- checks certificates of emptiness (`certCheck`): a dead node with one shows that its term has no candidate pair
  from its residual, its counts u, the ranks of its parent and the last assignment, so it computes no elimination
  and no count.  Leancal/KCert.lean writes them (compiled code only).  The certificates need no trust either.

The search tree is that of Kern.lean and ckern.rs: the same term at every node, the same candidate pairs in the same
order, the same killer table.  The gate (knat_gate.sh) compares the node counts with ckern.

The information about a functional differs in form but not in effect.  For a tight functional the search needs, for
every b in its column space, an x with Res x = b.  Any such x gives the same set {c in the row space : c.x = 1},
because two such x differ by a vector of the right kernel.  This version takes x from a fully reduced basis, so x is a
linear function of b that sixteen operations compute.
-/

namespace Leancal.KNat

/-! ## Notation: the natural-number functions of the kernel, without type classes -/

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:58 " &ₙ " => Nat.land
local infixl:55 " |ₙ " => Nat.lor
local infixl:58 " ^ₙ " => Nat.xor
local infixl:75 " <<ₙ " => Nat.shiftLeft
local infixl:75 " >>ₙ " => Nat.shiftRight
local infix:50 " ==ₙ " => Nat.beq
local infix:50 " <ₙ " => Nat.blt
local infix:50 " ≤ₙ " => Nat.ble

/-! ## Loops -/

/-- the compiled form of `iter`: it makes the closure of the next step only when a step calls it -/
def iterImpl {σ β : Type} (n : Nat) (step : (σ → β) → σ → β) (done : σ → β) (s : σ) : β :=
  match n with
  | 0 => done s
  | n + 1 => step (iterImpl n step done) s

/-- At most n steps of a loop in continuation-passing style: `step next s` returns a result, or calls `next` with the
next state; after n steps `done` gets the state.  The kernel takes a step with one reduction of `Nat.rec`.  (The
compiler would build all n closures of `Nat.rec` first, so compiled code runs `iterImpl`.) -/
@[implemented_by iterImpl]
def iter {σ β : Type} (n : Nat) (step : (σ → β) → σ → β) (done : σ → β) : σ → β :=
  Nat.rec (motive := fun _ => σ → β) done (fun _ next => step next) n

/-! ## Constants -/

/-- F2^9 as a set -/
def ALL : Nat := Nat.pow 2 512 -ₙ 1
def M18 : Nat := 262143
def M162 : Nat := Nat.pow 2 162 -ₙ 1
def M324 : Nat := Nat.pow 2 324 -ₙ 1
def M1024 : Nat := Nat.pow 2 1024 -ₙ 1
def M2048 : Nat := Nat.pow 2 2048 -ₙ 1
/-- bit 18y for y < 9: nine rows of 18 bits -/
def F18 : Nat := M162 /ₙ M18
/-- 511 in each row -/
def C511 : Nat := F18 *ₙ 511
/-- bit 18y + 9 + y: the identity in the combination parts of the nine rows -/
def IDAUG : Nat := (Nat.pow 2 171 -ₙ 1) /ₙ (Nat.pow 2 19 -ₙ 1) *ₙ 512
/-- bit 17k for k < 9: in v * MAG17, bit y of v is at 17k + y, and bit 18y comes from k = y alone -/
def MAG17 : Nat := (Nat.pow 2 153 -ₙ 1) /ₙ (Nat.pow 2 17 -ₙ 1)
def M55 : Nat := ALL /ₙ 3
def M33 : Nat := ALL /ₙ 5
def M0F : Nat := ALL /ₙ 17
def M00FF : Nat := ALL /ₙ 257
def REP16 : Nat := ALL /ₙ 65535
def INF : Nat := Nat.pow 2 40
/-- the killer table at the start: no term at any depth (6 bits a depth, 63) -/
def KILL0 : Nat := Nat.pow 2 204 -ₙ 1

/-- the number of elements of a set (of F2^9) -/
def pop512 (x : Nat) : Nat :=
  let x := x -ₙ ((x >>ₙ 1) &ₙ M55)
  let x := (x &ₙ M33) +ₙ ((x >>ₙ 2) &ₙ M33)
  let x := (x +ₙ (x >>ₙ 4)) &ₙ M0F
  let x := (x +ₙ (x >>ₙ 8)) &ₙ M00FF
  ((x *ₙ REP16) >>ₙ 496) &ₙ 65535

/-- the exponent k of p = 2^k < 2^512, in place of `Nat.log2`, which the kernel unfolds bit by bit -/
def lg (p : Nat) : Nat := pop512 (p -ₙ 1)

/-! ## Residuals

The residual of functional X is at bit 324X: row y of Res(X) (a 9-bit vector over z) at bit 18y, and row z of its
transpose at bit 162 + 18z. -/

/-- bit y of v (v < 512) at bit 18y -/
def s18 (v : Nat) : Nat := (v *ₙ MAG17) &ₙ F18

/-- the change b c^T of one residual: c to the rows y with b_y = 1, b to the rows z of the transpose with c_z = 1 -/
def pat (b c : Nat) : Nat := (s18 b *ₙ c) |ₙ ((s18 c *ₙ b) <<ₙ 162)

/-- the sum over X < 2^k of [a.X odd] 2^(s X) -/
def walsh (a s k : Nat) : Nat :=
  iter (σ := Nat) (β := Nat → Nat) k (fun next i q =>
      let blk := Nat.pow 2 (s *ₙ Nat.pow 2 i)
      let ones := (blk -ₙ 1) /ₙ (Nat.pow 2 s -ₙ 1)
      next (i +ₙ 1) (q +ₙ blk *ₙ (bif (a >>ₙ i) &ₙ 1 ==ₙ 1 then ones -ₙ q else q)))
    (fun _ q => q) 0 0

def rowsOf (res x : Nat) : Nat := (res >>ₙ (324 *ₙ x)) &ₙ M162
def colsOf (res x : Nat) : Nat := (res >>ₙ (324 *ₙ x +ₙ 162)) &ₙ M162

/-! ## The target -/

structure KTarget where
  xl : Nat        -- functionals 1 .. xl-1
  k : Nat         -- xl = 2^k
  sym : Bool
  res0 : Nat      -- the residuals T(X)
  rk0 : Nat       -- rank of T(X) at bit 8X
  info0 : Nat     -- the information of T(X) at bit 2048X (see `infoOf`)
  xs8 : Nat       -- entry a at bit 8 xl a: bit 8X for the X with a.X odd
  oddLo : Nat     -- entry j < 32 at bit 512j: the v with v.j odd
  oddHi : Nat     -- entry j < 16 at bit 512j: the v with v.(32j) odd
  orbitMin : Nat  -- the b that are the smallest of their orbit under GL3
  mx8 : Nat       -- 2^(8 xl) - 1
  l8 : Nat        -- 1 at bit 8X
  h8 : Nat        -- 128 at bit 8X
  c127 : Nat      -- 127 at bit 8X
  lgT : Nat       -- entry 2^k mod 523 (9 bits): k, for k < 512 (see `lgB`)
  lgXT : Nat      -- entry 2^(8X) mod 1031 (9 bits): X, for X < 512 (see `lgX`)
  -- lane X of a number is its bits 324X .. 324X + 323, for X < xl (see `elimAll`)
  lone : Nat      -- 1 in each lane
  lf18 : Nat      -- F18 in each lane
  lm18 : Nat      -- M18 in each lane
  lm162 : Nat     -- M162 in each lane
  lidaug : Nat    -- IDAUG in each lane
  lguard : Nat    -- bit 162 of each lane
  l15 : Nat       -- 15 in each lane

/-- the functionals X with a.X odd: bit 8X -/
def xsOf (t : KTarget) (a : Nat) : Nat := (t.xs8 >>ₙ (a *ₙ (8 *ₙ t.xl))) &ₙ t.mx8

/-- X for p = 2^(8X), X < 512: the numbers 2^(8X) differ modulo 1031, so a table gives X from the remainder -/
def lgX (t : KTarget) (p : Nat) : Nat := (t.lgXT >>ₙ (9 *ₙ Nat.mod p 1031)) &ₙ 511

/-- k for p = 2^k, k < 512: the numbers 2^k differ modulo 523 -/
def lgB (t : KTarget) (p : Nat) : Nat := (t.lgT >>ₙ (9 *ₙ Nat.mod p 523)) &ₙ 511

/-- the v with v.x odd -/
def oddSet (t : KTarget) (x : Nat) : Nat :=
  ((t.oddLo >>ₙ ((x &ₙ 31) <<ₙ 9)) ^ₙ (t.oddHi >>ₙ ((x >>ₙ 5) <<ₙ 9))) &ₙ ALL

/-! ## The information about a residual -/

structure Elim where
  aug : Nat    -- nine rows: a 9-bit vector and, in bits 9 .. 17, its combination of the input rows
  free : Nat   -- bit 18y: row y is not a pivot row
  piv : Nat    -- bit h: column h has a pivot
  rank : Nat

/-- Gauss-Jordan elimination of the nine rows, columns 8 down to 0.  At the end every pivot column is set in its
pivot row alone, and every other row has a zero vector and a combination in the kernel. -/
def elim (aug : Nat) : Elim :=
  iter (σ := Nat) (β := Elim → Elim) 9 (fun next j e =>
      let h := 8 -ₙ j
      let p := (e.aug >>ₙ h) &ₙ F18
      let q := p &ₙ e.free
      bif q ==ₙ 0 then next (j +ₙ 1) e else
      let lb := q ^ₙ (q &ₙ (q -ₙ 1))
      let row := (e.aug /ₙ lb) &ₙ M18
      next (j +ₙ 1) ⟨e.aug ^ₙ ((p ^ₙ lb) *ₙ row), e.free ^ₙ lb, e.piv |ₙ (1 <<ₙ h), e.rank +ₙ 1⟩)
    (fun _ e => e) 0 ⟨aug, F18, 0, 0⟩

/-! ## The eliminations of all functionals at once

Lane X of a number is its bits 324X .. 324X + 323, as in the residuals.  Lane X holds the nine augmented rows of the
residual of functional X at bits 0 .. 161, as in `elim`.  `elimAll` runs `elim` on all lanes at once, in nine steps
of about twenty operations on the whole number.  Each lane takes the pivot that `elim` takes, so each lane ends with
the rows of `elim`.  Bits 162 .. 323 of a lane are zero: a product below fills at most bits 0 .. 305, and a guard bit
at 162 stops a borrow. -/

/-- the result of an elimination: all lanes, or one lane at bit 0 -/
structure EAll where
  aug : Nat    -- the nine rows of each lane: a 9-bit vector and, in bits 9 .. 17, its combination of the input rows
  free : Nat   -- bit 18y of lane X: row y of lane X is not a pivot row
  sels : Nat   -- bit 18y + h of lane X: row y of lane X is the pivot row of column h

/-- `elim` on all lanes.  In column h, lb has in each lane the bit 18y of the first free row y with bit h, or no bit:
x - 1 changes the lowest bit of each lane, which the guard bit makes nonzero.  The pivot row of each lane goes to row
8 of a product, and from there to the rows that have bit h. -/
def elimAll (t : KTarget) (aug : Nat) : EAll :=
  iter (σ := Nat) (β := EAll → EAll) 9 (fun next j e =>
      let h := 8 -ₙ j
      let p := (e.aug >>ₙ h) &ₙ t.lf18
      let x := (p &ₙ e.free) |ₙ t.lguard
      let lb := (x ^ₙ (x &ₙ (x -ₙ t.lone))) &ₙ t.lf18
      let pv := (((e.aug &ₙ (lb *ₙ M18)) *ₙ F18) >>ₙ 144) &ₙ t.lm18
      next (j +ₙ 1) ⟨e.aug ^ₙ (((p ^ₙ lb) *ₙ M18) &ₙ (pv *ₙ F18)), e.free ^ₙ lb, e.sels |ₙ (lb <<ₙ h)⟩)
    (fun _ e => e) 0 ⟨aug, t.lf18, 0⟩

/-- 2^316 - 1: 2^(324X) = 2^(8X) modulo this number -/
def M316 : Nat := Nat.pow 2 316 -ₙ 1
/-- lanes 0 .. 31 -/
def LOW32 : Nat := Nat.pow 2 10368 -ₙ 1

/-- the rank of each lane at bit 8X.  Bit 144 of the product sums the nine bits of the pivot rows of the lane.  The
remainder modulo 2^316 - 1 moves lane X from bit 324X to bit 8X, for 32 lanes at a time (at most 16 times: xl <= 512).
-/
def rank8 (t : KTarget) (free : Nat) : Nat :=
  iter (σ := Nat) (β := Nat → Nat → Nat) 16 (fun next sh r acc =>
      bif r ==ₙ 0 then acc else
      next (sh +ₙ 256) (r >>ₙ 10368) (acc |ₙ (Nat.mod (r &ₙ LOW32) M316 <<ₙ sh)))
    (fun _ _ acc => acc) 0 ((((t.lf18 ^ₙ free) *ₙ F18) >>ₙ 144) &ₙ t.l15) 0

/-- lane X, for sh = 324X -/
def laneOf (e : EAll) (sh : Nat) : EAll :=
  ⟨(e.aug >>ₙ sh) &ₙ M162, (e.free >>ₙ sh) &ₙ F18, (e.sels >>ₙ sh) &ₙ M162⟩

/-- the lane of a single elimination (for the compiled set-up of the target): the pivot bit of a pivot row is its
only bit in a pivot column -/
def Elim.toLane (e : Elim) : EAll :=
  ⟨e.aug, e.free, e.aug &ₙ ((e.piv *ₙ F18) &ₙ ((F18 ^ₙ e.free) *ₙ 511))⟩

/-- the map v -> x of a fully reduced basis, as sels | combos << 162: row y of `sels` holds the pivot bit of pivot
row y, and row y of `combos` its combination -/
def mapOf (e : EAll) : Nat :=
  let pr := (F18 ^ₙ e.free) *ₙ 511
  e.sels |ₙ (((e.aug >>ₙ 9) &ₙ pr) <<ₙ 162)

/-- x = the sum of the combinations of the pivot rows whose pivot bit v has: for v in the span, the vectors of the
rows give v -/
def applyMap (mp v : Nat) : Nat :=
  let t := ((((v *ₙ F18) &ₙ (mp &ₙ M162)) +ₙ C511) >>ₙ 9) &ₙ F18
  let m := (t *ₙ 511) &ₙ (mp >>ₙ 162)
  let m := m ^ₙ (m >>ₙ 144)
  let m := m ^ₙ (m >>ₙ 72)
  let m := m ^ₙ (m >>ₙ 36)
  let m := m ^ₙ (m >>ₙ 18)
  m &ₙ 511

/-- the vectors orthogonal to the kernel combinations of the free rows: the intersection of the sets {v : v.k = 0}, one
free row at a time (the compiled set-up of the target uses it; `lanesCheck` compares `spaces` with it) -/
def kmask (t : KTarget) (e : EAll) : Nat :=
  iter (σ := Nat) (β := Nat → Nat) 9 (fun next m acc =>
      bif m ==ₙ 0 then acc else
      let lb := m ^ₙ (m &ₙ (m -ₙ 1))
      let o := oddSet t (((e.aug /ₙ lb) >>ₙ 9) &ₙ 511)
      next (m ^ₙ lb) (acc ^ₙ (acc &ₙ o)))
    (fun _ acc => acc) e.free ALL

/-! ### Lanes of 512 bits

Lane i of a number is its bits 512i .. 512i + 511.  `oddAll` gives, in each lane, the set of the v with v.x odd for
the 9-bit vector x in that lane. -/

/-- 1 at bit 512i, for i < 256 -/
def W1 : Nat := (Nat.pow 2 131072 -ₙ 1) /ₙ ALL
/-- the v with bit j: one lane -/
def oj (j : Nat) : Nat :=
  ((Nat.pow 2 (Nat.pow 2 j) -ₙ 1) <<ₙ Nat.pow 2 j) *ₙ (ALL /ₙ (Nat.pow 2 (Nat.pow 2 (j +ₙ 1)) -ₙ 1))
def OJ0 : Nat := oj 0
def OJ1 : Nat := oj 1
def OJ2 : Nat := oj 2
def OJ3 : Nat := oj 3
def OJ4 : Nat := oj 4
def OJ5 : Nat := oj 5
def OJ6 : Nat := oj 6
def OJ7 : Nat := oj 7
def OJ8 : Nat := oj 8

/-- bit j of each lane, and OJj without its j lowest bits (it has none below bit 2^j > j - 1) -/
def W1S1 : Nat := W1 <<ₙ 1
def W1S2 : Nat := W1 <<ₙ 2
def W1S3 : Nat := W1 <<ₙ 3
def W1S4 : Nat := W1 <<ₙ 4
def W1S5 : Nat := W1 <<ₙ 5
def W1S6 : Nat := W1 <<ₙ 6
def W1S7 : Nat := W1 <<ₙ 7
def W1S8 : Nat := W1 <<ₙ 8
def OJS1 : Nat := OJ1 >>ₙ 1
def OJS2 : Nat := OJ2 >>ₙ 2
def OJS3 : Nat := OJ3 >>ₙ 3
def OJS4 : Nat := OJ4 >>ₙ 4
def OJS5 : Nat := OJ5 >>ₙ 5
def OJS6 : Nat := OJ6 >>ₙ 6
def OJS7 : Nat := OJ7 >>ₙ 7
def OJS8 : Nat := OJ8 >>ₙ 8

/-- in each lane, the v with v.x odd, for x in bits 0 .. 8 of the lane: the sum of the sets of the bits of x.  The
product of bit j of each lane (bit 512i + j) with OJj >> j puts the set of bit j into each lane that has bit j: two
operations a bit. -/
def oddAll (x : Nat) : Nat :=
  ((x &ₙ W1) *ₙ OJ0) ^ₙ ((x &ₙ W1S1) *ₙ OJS1) ^ₙ ((x &ₙ W1S2) *ₙ OJS2) ^ₙ ((x &ₙ W1S3) *ₙ OJS3) ^ₙ
  ((x &ₙ W1S4) *ₙ OJS4) ^ₙ ((x &ₙ W1S5) *ₙ OJS5) ^ₙ ((x &ₙ W1S6) *ₙ OJS6) ^ₙ ((x &ₙ W1S7) *ₙ OJS7) ^ₙ
  ((x &ₙ W1S8) *ₙ OJS8)

/-- bit 1006y for y < 9: in r * SPREAD9, row y of r (bits 18y .. 18y + 17) goes to bits 1024y .. 1024y + 17, the start
of lane 2y; in r * SPREAD9O, to the start of lane 2y + 1.  The nine copies of r do not overlap, and no other row
reaches bits 9 .. 17 of lane 2y or 2y + 1. -/
def SPREAD9 : Nat := (Nat.pow 2 9054 -ₙ 1) /ₙ (Nat.pow 2 1006 -ₙ 1)
def SPREAD9O : Nat := SPREAD9 <<ₙ 512
/-- 511 in lanes 0 .. 31 -/
def L511x32 : Nat := 511 *ₙ ((Nat.pow 2 16384 -ₙ 1) /ₙ ALL)

/-- in lane 2y: the combination of row y of er (its bits 9 .. 17) if row y is free, else 0; in lane 2y + 1: that of
row y of ec -/
def kvecs (er ec : EAll) : Nat :=
  ((((er.aug &ₙ (er.free *ₙ M18)) *ₙ SPREAD9) |ₙ ((ec.aug &ₙ (ec.free *ₙ M18)) *ₙ SPREAD9O)) >>ₙ 9) &ₙ L511x32

/-- the column space (bits 0 .. 511) and the row space (bits 512 .. 1023) of a residual, from the eliminations of its
rows (er) and of its columns (ec): `kmask` of both, with no loop.  The kernel combinations of er go to the even lanes
0 .. 16, those of ec to the odd lanes 1 .. 17.  `oddAll` gives the v with v.k odd for each of them (none for k = 0).
A fold of 32 lanes gives the union of the even lanes in lane 0, and that of the odd lanes in lane 1.  A space is the
complement of its union. -/
def spaces (er ec : EAll) : Nat :=
  let o := oddAll (kvecs er ec)
  let o := o |ₙ (o >>ₙ 8192)
  let o := o |ₙ (o >>ₙ 4096)
  let o := o |ₙ (o >>ₙ 2048)
  let o := o |ₙ (o >>ₙ 1024)
  (o &ₙ M1024) ^ₙ M1024

/-- the information about a residual from the eliminations of its columns (ec) and of its rows (er): bits 0 .. 511
the column space, 512 .. 1023 the row space, 1024 .. 1347 the map b -> x with Res x = b, 1348 .. 1671 the map c -> y
with y^T Res = c^T -/
def infoOf (ec er : EAll) : Nat :=
  spaces er ec |ₙ (mapOf ec <<ₙ 1024) |ₙ (mapOf er <<ₙ 1348)

/-- `infoOf` with `kmask` (the compiled set-up of the target) -/
def infoOfK (t : KTarget) (ec er : EAll) : Nat :=
  kmask t er |ₙ (kmask t ec <<ₙ 512) |ₙ (mapOf ec <<ₙ 1024) |ₙ (mapOf er <<ₙ 1348)

/-- the new information of the functionals of the mask (bit 8X), from the eliminations of all lanes -/
def infoLanes (t : KTarget) (ec er : EAll) : Nat → Nat → Nat :=
  iter (σ := Nat) (β := Nat → Nat) 512 (fun next m info =>
      bif m ==ₙ 0 then info else
      let lb := m ^ₙ (m &ₙ (m -ₙ 1))
      let x := lgX t lb
      let sl := 324 *ₙ x
      let sh := x <<ₙ 11
      let nw := infoOf (laneOf ec sl) (laneOf er sl)
      next (m ^ₙ lb) (info ^ₙ ((((info >>ₙ sh) &ₙ M2048) ^ₙ nw) <<ₙ sh)))
    (fun _ info => info)

/-! ## A node of the search -/

structure KNode where
  res : Nat
  u : Nat       -- u(X) at bit 8X: the unassigned terms with X(a_l) = 1
  rk : Nat      -- the rank of Res(X) at bit 8X
  info : Nat    -- the information of Res(X) at bit 2048X; current for the tight and the slack functionals not stale
  tight : Nat   -- bit 8X: u(X) = rank
  slack : Nat   -- bit 8X: u(X) = rank + 1
  stale : Nat   -- bit 8X: a tight or slack functional whose information is not current (see `refresh`)
  ec : EAll     -- the elimination of the columns of all lanes
  er : EAll     -- the elimination of the rows of all lanes
  prk : Nat     -- the ranks of the parent at bit 8X (the root: its own ranks); see `certCheck`
  la : Nat      -- the last assignment (a, b, c), which made this node from its parent (the root: 0, 0, 0)
  lb : Nat
  lc : Nat

/-- the eliminations of the root: its information is current, so no count reads them -/
def E0 : EAll := ⟨0, 0, 0⟩

/-- a node; the functionals that are neither tight nor slack leave the stale set, as no count reads them.  (A
functional becomes tight or slack only when an assignment changes its residual, and then it is stale again.) -/
def mkNode (t : KTarget) (res u rk info stale : Nat) (ec er : EAll) (prk la lb lc : Nat) : KNode :=
  let e := u ^ₙ rk
  let e1 := u ^ₙ (rk +ₙ t.l8)
  let tight := (t.h8 ^ₙ ((e +ₙ t.c127) &ₙ t.h8)) >>ₙ 7
  let slack := (t.h8 ^ₙ ((e1 +ₙ t.c127) &ₙ t.h8)) >>ₙ 7
  ⟨res, u, rk, info, tight, slack, stale &ₙ (tight |ₙ slack), ec, er, prk, la, lb, lc⟩

/-- the node after the assignment (b, c) to a term with first factor a.  The residuals of the functionals X with a.X
odd change.  One elimination of the columns of all lanes gives their new ranks.  Their information is stale: a count
that reads it computes it (`refresh`), from that elimination and one of the rows of all lanes.  The kernel computes
a field only when something reads it, so a dead node with a certificate (`certCheck`) computes no elimination. -/
def child (t : KTarget) (nd : KNode) (a b c : Nat) : KNode :=
  let res := nd.res ^ₙ (pat b c *ₙ walsh a 324 t.k)
  let xs := xsOf t a
  let ec := elimAll t (((res >>ₙ 162) &ₙ t.lm162) |ₙ t.lidaug)
  mkNode t res (nd.u -ₙ xs) (nd.rk ^ₙ ((nd.rk ^ₙ rank8 t ec.free) &ₙ (xs *ₙ 255))) nd.info (nd.stale |ₙ xs) ec
    (elimAll t ((res &ₙ t.lm162) |ₙ t.lidaug)) nd.rk a b c

/-- the node with the information of the tight and the slack functionals of the term with first factor a current.
The search passes the node on, so each node computes the information of a functional at most once, and only if a
count reads it. -/
def refresh (t : KTarget) (nd : KNode) (a : Nat) : KNode :=
  let m := xsOf t a &ₙ nd.stale
  bif m ==ₙ 0 then nd else
  ⟨nd.res, nd.u, nd.rk, infoLanes t nd.ec nd.er m nd.info, nd.tight, nd.slack, nd.stale ^ₙ m, nd.ec, nd.er, nd.prk,
    nd.la, nd.lb, nd.lc⟩

/-! ## Candidate pairs

Lane i of a number is now its bits 512i .. 512i + 511, for i < 256.  A term has at most xl/2 <= 256 functionals.  In a
count, its tight functionals take lanes 0 .. nt-1, its slack functionals lanes nt .. nt+ns-1, and lanes nt+ns .. nl-1
are full, for nl = 32 (or the next power of two, if nt + ns > 32).  For a value b, one computation on these lanes
gives the set of the c that pair with b (`pairSet`). -/

def WF18 : Nat := W1 *ₙ F18
def WC511 : Nat := W1 *ₙ C511
def WM162 : Nat := W1 *ₙ M162
def W511 : Nat := W1 *ₙ 511
def WALL : Nat := W1 *ₙ ALL

/-- the tight and the slack functionals of a term -/
structure Gath where
  c0 : Nat   -- the intersection of the row spaces of the tight functionals
  bl : Nat   -- the intersection of their column spaces
  tb : Nat   -- tight functional i: its map b -> x in lane i
  tc : Nat   -- its map c -> y in lane i
  nt : Nat
  sc : Nat   -- slack functional i: its column space in lane nt + i
  sr : Nat   -- its row space in lane nt + i
  ns : Nat

def gatherT (t : KTarget) (info : Nat) : Nat → Gath → Gath :=
  iter (σ := Nat) (β := Gath → Gath) 512 (fun next m g =>
      bif m ==ₙ 0 then g else
      let lb := m ^ₙ (m &ₙ (m -ₙ 1))
      let e := (info >>ₙ (lgX t lb <<ₙ 11)) &ₙ M2048
      let sh := 512 *ₙ g.nt
      next (m ^ₙ lb) ⟨g.c0 &ₙ (e >>ₙ 512), g.bl &ₙ e, g.tb |ₙ (((e >>ₙ 1024) &ₙ M324) <<ₙ sh),
        g.tc |ₙ (((e >>ₙ 1348) &ₙ M324) <<ₙ sh), g.nt +ₙ 1, g.sc, g.sr, g.ns⟩)
    (fun _ g => g)

def gatherS (t : KTarget) (info : Nat) : Nat → Gath → Gath :=
  iter (σ := Nat) (β := Gath → Gath) 512 (fun next m g =>
      bif m ==ₙ 0 then g else
      let lb := m ^ₙ (m &ₙ (m -ₙ 1))
      let e := (info >>ₙ (lgX t lb <<ₙ 11)) &ₙ M1024
      let sh := 512 *ₙ (g.nt +ₙ g.ns)
      next (m ^ₙ lb) ⟨g.c0, g.bl, g.tb, g.tc, g.nt, g.sc |ₙ ((e &ₙ ALL) <<ₙ sh), g.sr |ₙ ((e >>ₙ 512) <<ₙ sh),
        g.ns +ₙ 1⟩)
    (fun _ g => g)

/-- the term with first factor a: its tight functionals, then its slack ones, in increasing order -/
def gather (t : KTarget) (nd : KNode) (a : Nat) : Gath :=
  let xs := xsOf t a
  gatherS t nd.info (xs &ₙ nd.slack) (gatherT t nd.info (xs &ₙ nd.tight) ⟨ALL, ALL, 0, 0, 0, 0, 0, 0⟩)

/-- a count from one side: from b (maps b -> x; a column space leaves b free, else the row space restricts c), or
from c (maps c -> y; a row space leaves c free, else the column space restricts b) -/
structure Side where
  nl : Nat     -- the number of lanes
  f18 : Nat    -- F18 in lanes 0 .. nt-1
  c511 : Nat   -- C511 in lanes 0 .. nt-1
  sels : Nat   -- lane i < nt: the pivot bits of the map of tight functional i
  combs : Nat  -- lane i < nt: the combinations of its pivot rows
  test : Nat   -- lane nt + i: the values of this side that slack functional i leaves free
  restr : Nat  -- lane nt + i: the values of the other side that it allows otherwise
  pad : Nat    -- lanes nt + ns .. nl-1 full
  s0 : Nat     -- the values of the other side

/-- the smallest power of two that is at least n, for n <= 512 (1 for n = 0) -/
def pow2Above (n : Nat) : Nat :=
  let m := n -ₙ 1
  let m := m |ₙ (m >>ₙ 1)
  let m := m |ₙ (m >>ₙ 2)
  let m := m |ₙ (m >>ₙ 4)
  (m |ₙ (m >>ₙ 8)) +ₙ 1

def mkSide (g : Gath) (maps test restr s0 : Nat) : Side :=
  let n := g.nt +ₙ g.ns
  let nl := bif n ≤ₙ 32 then 32 else pow2Above n
  let mt := Nat.pow 2 (512 *ₙ g.nt) -ₙ 1
  ⟨nl, WF18 &ₙ mt, WC511 &ₙ mt, maps &ₙ WM162, (maps >>ₙ 162) &ₙ WM162, test, restr,
    ((WALL &ₙ (Nat.pow 2 (512 *ₙ nl) -ₙ 1)) >>ₙ (512 *ₙ n)) <<ₙ (512 *ₙ n), s0⟩

/-- the intersection of lanes 0 .. 31, in lane 0 -/
def fold32 (p : Nat) : Nat :=
  let p := p &ₙ (p >>ₙ 8192)
  let p := p &ₙ (p >>ₙ 4096)
  let p := p &ₙ (p >>ₙ 2048)
  let p := p &ₙ (p >>ₙ 1024)
  (p &ₙ (p >>ₙ 512)) &ₙ ALL

/-- the intersection of lanes 0 .. nl-1, in lane 0 -/
def foldLanes (nl p : Nat) : Nat :=
  bif nl ==ₙ 32 then fold32 p else
  iter (σ := Nat) (β := Nat → Nat) 9 (fun next h p =>
      bif h ==ₙ 0 then p &ₙ ALL else next (h >>ₙ 1) (p &ₙ (p >>ₙ (512 *ₙ h))))
    (fun _ p => p &ₙ ALL) (nl >>ₙ 1) p

/-- the values of the other side that pair with the value v of this side: for each tight functional, the c with c.x
odd for x = map v (`applyMap` in each lane); for each slack functional that does not leave v free, its restriction -/
def pairSet (sd : Side) (v : Nat) : Nat :=
  let t := ((((v *ₙ sd.f18) &ₙ sd.sels) +ₙ sd.c511) >>ₙ 9) &ₙ WF18
  let m := (t *ₙ 511) &ₙ sd.combs
  let m := m ^ₙ (m >>ₙ 144)
  let m := m ^ₙ (m >>ₙ 72)
  let m := m ^ₙ (m >>ₙ 36)
  let m := m ^ₙ (m >>ₙ 18)
  let p := oddAll (m &ₙ W511) |ₙ sd.restr |ₙ (((sd.test >>ₙ v) &ₙ W1) *ₙ ALL) |ₙ sd.pad
  foldLanes sd.nl p &ₙ sd.s0

/-- the count from one side: for every value of the set `bits`, the number of values of the other side it pairs
with -/
def cntV (t : KTarget) (sd : Side) (cap : Nat) : Nat → Nat → Nat :=
  iter (σ := Nat) (β := Nat → Nat) 512 (fun next bits tot =>
      bif bits ==ₙ 0 then tot else
      let lb := bits ^ₙ (bits &ₙ (bits -ₙ 1))
      let tot := tot +ₙ pop512 (pairSet sd (lgB t lb))
      bif cap <ₙ tot then tot else next (bits ^ₙ lb) tot)
    (fun _ tot => tot)

/-- the count for cap 0: 1 if some value of the set `bits` pairs with some value of the other side, else 0 -/
def anyV (t : KTarget) (sd : Side) : Nat → Nat :=
  iter (σ := Nat) (β := Nat) 512 (fun next bits =>
      bif bits ==ₙ 0 then 0 else
      let lb := bits ^ₙ (bits &ₙ (bits -ₙ 1))
      bif pairSet sd (lgB t lb) ==ₙ 0 then next (bits ^ₙ lb) else 1)
    (fun _ => 0)

/-- the number of candidate pairs of a term as his program counts them (c = 0 is counted when no functional is
tight); exact when at most cap, some number above cap otherwise -/
def countPairs (t : KTarget) (g : Gath) (cap : Nat) (symB : Bool) : Nat :=
  let bl := g.bl ^ₙ (g.bl &ₙ 1)
  let bl := bif symB then bl &ₙ t.orbitMin else bl
  let nb := pop512 bl
  bif nb ==ₙ 0 then 0 else
  let nc := pop512 g.c0
  bif !(g.nt ==ₙ 0) && (nc ==ₙ 1) then 0 else
  let fromB := nb ≤ₙ nc
  let sd := bif fromB then mkSide g g.tb g.sc g.sr g.c0 else mkSide g g.tc g.sr g.sc bl
  let bits := bif fromB then bl else g.c0
  bif cap ==ₙ 0 then anyV t sd bits else cntV t sd cap bits 0

/-- the count of the term with first factor a, and the node with the information of its functionals current -/
def count (t : KTarget) (nd : KNode) (a cap : Nat) (symB : Bool) : Nat × KNode :=
  let nd := refresh t nd a
  (countPairs t (gather t nd a) cap symB, nd)

/-- the c of the set `bits` as pairs b << 9 | c, 18 bits each, after the n pairs of `ls` -/
def pushC (t : KTarget) (b : Nat) : Nat → Nat → Nat → Nat × Nat :=
  iter (σ := Nat) (β := Nat → Nat → Nat × Nat) 512 (fun next bits ls n =>
      bif bits ==ₙ 0 then (ls, n) else
      let lb := bits ^ₙ (bits &ₙ (bits -ₙ 1))
      next (bits ^ₙ lb) (ls |ₙ (((b <<ₙ 9) |ₙ lgB t lb) <<ₙ (18 *ₙ n))) (n +ₙ 1))
    (fun _ ls n => (ls, n))

def listV (t : KTarget) (sd : Side) : Nat → Nat → Nat → Nat × Nat :=
  iter (σ := Nat) (β := Nat → Nat → Nat × Nat) 512 (fun next bits ls n =>
      bif bits ==ₙ 0 then (ls, n) else
      let lb := bits ^ₙ (bits &ₙ (bits -ₙ 1))
      let b := lgB t lb
      let p := pushC t b (pairSet sd b) ls n
      next (bits ^ₙ lb) p.1 p.2)
    (fun _ ls n => (ls, n))

/-- the candidate pairs of a term, c nonzero, in the order of Kern.lean: b increasing, then c increasing -/
def listPairs (t : KTarget) (g : Gath) (symB : Bool) : Nat × Nat :=
  let bl := g.bl ^ₙ (g.bl &ₙ 1)
  let bl := bif symB then bl &ₙ t.orbitMin else bl
  listV t (mkSide g g.tb g.sc g.sr (g.c0 ^ₙ (g.c0 &ₙ 1))) bl 0 0

/-! ## An instance -/

structure KLeaf where
  r : Nat
  fa : Nat      -- the first factor of term l at bit 9l
  tba : Nat     -- the terms by first factor: bit l of entry a (32 bits) at bit 32a + l
  single : Nat  -- bit l: no other term has the first factor of term l
  u : Nat       -- u(X) at bit 8X

def faOf (lf : KLeaf) (l : Nat) : Nat := (lf.fa >>ₙ (9 *ₙ l)) &ₙ 511
/-- the terms with the first factor of term l -/
def gmOf (lf : KLeaf) (l : Nat) : Nat := (lf.tba >>ₙ (32 *ₙ faOf lf l)) &ₙ 4294967295
/-- the first term with the first factor of term l -/
def grpOf (lf : KLeaf) (l : Nat) : Nat := let g := gmOf lf l; lg (g ^ₙ (g &ₙ (g -ₙ 1)))
def isSingle (lf : KLeaf) (l : Nat) : Bool := (lf.single >>ₙ l) &ₙ 1 ==ₙ 1

def load (t : KTarget) (r fa : Nat) : KLeaf :=
  let p := iter (σ := Nat) (β := Nat → Nat → Nat × Nat) r (fun next l tba u =>
      let a := (fa >>ₙ (9 *ₙ l)) &ₙ 511
      next (l +ₙ 1) (tba |ₙ (1 <<ₙ (32 *ₙ a +ₙ l))) (u +ₙ xsOf t a))
    (fun _ tba u => (tba, u)) 0 0 0
  let single := iter (σ := Nat) (β := Nat → Nat) r (fun next l s =>
      let g := (p.1 >>ₙ (32 *ₙ ((fa >>ₙ (9 *ₙ l)) &ₙ 511))) &ₙ 4294967295
      next (l +ₙ 1) (bif g &ₙ (g -ₙ 1) ==ₙ 0 then s |ₙ (1 <<ₙ l) else s))
    (fun _ s => s) 0 0
  ⟨r, fa, p.1, single, p.2⟩

/-- is some rank of T(X) larger than u(X)?  (his "hyperplane fail": no search) -/
def hpFail (t : KTarget) (u : Nat) : Bool := !((((u |ₙ t.h8) -ₙ t.rk0) &ₙ t.h8) ==ₙ t.h8)

/-! ## Certificates of emptiness

A dead node can carry a certificate that the term of its hint has no candidate pair.  The kernel checks it from the
residual of the node, its u, the ranks of its parent and the last assignment.  So the node computes no elimination
and no information: the kernel computes a field of a node only when something reads it.

The lemma: for a matrix R and vectors b, c, rank(R + b c^T) < rank R if and only if b is in the column space of R, c
is in its row space, and c.x = 1 for an x with R x = b (any such x gives the same c.x).  If b is not in the column
space, or c not in the row space, the rank does not drop; if neither is, it grows by 1.

Let the term have first factor a, and let X be a functional with a.X odd.  The term is one of the u(X) unassigned
terms with X(a_l) = 1.  If rank Res(X) >= u(X), a completion that gives the pair (b, c) to the term leaves u(X) - 1
terms for Res(X) + b c^T, so its rank drops: b is in the column space of Res(X), c in its row space, and c.x = 1
for every x with Res(X) x = b.  A certificate uses such functionals only (`certFuncs` checks rank Res(X) >= u(X)).
From the side of b it has, in lanes of 512 bits:

- lanes E: vectors w with w^T Res(X) = 0.  Then w.b = 0.  The values b that no E lane excludes form the set B; b = 0
  is not a value (the search takes b nonzero).
- one group of 4 lanes for each value v of B: lanes P with x and Res(X) x = v, an odd number of them, and lanes K
  with k and Res(Y) k = 0, so c.k = 0.  The vectors of a group sum to 0.  A pair (v, c) would give 1 = c.(the sum of
  the P lanes) = c.(the sum of the K lanes) = 0.
- linear: the groups belong to a basis of B, one value each, and have one shape (the same functionals and kinds in
  the same places).  The sum of the groups of some basis values refutes the sum of these values.  The values have
  strictly increasing highest bits, so they are independent; B and 0 form a space of 2^G elements, so they span it.

From the side of c the certificate is the same with the transposes: lanes E with Res(X) k = 0 exclude values c, and
the groups refute each value c.  c = 0 is no value: c.x = 1 for a tight functional.

rank Res(X) >= u(X) needs no elimination at the node.  Let p be the parent, and d = u_p(X) - rank_p(X) >= 0.  If the
last assignment (a_p, b_p, c_p) does not change Res(X), the node has the rank and u of the parent: d = 0 is needed.
If it changes Res(X) to Res_p(X) + b_p c_p^T, u drops by 1 and the rank changes by at most 1.  So d = 0 is enough;
d = 1 needs a rank that does not drop, d = 2 a rank that grows.  Witness lanes show this from the residual of the node:
- Wb1: w^T Res(X) = c_p^T and w.b_p = 1: then w^T Res_p(X) = 0, so b_p is not in the column space of the parent;
- Wc1: Res(X) k = b_p and c_p.k = 1: c_p is not in the row space of the parent;
- Wc0 and Wb0 together: Res(X) x = b_p with c_p.x = 0, and y^T Res(X) = c_p^T with y.b_p = 0: then b_p and c_p are
  in the spaces of the parent, and c_p.x = 0.
The rank does not drop with Wb1, Wc1, or Wc0 and Wb0; it grows with Wb1 and Wc1.  The root of a leaf has itself as
its parent and no last assignment (a_p = 0): d = 0 is needed.

The record of a certificate in the stream of a leaf, from bit 0: 1; the side (0: b, 1: c); nf (6 bits); m, the
number of lanes (6 bits); G, the number of groups (4 bits); linear (1 bit); the values of the groups (9 bits each);
the vectors of the lanes (9 bits each); five masks of m bits: the lanes P, Wb1, Wc1, Wb0, Wc0; and for each functional,
X (9 bits) and the mask of its lanes (m bits).  Lanes 0 .. 4G-1 are the groups (the lanes that are not P are K), and
the lanes after them that are not witness lanes are E.  A record 0 (one bit) asks for the count. -/

/-- 1 at bit 512i, for i < 32 -/
def W32 : Nat := (Nat.pow 2 16384 -ₙ 1) /ₙ ALL
/-- bit 511j for j < 32: in x * SPR1, bit i of x (i < 32) goes to bit 512i, and no other bit reaches bit 512j -/
def SPR1 : Nat := (Nat.pow 2 16352 -ₙ 1) /ₙ (Nat.pow 2 511 -ₙ 1)
/-- bit 503j for j < 32: in x * SPR9, bits 9i .. 9i + 8 of x go to bits 512i .. 512i + 8; the copies do not overlap -/
def SPR9 : Nat := (Nat.pow 2 16096 -ₙ 1) /ₙ (Nat.pow 2 503 -ₙ 1)
/-- F18 in lanes 0 .. 31 -/
def F18x32 : Nat := W32 *ₙ F18
/-- bits 0, 512, 1024, 1536: the four lanes of a group -/
def BLK4 : Nat := (Nat.pow 2 2048 -ₙ 1) /ₙ ALL
/-- 511 in the first lane of each group: lanes 0, 4, .., 28 -/
def BLK511 : Nat := 511 *ₙ ((Nat.pow 2 16384 -ₙ 1) /ₙ (Nat.pow 2 2048 -ₙ 1))

/-- bit i of x at bit 512i, for i < 32 -/
def spread1 (x : Nat) : Nat := (x *ₙ SPR1) &ₙ W32
/-- bits 9i .. 9i + 8 of x in lane i, for i < 32 -/
def spread9 (x : Nat) : Nat := (x *ₙ SPR9) &ₙ L511x32

/-- lane i of rr holds nine rows of 18 bits (bits 0 .. 161), lane i of v a 9-bit vector: in lane i, the sum of the
rows y with bit y of the vector.  Rows hold the rows of a residual (then the sum is v^T R) or its columns (R v). -/
def lanesTimes (rr v : Nat) : Nat :=
  let m := rr &ₙ (((v *ₙ MAG17) &ₙ F18x32) *ₙ 511)
  let m := m ^ₙ (m >>ₙ 144)
  let m := m ^ₙ (m >>ₙ 72)
  let m := m ^ₙ (m >>ₙ 36)
  let m := m ^ₙ (m >>ₙ 18)
  m &ₙ L511x32

/-- the parity of bits 0 .. 15 of each lane, at the start of the lane -/
def lanesParity (x : Nat) : Nat :=
  let x := x ^ₙ (x >>ₙ 1)
  let x := x ^ₙ (x >>ₙ 2)
  let x := x ^ₙ (x >>ₙ 4)
  let x := x ^ₙ (x >>ₙ 8)
  x &ₙ W32

/-- the union of the sets in lanes 0 .. 31, in lane 0 -/
def unionLanes (p : Nat) : Nat :=
  let p := p |ₙ (p >>ₙ 8192)
  let p := p |ₙ (p >>ₙ 4096)
  let p := p |ₙ (p >>ₙ 2048)
  let p := p |ₙ (p >>ₙ 1024)
  (p |ₙ (p >>ₙ 512)) &ₙ ALL

/-- all bits below the highest bit of v < 512, and that bit -/
def smear9 (v : Nat) : Nat :=
  let v := v |ₙ (v >>ₙ 1)
  let v := v |ₙ (v >>ₙ 2)
  let v := v |ₙ (v >>ₙ 4)
  v |ₙ (v >>ₙ 8)

/-- the functionals of a certificate, as `certFuncs` reads them -/
structure CF where
  err : Nat   -- 0 if every functional so far passes
  rr : Nat    -- lane i: the residual of the functional of lane i (rows in bits 0 .. 161, columns in 162 .. 323)
  cnt : Nat   -- the sum of the lane masks
  orr : Nat   -- their union
  used : Nat  -- bit 8X for each functional X

/-- the nf functionals of a certificate, w = 9 + m bits each from the start of fl (wm = 2^w - 1): X and the mask of
its lanes.  Each must have rank Res(X) >= u(X): dd holds d = u_p(X) - rank_p(X) at bit 8X (see the start of this
section), xp has bit 8X if the last assignment changed Res(X), and the witness masks give the bonus.  Its residual
fills its lanes.  The tests add to an error number with native operations only: 1 - (1 - x) is 1 for x > 0 and 0
for x = 0, and d - bonus is 0 exactly when d <= bonus. -/
def certFuncs (nd : KNode) (dd xp w wm wb1 wc1 wb0 wc0 : Nat) : Nat → Nat → CF → CF :=
  fun nf => iter (σ := Nat) (β := CF → CF) nf (fun next fl f =>
      let e := fl &ₙ wm
      let x := e &ₙ 511
      let cm := e >>ₙ 9
      let s8 := 8 *ₙ x
      let hb1 := 1 -ₙ (1 -ₙ (cm &ₙ wb1))
      let hc1 := 1 -ₙ (1 -ₙ (cm &ₙ wc1))
      next (fl >>ₙ w) ⟨f.err |ₙ (((dd >>ₙ s8) &ₙ 255) -ₙ ((xp >>ₙ s8) &ₙ 1) *ₙ
          ((1 -ₙ (1 -ₙ (hb1 +ₙ hc1 +ₙ (cm &ₙ wb0) *ₙ (cm &ₙ wc0)))) +ₙ hb1 *ₙ hc1)),
        f.rr |ₙ (((nd.res >>ₙ (324 *ₙ x)) &ₙ M324) *ₙ spread1 cm), f.cnt +ₙ cm, f.orr |ₙ cm, f.used |ₙ (1 <<ₙ s8)⟩)
    (fun _ f => f)

/-- the groups of a certificate, as `certGroups` reads them -/
structure CG where
  err : Nat
  exp : Nat    -- the value of group k in its lanes P (lanes 4k .. 4k+3)
  vals : Nat   -- the value of group k in lane 4k
  prev : Nat   -- the value of the last group

/-- the values of the G groups (9 bits each from bit 19 of rec): each in the set B (bs), in increasing order (with
lin = 1: with increasing highest bits); pl: the lanes P (bit 512i) -/
def certGroups (rec bs pl lin : Nat) : Nat → CG → CG :=
  fun g => iter (σ := Nat) (β := CG → CG) g (fun next k s =>
      let v := (rec >>ₙ (19 +ₙ 9 *ₙ k)) &ₙ 511
      let sh := 2048 *ₙ k
      next (k +ₙ 1) ⟨s.err |ₙ (1 -ₙ ((bs >>ₙ v) &ₙ 1)) |ₙ (((s.prev |ₙ (lin *ₙ smear9 s.prev)) +ₙ 1) -ₙ v),
        s.exp |ₙ ((((pl >>ₙ sh) &ₙ BLK4) *ₙ v) <<ₙ sh), s.vals |ₙ (v <<ₙ sh), v⟩)
    (fun _ s => s) 0

/-- the length in bits of the record at the start of cs (a certificate; see above) -/
def certLen (cs : Nat) : Nat :=
  let nf := (cs >>ₙ 2) &ₙ 63
  let m := (cs >>ₙ 8) &ₙ 63
  let g := (cs >>ₙ 14) &ₙ 15
  19 +ₙ 9 *ₙ g +ₙ 14 *ₙ m +ₙ nf *ₙ (9 +ₙ m)

/-- the last tests of a certificate (see `certCheck`): 0 if all pass.  f: the functionals; s: the groups; v: the
vectors; bs: the values that the lanes E leave; rowsM, colsM: the lanes that use the rows or the columns of their
residual (M162 in each); grs: the lanes of the groups, wbs, wcs: the witness lanes of rows and of columns, wb1c: the
witness lanes with an odd parity (bit 512i); target: the number of values that B must have -/
def certTests (nd : KNode) (f : CF) (s : CG) (v bs rowsM colsM grs wbs wcs wb1c target lin g : Nat) : Nat :=
  let rr := (f.rr &ₙ rowsM) |ₙ ((f.rr >>ₙ 162) &ₙ colsM)
  let rg := rr &ₙ (grs *ₙ M162)
  let x4 := v &ₙ (grs *ₙ 511)
  let x4 := x4 ^ₙ (x4 >>ₙ 512)
  let x4 := x4 ^ₙ (x4 >>ₙ 1024)
  let e4 := s.exp ^ₙ (s.exp >>ₙ 512)
  let e4 := e4 ^ₙ (e4 >>ₙ 1024)
  (lanesTimes rr v ^ₙ (s.exp |ₙ (wbs *ₙ nd.lc) |ₙ (wcs *ₙ nd.lb))) |ₙ
  (lanesParity (v &ₙ ((wbs *ₙ nd.lb) |ₙ (wcs *ₙ nd.lc))) ^ₙ wb1c) |ₙ
  (x4 &ₙ BLK511) |ₙ ((e4 &ₙ BLK511) ^ₙ s.vals) |ₙ (pop512 bs ^ₙ target) |ₙ
  (lin *ₙ (rg ^ₙ ((rg &ₙ (Nat.pow 2 2048 -ₙ 1)) *ₙ ((Nat.pow 2 (2048 *ₙ g) -ₙ 1) /ₙ (Nat.pow 2 2048 -ₙ 1)))))

/-- does the certificate rec show that the term with first factor a has no candidate pair at the node?  (Without the
symmetry of the root: the caller checks that.) -/
def certCheck (t : KTarget) (nd : KNode) (a rec : Nat) : Bool :=
  let side := (rec >>ₙ 1) &ₙ 1
  let nf := (rec >>ₙ 2) &ₙ 63
  let m := (rec >>ₙ 8) &ₙ 63
  let g := (rec >>ₙ 14) &ₙ 15
  let lin := (rec >>ₙ 18) &ₙ 1
  let oV := 19 +ₙ 9 *ₙ g
  let oM := oV +ₙ 9 *ₙ m
  let mm := Nat.pow 2 m -ₙ 1
  let pm := (rec >>ₙ oM) &ₙ mm
  let wb1 := (rec >>ₙ (oM +ₙ m)) &ₙ mm
  let wc1 := (rec >>ₙ (oM +ₙ 2 *ₙ m)) &ₙ mm
  let wb0 := (rec >>ₙ (oM +ₙ 3 *ₙ m)) &ₙ mm
  let wc0 := (rec >>ₙ (oM +ₙ 4 *ₙ m)) &ₙ mm
  let gr := Nat.pow 2 (4 *ₙ g) -ₙ 1
  let wl := wb1 |ₙ wc1 |ₙ wb0 |ₙ wc0
  let el := mm ^ₙ gr ^ₙ wl
  let wbs := spread1 (wb1 |ₙ wb0)
  let rowsM := (bif side ==ₙ 0 then spread1 el |ₙ wbs else spread1 gr |ₙ wbs) *ₙ M162
  let rep := gr /ₙ 15
  let w := 9 +ₙ m
  let xp := xsOf t nd.la
  let f := certFuncs nd ((nd.u +ₙ xp) -ₙ nd.prk) xp w (Nat.pow 2 w -ₙ 1) wb1 wc1 wb0 wc0 nf (rec >>ₙ (oM +ₙ 5 *ₙ m))
    ⟨0, 0, 0, 0, 0⟩
  let v := spread9 ((rec >>ₙ oV) &ₙ (Nat.pow 2 (9 *ₙ m) -ₙ 1))
  let bs := (ALL ^ₙ 1) ^ₙ ((ALL ^ₙ 1) &ₙ unionLanes (oddAll (v &ₙ (spread1 el *ₙ 511))))
  let s := certGroups rec bs (spread1 pm) lin g ⟨0, 0, 0, 0⟩
  (f.err |ₙ s.err |ₙ (1 -ₙ nf) |ₙ (m -ₙ 32) |ₙ ((4 *ₙ g) -ₙ m) |ₙ (g -ₙ 8) |ₙ (wl &ₙ gr) |ₙ
    ((wb1 +ₙ wc1 +ₙ wb0 +ₙ wc0) ^ₙ wl) |ₙ ((pm &ₙ gr) ^ₙ pm) |ₙ (lin *ₙ (pm ^ₙ ((pm &ₙ 15) *ₙ rep))) |ₙ
    (f.cnt ^ₙ mm) |ₙ (f.orr ^ₙ mm) |ₙ (f.used ^ₙ (f.used &ₙ xsOf t a)) |ₙ
    certTests nd f s v bs rowsM ((spread1 mm *ₙ M162) ^ₙ rowsM) (spread1 gr) wbs (spread1 (wc1 |ₙ wc0))
      (spread1 (wb1 |ₙ wc1)) (bif lin ==ₙ 1 then Nat.pow 2 g -ₙ 1 else g) lin g) ==ₙ 0

/-! ## The depth-first search -/

/-- the dead-node test over the unassigned terms: 0 when every term has a candidate, l + 1 for the first term l
without one; and the node, which the counts pass on -/
def deadScan (t : KTarget) (nd : KNode) (lf : KLeaf) (assigned k : Nat) (symScan : Bool) : Nat × KNode :=
  iter (σ := Nat) (β := Nat → KNode → Nat × KNode) lf.r (fun next l seen nd =>
      bif (assigned >>ₙ l) &ₙ 1 ==ₙ 1 then next (l +ₙ 1) seen nd else
      bif symScan then
        bif isSingle lf l then
          let c := count t nd (faOf lf l) 0 true
          bif c.1 ==ₙ 0 then (l +ₙ 1, c.2) else next (l +ₙ 1) seen c.2
        else next (l +ₙ 1) seen nd
      else
        let g := grpOf lf l
        bif ((seen >>ₙ g) &ₙ 1 ==ₙ 1) || (l ==ₙ k) then next (l +ₙ 1) seen nd else
        let c := count t nd (faOf lf l) 0 false
        bif c.1 ==ₙ 0 then (l +ₙ 1, c.2) else next (l +ₙ 1) (seen |ₙ (1 <<ₙ g)) c.2)
    (fun _ _ nd => (0, nd)) 0 0 nd

/-- the first term alone in its group with the fewest candidates, under the symmetry: (term, count, node) -/
def scanSym (t : KTarget) (nd : KNode) (lf : KLeaf) : Nat × Nat × KNode :=
  iter (σ := Nat) (β := Nat → Nat → KNode → Nat × Nat × KNode) lf.r (fun next l best bc nd =>
      bif isSingle lf l then
        let c := count t nd (faOf lf l) bc true
        bif c.1 <ₙ bc then (bif c.1 ==ₙ 0 then (l, 0, c.2) else next (l +ₙ 1) l c.1 c.2)
        else next (l +ₙ 1) best bc c.2
      else next (l +ₙ 1) best bc nd)
    (fun _ best bc nd => (best, bc, nd)) 0 INF INF nd

/-- the first unassigned term with the fewest candidates; a later term with the same first factor never wins:
(term, count, node) -/
def scanPlain (t : KTarget) (nd : KNode) (lf : KLeaf) (assigned : Nat) : Nat × Nat × KNode :=
  iter (σ := Nat) (β := Nat → Nat → Nat → KNode → Nat × Nat × KNode) lf.r (fun next l seen best bc nd =>
      bif (assigned >>ₙ l) &ₙ 1 ==ₙ 1 then next (l +ₙ 1) seen best bc nd else
      let g := grpOf lf l
      bif (seen >>ₙ g) &ₙ 1 ==ₙ 1 then next (l +ₙ 1) seen best bc nd else
      let seen := seen |ₙ (1 <<ₙ g)
      let c := count t nd (faOf lf l) bc false
      bif c.1 <ₙ bc then (bif c.1 ==ₙ 0 then (l, 0, c.2) else next (l +ₙ 1) seen l c.1 c.2)
      else next (l +ₙ 1) seen best bc c.2)
    (fun _ _ best bc nd => (best, bc, nd)) 0 0 INF INF nd

/-- pairs of terms with one first factor are non-decreasing along the term index: is the pair `key` of term l out of
order with an assigned term of its group? -/
def badInGroup (lf : KLeaf) (l key assigned keys : Nat) : Bool :=
  iter (σ := Nat) (β := Bool) 32 (fun next m =>
      bif m ==ₙ 0 then false else
      let lb := m ^ₙ (m &ₙ (m -ₙ 1))
      let l2 := lg lb
      let k2 := (keys >>ₙ (18 *ₙ l2)) &ₙ M18
      bif ((l2 <ₙ l) && (key <ₙ k2)) || ((l <ₙ l2) && (k2 <ₙ key)) then true else next (m ^ₙ lb))
    (fun _ => false) ((gmOf lf l &ₙ assigned) ^ₙ (1 <<ₙ l))

/-- what a search returns and passes on: nodes, flags (1 found, 2 over the node limit, 4 a wrong hint or
certificate), the killer table, the hints that the scans record, and the certificates not yet read -/
structure KOut where
  nodes : Nat
  flags : Nat
  killer : Nat
  hints : Nat   -- the hint of node i (in the order of the search) at bit 6i: see `nodeFollow`
  cs : Nat      -- the records of the dead nodes still to come, in the order of the search: see `certCheck`
                -- (in the compiled search that writes them: the records so far)
  cpos : Nat    -- in the compiled search that writes the records: their length so far

def setKiller (killer depth l : Nat) : Nat :=
  let sh := 6 *ₙ depth
  killer ^ₙ ((((killer >>ₙ sh) &ₙ 63) ^ₙ l) <<ₙ sh)

/-- the hints with the hint h of node i -/
def setHint (hints i h : Nat) : Nat := hints |ₙ (h <<ₙ (6 *ₙ i))

/-- the children of a node that branches on term l: one for each candidate pair of the term (b from the orbit
minima if symB), in the order of Kern.lean.  Pairs of terms with one first factor are non-decreasing along the term
index. -/
def branch (t : KTarget) (lf : KLeaf) (sub : KNode → Nat → Nat → Nat → KOut → KOut) (nd : KNode) (l : Nat)
    (symB : Bool) (assigned keys depth : Nat) (out : KOut) : KOut :=
  let a := faOf lf l
  let nd := refresh t nd a
  let cl := listPairs t (gather t nd a) symB
  let assigned := assigned |ₙ (1 <<ₙ l)
  let inGroup := !(isSingle lf l)
  iter (σ := Nat) (β := KOut → KOut) cl.2 (fun next i out =>
      bif !(out.flags ==ₙ 0) then out else
      let key := (cl.1 >>ₙ (18 *ₙ i)) &ₙ M18
      bif inGroup && badInGroup lf l key assigned keys then next (i +ₙ 1) out else
      let keys := keys ^ₙ ((((keys >>ₙ (18 *ₙ l)) &ₙ M18) ^ₙ key) <<ₙ (18 *ₙ l))
      next (i +ₙ 1) (sub (child t nd a (key >>ₙ 9) (key &ₙ 511)) assigned keys (depth +ₙ 1) out))
    (fun _ out => out) 0 out

/-! ### The cheapest dead term

Compiled code only: a node with no completion often has several terms with no candidate pair.  The hints name the
one whose count costs the kernel least.  The search takes this choice as a function (`Improve`), so that the theorems,
which pass `noImprove`, do not refer to this code (its loops would bring the axiom Quot.sound). -/

/-- what a node that follows a dead hint records, from the leaf, the node, the assigned terms, the symmetry of the
root and the hinted term: its term, and the record of its certificate (see `certCheck`) with its length (0 and 1: the
count) -/
abbrev Improve := KLeaf → KNode → Nat → Bool → Nat → Nat × Nat × Nat

/-- the hinted term itself, and the count -/
def noImprove : Improve := fun _ _ _ _ l => (l, 0, 1)

/-- the number of functionals of a set (bit 8X) -/
def count8 (t : KTarget) (m : Nat) : Nat := Id.run do
  let mut n := 0
  for x in [0:t.xl] do
    if (m >>> (8 * x)) &&& 1 == 1 then n := n + 1
  return n

/-- the cost of the count of term l in the kernel, if that count gives 0 (with the symmetry of the root if symB) and
the cost beats bc (below it, or equal to it with tie): 2 for each value that it visits, 3 for each functional whose
information it computes (about 85 us and 130 us in the kernel).  ../kernel/ckern.rs (dead_cost) computes the same. -/
def deadCost (t : KTarget) (nd ndAll : KNode) (lf : KLeaf) (l : Nat) (symB : Bool) (bc : Nat) (tie : Bool) :
    Option Nat :=
  let beats (c : Nat) : Bool := c < bc || (c == bc && tie)
  let a := faOf lf l
  let lanes := count8 t (xsOf t a &&& nd.stale)
  if !beats (3 * lanes) then none else
  let g := gather t ndAll a
  let bl := g.bl ^^^ (g.bl &&& 1)
  let bl := if symB then bl &&& t.orbitMin else bl
  let nb := pop512 bl
  let nc := pop512 g.c0
  let visits := if nb == 0 then 0 else if g.nt != 0 && nc == 1 then 0 else if nb ≤ nc then nb else nc
  let c := 2 * visits + 3 * lanes
  if !beats c then none else if countPairs t g 0 symB == 0 then some c else none

/-- the unassigned term with no candidate pair whose count costs the kernel least, the lowest on a tie, for a node
where term l0 has none (ndAll: the node with the information of all its functionals current).  The result does not
depend on l0, so ../kernel/ckern.rs (hint_dead) gives the same with any killer table. -/
def cheapestDead (t : KTarget) (lf : KLeaf) (nd : KNode) (assigned : Nat) (symScan : Bool) (l0 : Nat) : Nat := Id.run do
  let ndAll : KNode := ⟨nd.res, nd.u, nd.rk, infoLanes t nd.ec nd.er nd.stale nd.info, nd.tight, nd.slack, 0, nd.ec,
    nd.er, nd.prk, nd.la, nd.lb, nd.lc⟩
  let mut best := l0
  let mut bc := ((deadCost t nd ndAll lf l0 (symScan && isSingle lf l0) (2 ^ 40) true).getD (2 ^ 40))
  for l in [0:lf.r] do
    if (assigned >>> l) &&& 1 == 0 && l != l0 then
      if let some c := deadCost t nd ndAll lf l (symScan && isSingle lf l) bc (decide (l < best)) then
        best := l
        bc := c
  return best

/-- a node that follows its hint h (6 bits of hs): 2l + 1 says that term l has no candidate pair, and a count checks
that; 2l says that the node branches on term l.  The hint must name an unassigned term.  Any unassigned term is a
sound choice: a completion assigns a candidate pair to it, and a count of 0 leaves no completion.  So the hints need
no trust: a wrong hint gives flag 4 or another node count.  The symmetry of the root applies as in the scans: at
depth 0, to a term alone in its group.  With `improve` (compiled code), the node records its hint, a dead node with
the term that imp gives (`cheapestDead`). -/
def nodeFollow (t : KTarget) (lf : KLeaf) (hs : Nat) (improve : Bool) (imp : Improve)
    (sub : KNode → Nat → Nat → Nat → KOut → KOut) (nd : KNode) (assigned keys depth nodes : Nat) (symScan : Bool)
    (out : KOut) : KOut :=
  let h := (hs >>ₙ (6 *ₙ out.nodes)) &ₙ 63
  let l := h >>ₙ 1
  bif !((l <ₙ lf.r) && ((assigned >>ₙ l) &ₙ 1 ==ₙ 0)) then ⟨nodes, 4, out.killer, out.hints, out.cs, out.cpos⟩ else
  let symB := symScan && isSingle lf l
  bif h &ₙ 1 ==ₙ 1 then
    bif improve then
      let r := imp lf nd assigned symScan l
      ⟨nodes, bif (count t nd (faOf lf l) 0 symB).1 ==ₙ 0 then 0 else 4, out.killer,
        setHint out.hints out.nodes (2 *ₙ r.1 +ₙ 1), out.cs |ₙ (r.2.1 <<ₙ out.cpos), out.cpos +ₙ r.2.2⟩
    else
    let cs := out.cs
    bif cs &ₙ 1 ==ₙ 1 then
      let n := certLen cs
      ⟨nodes, bif !symB && certCheck t nd (faOf lf l) (cs &ₙ (Nat.pow 2 n -ₙ 1)) then 0 else 4, out.killer,
        out.hints, cs >>ₙ n, out.cpos⟩
    else ⟨nodes, bif (count t nd (faOf lf l) 0 symB).1 ==ₙ 0 then 0 else 4, out.killer, out.hints, cs >>ₙ 1,
      out.cpos⟩
  else
    let hints := bif improve then setHint out.hints out.nodes (2 *ₙ l) else out.hints
    branch t lf sub nd l symB assigned keys depth ⟨nodes, 0, out.killer, hints, out.cs, out.cpos⟩

/-- one node; `sub` searches a child.  With `follow`, the node follows its hint in hs (the kernel; with `improve`,
the compiled search that rewrites the hints of the dead nodes); otherwise it scans as Kern.lean does and records its
hint (the compiled search that writes the hints). -/
def nodeStep (t : KTarget) (lf : KLeaf) (maxnodes : Nat) (follow improve : Bool) (imp : Improve) (hs : Nat)
    (sub : KNode → Nat → Nat → Nat → KOut → KOut) (nd : KNode) (assigned keys depth : Nat) (out : KOut) : KOut :=
  bif !(out.flags ==ₙ 0) then out else
  let nodes := out.nodes +ₙ 1
  bif maxnodes <ₙ nodes then ⟨nodes, 2, out.killer, out.hints, out.cs, out.cpos⟩ else
  bif assigned ==ₙ (Nat.pow 2 lf.r -ₙ 1) then
    ⟨nodes, bif nd.res ==ₙ 0 then 1 else 0, out.killer, out.hints, out.cs, out.cpos⟩
  else
  let symScan := t.sym && (depth ==ₙ 0) && !(lf.single ==ₙ 0)
  bif follow then nodeFollow t lf hs improve imp sub nd assigned keys depth nodes symScan out else
  -- his scan takes the first term with the fewest candidates and stops at a term with none.  A node with such a
  -- term is dead whichever term shows it, so that is tested first, cheaply, starting with the term that killed the
  -- last node of this depth.
  -- The counts compute the information that they read, and pass the node on to the next count and to the children.
  let hi := out.nodes
  let k := (out.killer >>ₙ (6 *ₙ depth)) &ₙ 63
  let kc := bif !symScan && (k <ₙ lf.r) && ((assigned >>ₙ k) &ₙ 1 ==ₙ 0) then count t nd (faOf lf k) 0 false
    else (1, nd)
  bif kc.1 ==ₙ 0 then ⟨nodes, 0, out.killer, setHint out.hints hi (2 *ₙ k +ₙ 1), out.cs, out.cpos⟩ else
  let d := deadScan t kc.2 lf assigned k symScan
  bif !(d.1 ==ₙ 0) then
    ⟨nodes, 0, setKiller out.killer depth (d.1 -ₙ 1), setHint out.hints hi (2 *ₙ d.1 -ₙ 1), out.cs, out.cpos⟩ else
  let sb := bif symScan then scanSym t d.2 lf else (INF, INF, d.2)
  let symNow := !(sb.1 ==ₙ INF)
  let sb := bif symNow then sb else scanPlain t sb.2.2 lf assigned
  bif sb.1 ==ₙ INF then ⟨nodes, 0, out.killer, out.hints, out.cs, out.cpos⟩ else
  bif sb.2.1 ==ₙ 0 then ⟨nodes, 0, out.killer, setHint out.hints hi (2 *ₙ sb.1 +ₙ 1), out.cs, out.cpos⟩ else
  branch t lf sub sb.2.2 sb.1 symNow assigned keys depth
    ⟨nodes, 0, out.killer, setHint out.hints hi (2 *ₙ sb.1), out.cs, out.cpos⟩

/-- the search below a node, at most `fuel` levels deep: node, assigned terms, their pairs (18 bits a term), depth,
what the search so far passes on -/
def dfs (t : KTarget) (lf : KLeaf) (maxnodes : Nat) (follow improve : Bool) (imp : Improve) (hs fuel : Nat) :
    KNode → Nat → Nat → Nat → KOut → KOut :=
  iter (σ := KNode) (β := Nat → Nat → Nat → KOut → KOut) fuel
    (fun sub nd assigned keys depth out => nodeStep t lf maxnodes follow improve imp hs sub nd assigned keys depth out)
    (fun _ _ _ _ out => out)

/-- one instance (r terms, first factor l at bit 9l) with the killer table of the instances before it, by the scans
(follow false: the result has the hints) or by the hints hs (follow true; with improve, the result has the hints with
the dead terms that imp gives): what the search returns, and whether the hyperplane count failed -/
def solveOne (t : KTarget) (r fa maxnodes killer : Nat) (follow improve : Bool) (imp : Improve) (hs : Nat)
    (cs : Nat := 0) : KOut × Bool :=
  let lf := load t r fa
  bif hpFail t lf.u then (⟨0, 0, killer, 0, cs, 0⟩, true) else
  (dfs t lf maxnodes follow improve imp hs (r +ₙ 2) (mkNode t t.res0 lf.u t.rk0 t.info0 0 E0 E0 t.rk0 0 0 0) 0 0 0
    ⟨0, 0, killer, 0, cs, 0⟩, false)

/-- one instance (r terms, first factors fa) with the hints hs that the compiled search wrote: UNSAT with n nodes
(hp: the hyperplane count fails).  This is the theorem of a leaf. -/
def checkHint (t : KTarget) (r fa n : Nat) (hp : Bool) (hs : Nat) : Bool :=
  let o := solveOne t r fa (Nat.pow 2 62) KILL0 true false noImprove hs
  (o.2 == hp) && (o.1.flags ==ₙ 0) && (o.1.nodes ==ₙ n)

/-- one instance (r terms, first factors fa) with the hints hs and the certificates cs (see `certCheck`): UNSAT with
n nodes, and every certificate read.  This is the theorem of a leaf with certificates. -/
def checkCert (t : KTarget) (r fa n : Nat) (hp : Bool) (hs cs : Nat) : Bool :=
  let o := solveOne t r fa (Nat.pow 2 62) KILL0 true false noImprove hs cs
  (o.2 == hp) && (o.1.flags ==ₙ 0) && (o.1.nodes ==ₙ n) && (o.1.cs ==ₙ 0)

/-- one instance (r terms, first factors fa) that gets the killer table k0 from the instances before it, by the
scans: UNSAT with n nodes (hp: the hyperplane count fails), and it leaves the killer table k1 (the theorems of a leaf
before the hints) -/
def checkOne (t : KTarget) (r fa n : Nat) (hp : Bool) (k0 k1 : Nat) : Bool :=
  let o := solveOne t r fa (Nat.pow 2 62) k0 false false noImprove 0
  (o.2 == hp) && (o.1.flags ==ₙ 0) && (o.1.nodes ==ₙ n) && (o.1.killer ==ₙ k1)

/-- instances (r, first factors, nodes, hyperplane fail) in order, with one killer table, by the scans: is each UNSAT
with the nodes given? -/
def checkSeq (t : KTarget) : List (Nat × Nat × Nat × Bool) → Nat → Bool
  | [], _ => true
  | (r, fa, n, hp) :: rest, killer =>
    let o := solveOne t r fa (Nat.pow 2 62) killer false false noImprove 0
    (o.2 == hp) && (o.1.flags ==ₙ 0) && (o.1.nodes ==ₙ n) && checkSeq t rest o.1.killer

end Leancal.KNat
