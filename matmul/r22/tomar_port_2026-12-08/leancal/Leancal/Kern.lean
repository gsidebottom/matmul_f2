/-
Leancal/Kern.lean: the completion search of ../kernel/ckern.rs in Lean 4 (core only).

Given first factors a_1 .. a_R and a target tensor T', the search decides whether there are nonzero b_l, c_l in F2^9
with sum_l a_l (x) b_l (x) c_l = T'.  The search tree is the one of ckern.rs (and of Tomar's tsolve4): the same term is
chosen at every node, the candidate pairs are tried in the same order, and the node counts are equal.

The code follows ckern.rs function by function.  The differences come from Lean:
- A 512-bit set is a structure of eight `UInt64` words (`M512`).  Rust keeps `[u64; 8]` inline.
- A residual matrix and its transpose are four `UInt64` words (`Res`): nine 9-bit rows each, packed.  A flip is a
  multiplication.  Rust keeps `[u16; 9]` and flips the rows one at a time.
- The flags, the counts u(X) and the levels are bytes in a `ByteArray`.  Rust keeps bits in `u64` words for the flags.
- The basis of a column space or a row space is one `UInt32` an entry: vector | combination << 9 | pivot << 18.
- The search state is a value.  Every function takes it and returns it; Lean updates it in place when it is not shared.
- All recursion is structural (on a fuel argument or on a count), so that the kernel can also evaluate the search.
-/

namespace Leancal

/-! ## Words and 512-bit sets -/

/-- the number of set bits of a word -/
@[inline] def pop64 (x : UInt64) : UInt64 :=
  let x : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x : UInt64 := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x : UInt64 := (x + (x >>> 4)) &&& (0x0F0F0F0F0F0F0F0F : UInt64)
  (x * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)

/-- the index of the lowest set bit of a nonzero word -/
@[inline] def ctz64 (x : UInt64) : UInt64 := pop64 ((x &&& (0 - x)) - 1)

/-- a subset of F2^9 (or of the functionals), bit v of word v / 64 -/
structure M512 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  deriving Inhabited

namespace M512

def zero : M512 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def all : M512 := ⟨~~~0, ~~~0, ~~~0, ~~~0, ~~~0, ~~~0, ~~~0, ~~~0⟩

@[inline] def and (a b : M512) : M512 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3,
   a.w4 &&& b.w4, a.w5 &&& b.w5, a.w6 &&& b.w6, a.w7 &&& b.w7⟩

@[inline] def andn (a b : M512) : M512 :=
  ⟨a.w0 &&& ~~~b.w0, a.w1 &&& ~~~b.w1, a.w2 &&& ~~~b.w2, a.w3 &&& ~~~b.w3,
   a.w4 &&& ~~~b.w4, a.w5 &&& ~~~b.w5, a.w6 &&& ~~~b.w6, a.w7 &&& ~~~b.w7⟩

@[inline] def pop (a : M512) : Nat :=
  (pop64 a.w0 + pop64 a.w1 + pop64 a.w2 + pop64 a.w3 +
   pop64 a.w4 + pop64 a.w5 + pop64 a.w6 + pop64 a.w7).toNat

@[inline] def isZero (a : M512) : Bool :=
  (a.w0 ||| a.w1 ||| a.w2 ||| a.w3 ||| a.w4 ||| a.w5 ||| a.w6 ||| a.w7) == 0

/-- word k (k < 8) -/
@[inline] def word (a : M512) (k : UInt64) : UInt64 :=
  if k < 4 then
    if k < 2 then (if k == 0 then a.w0 else a.w1) else (if k == 2 then a.w2 else a.w3)
  else
    if k < 6 then (if k == 4 then a.w4 else a.w5) else (if k == 6 then a.w6 else a.w7)

/-- is bit i set? -/
@[inline] def tst (a : M512) (i : UInt64) : Bool :=
  ((a.word (i >>> 6) >>> (i &&& 63)) &&& 1) != 0

def setBit (a : M512) (i : UInt64) : M512 :=
  let m : UInt64 := 1 <<< (i &&& 63)
  let k := i >>> 6
  if k < 4 then
    if k < 2 then (if k == 0 then { a with w0 := a.w0 ||| m } else { a with w1 := a.w1 ||| m })
    else (if k == 2 then { a with w2 := a.w2 ||| m } else { a with w3 := a.w3 ||| m })
  else
    if k < 6 then (if k == 4 then { a with w4 := a.w4 ||| m } else { a with w5 := a.w5 ||| m })
    else (if k == 6 then { a with w6 := a.w6 ||| m } else { a with w7 := a.w7 ||| m })

/-- the set without the zero vector -/
@[inline] def clr0 (a : M512) : M512 := { a with w0 := a.w0 &&& ~~~1 }

/-- a ∩ b in the cell of a, when a is not shared.  With `and` inlined, in `acc.and arr[i]!` the compiler tries to
reuse the cell of the array element, which the array still holds, and frees acc: every step allocates.  Here b is
borrowed, so only a can give its cell. -/
@[noinline] def andAcc (a : M512) (b : @& M512) : M512 := a.and b

/-- a minus b in the cell of a, when a is not shared (see `andAcc`) -/
@[noinline] def andnAcc (a : M512) (b : @& M512) : M512 := a.andn b

end M512

/-! ## A loop for the set-up code -/

@[specialize] def forUpToGo {α : Type} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | k + 1, i, acc => forUpToGo f k (i + 1) (f i acc)

/-- `forUpTo n init f` applies `f 0`, `f 1`, .., `f (n-1)` to the accumulator, in this order -/
@[inline] def forUpTo {α : Type} (n : Nat) (init : α) (f : Nat → α → α) : α :=
  forUpToGo f n 0 init

/-! ## A residual matrix and its transpose, packed

Row y of Res(X) is a 9-bit vector over the c coordinates.  `r0` holds rows 0 .. 6 at bits 9y .. 9y + 8, and `r1`
holds rows 7 and 8 at bits 0 .. 8 and 9 .. 17.  `t0` and `t1` hold the rows of the transpose in the same way.  The
flip Res(X) += b c^T adds c to every row y with b_y = 1: that is spread(b) * c, and the product has no carries,
because the copies of c lie 9 bits apart. -/

structure Res where
  r0 : UInt64
  r1 : UInt64
  t0 : UInt64
  t1 : UInt64
  deriving Inhabited

/-- bit y of v (v < 512) at bit 9y, for y < 7: seven copies of v, 8 bits apart, and a mask -/
@[inline] def spreadLo (v : UInt64) : UInt64 :=
  ((v &&& (0x7F : UInt64)) * (0x0001010101010101 : UInt64)) &&& (0x0040201008040201 : UInt64)

/-- bits 7 and 8 of v at bits 0 and 9 -/
@[inline] def spreadHi (v : UInt64) : UInt64 :=
  ((v >>> (7 : UInt64)) &&& (1 : UInt64)) ||| (((v >>> (8 : UInt64)) &&& (1 : UInt64)) <<< (9 : UInt64))

/-- Res(X) += b c^T, and the transpose += c b^T.  Not inlined: inlined into `Array.modify`, its reads of r come
before `modify` clears the slot of r, the test for a unique r fails, and every flip allocates a new `Res`. -/
@[noinline] def Res.flip (r : Res) (b c : UInt64) : Res :=
  ⟨r.r0 ^^^ spreadLo b * c, r.r1 ^^^ spreadHi b * c, r.t0 ^^^ spreadLo c * b, r.t1 ^^^ spreadHi c * b⟩

/-- row y (y < 9) of nine rows packed in w0 and w1 -/
@[inline] def rowOf (w0 w1 : UInt64) (y : UInt64) : UInt64 :=
  if y < 7 then (w0 >>> ((9 : UInt64) * y)) &&& (0x1FF : UInt64)
  else (w1 >>> ((9 : UInt64) * (y - 7))) &&& (0x1FF : UInt64)

/-- nine rows, packed -/
def packRows (rows : Nat → UInt64) : UInt64 × UInt64 :=
  (forUpTo 7 0 fun y w => w ||| (rows y <<< (9 * y).toUInt64), rows 7 ||| (rows 8 <<< (9 : UInt64)))

/-! ## The tables of ckern.rs (`Tables`) -/

structure Tables where
  hyp0 : Array M512        -- hyp0[k] = { v : v.k = 0 }
  orbitMin : M512          -- b that is the smallest of { b S : S in GL3 }
  gl3 : Array (Array Nat)  -- the 168 invertible 3x3 matrices, rows of 3 bits

def parityOdd (v : Nat) : Bool := (pop64 v.toUInt64) &&& 1 == 1

/-- b S: the three 3-bit rows of b times S -/
def mulB (b : Nat) (s : Array Nat) : Nat :=
  forUpTo 3 0 fun j r =>
    let row := (b >>> (3 * j)) &&& 7
    let o := forUpTo 3 0 fun k o => if (row >>> k) &&& 1 == 1 then o ^^^ s[k]! else o
    r ||| (o <<< (3 * j))

/-- add v to a basis indexed by pivots (the highest bit); true when v is independent -/
def insertBasis (bas : Array Nat) (v : Nat) : Nat → Array Nat × Bool
  | 0 => (bas, false)
  | f + 1 =>
    if v == 0 then (bas, false) else
    let h := Nat.log2 v
    if bas[h]! == 0 then (bas.set! h v, true) else insertBasis bas (v ^^^ bas[h]!) f

def rankOfRows (m : Array Nat) (width : Nat) : Nat :=
  (m.foldl (init := (Array.replicate width 0, 0)) fun (bas, rk) v =>
    let (bas, ok) := insertBasis bas v (width + 1)
    (bas, if ok then rk + 1 else rk)).2

def Tables.new : Tables :=
  let hyp0 := (Array.range 512).map fun k =>
    forUpTo 512 M512.zero fun v m => if parityOdd (v &&& k) then m else m.setBit v.toUInt64
  let gl3 := forUpTo 7 #[] fun i0 acc => forUpTo 7 acc fun i1 acc => forUpTo 7 acc fun i2 acc =>
    let m := #[i0 + 1, i1 + 1, i2 + 1]
    if rankOfRows m 3 == 3 then acc.push m else acc
  let orbitMin := forUpTo 512 M512.zero fun b m =>
    if gl3.all (fun s => mulB b s ≥ b) then m.setBit b.toUInt64 else m
  { hyp0, orbitMin, gl3 }

/-! ## What a functional's residual gives (`Info` of ckern.rs)

The store keeps, for every slot (a functional at a level of the search): the rank (ncb = nrb), the echelon bases of
the column space and of the row space with the combinations that give them, and the column and row spaces as sets. -/

structure Store where
  iN : ByteArray       -- 2 a slot: ncb, nrb
  iCB : Array UInt32   -- 9 a slot: cb | cc << 9 | ch << 18, pivots descending (column space, Res cc = cb)
  iRB : Array UInt32   -- 9 a slot: rb | rc << 9 | rh << 18, pivots descending (row space, rc^T Res = rb^T)
  colC : Array M512    -- the column space
  rowC : Array M512    -- the row space

def Store.new (nslots : Nat) : Store :=
  { iN := ⟨Array.replicate (2 * nslots) 0⟩, iCB := Array.replicate (9 * nslots) 0,
    iRB := Array.replicate (9 * nslots) 0, colC := Array.replicate nslots M512.all,
    rowC := Array.replicate nslots M512.all }

/-- Gaussian elimination on the nine rows z = 0..8 packed in w0 and w1 (the rows or the columns of a residual).
`bas[h]` = v | k << 16 for the basis vector v with pivot h, made by the combination k of the inputs; the inputs that
reduce to zero give kernel vectors k, and `ker` is the intersection of the sets hyp0[k]. -/
def elimGo (hyp0 : Array M512) (w0 w1 : UInt64) (z : Nat) (a k : UInt32)
    (bas : Array UInt32) (ker : M512) (fuel : Nat) : Array UInt32 × M512 :=
  match fuel with
  | 0 => (bas, ker)
  | fuel + 1 =>
    if a == 0 then
      let ker := ker.andAcc hyp0[k.toNat]!
      if z + 1 < 9 then
        elimGo hyp0 w0 w1 (z + 1) (rowOf w0 w1 (z + 1).toUInt64).toUInt32 ((1 : UInt32) <<< (z + 1).toUInt32) bas ker fuel
      else (bas, ker)
    else
      let h := a.log2.toNat
      let e : UInt32 := bas[h]!
      if e == 0 then
        let bas := bas.set! h (a ||| (k <<< 16))
        if z + 1 < 9 then
          elimGo hyp0 w0 w1 (z + 1) (rowOf w0 w1 (z + 1).toUInt64).toUInt32 ((1 : UInt32) <<< (z + 1).toUInt32) bas ker fuel
        else (bas, ker)
      else elimGo hyp0 w0 w1 z (a ^^^ (e &&& (0xFFFF : UInt32))) (k ^^^ (e >>> 16)) bas ker fuel
termination_by structural fuel

/-- the basis in descending pivot order into dst[off ..]: v | k << 9 | h << 18 -/
def emitGo (bas : Array UInt32) (dst : Array UInt32) (off : Nat) (h : Nat) : Array UInt32 :=
  match h with
  | 0 => dst
  | h + 1 =>
    let e : UInt32 := bas[h]!
    if e == 0 then emitGo bas dst off h
    else emitGo bas (dst.set! off ((e &&& (0xFFFF : UInt32)) ||| ((e >>> 16) <<< 9) ||| (h.toUInt32 <<< 18))) (off + 1) h
termination_by structural h

def countNonzero (bas : Array UInt32) : Nat :=
  bas.foldl (init := 0) fun n e => if e == 0 then n else n + 1

/-- compute the information of the residual r into slot `slot` (ckern.rs: `Info::compute` and `masks_of`) -/
def Store.write (hyp0 : Array M512) (st : Store) (slot : Nat) (r : Res) : Store :=
  -- the columns (the rows of the transpose): the column space with x for Res x = b; the right kernel gives the
  -- row space
  let (bc, rowMask) := elimGo hyp0 r.t0 r.t1 0 (rowOf r.t0 r.t1 0).toUInt32 1 (Array.replicate 9 0) M512.all 100
  -- the rows: the row space with y for y^T Res = c^T; the left kernel gives the column space
  let (br, colMask) := elimGo hyp0 r.r0 r.r1 0 (rowOf r.r0 r.r1 0).toUInt32 1 (Array.replicate 9 0) M512.all 100
  let ncb := countNonzero bc
  let nrb := countNonzero br
  { iN := (st.iN.set! (2 * slot) ncb.toUInt8).set! (2 * slot + 1) nrb.toUInt8,
    iCB := emitGo bc st.iCB (9 * slot) 9,
    iRB := emitGo br st.iRB (9 * slot) 9,
    colC := st.colC.set! slot colMask,
    rowC := st.rowC.set! slot rowMask }

/-- x with Res x = b, for b in the column space (entries e = cb | cc << 9 | ch << 18) -/
def preGo (bs : Array UInt32) (i : Nat) (a x : UInt32) (n : Nat) : UInt32 :=
  match n with
  | 0 => x
  | n + 1 =>
    let e : UInt32 := bs[i]!
    let m : UInt32 := (0 : UInt32) - ((a >>> (e >>> 18)) &&& 1)
    preGo bs (i + 1) (a ^^^ (e &&& 0x1FF &&& m)) (x ^^^ ((e >>> 9) &&& 0x1FF &&& m)) n
termination_by structural n

/-! ## The target (`Target` of ckern.rs) -/

structure Target where
  xl : Nat                   -- functionals 1 .. xl-1
  tt : ByteArray             -- x * 81 + y * 9 + z
  res0 : Array Res           -- a functional: T(X) and its transpose, packed
  sym : Bool
  info0 : Store              -- xl slots: the information of T(X)
  xsOf : Array (Array Nat)   -- coset a -> the functionals X with X(a) = 1
  xsMask : Array M512        -- the same as sets
  zeros : ByteArray          -- xl zero bytes

/-- the 3x3 matrix t with s t = 1 (rows of 3 bits), found in gl3 -/
def invIn (gl3 : Array (Array Nat)) (s : Array Nat) : Array Nat :=
  match gl3.find? (fun t => (List.range 3).all fun r =>
      (forUpTo 3 0 fun k row => if (s[r]! >>> k) &&& 1 == 1 then row ^^^ t[k]! else row) == (1 <<< r)) with
  | some t => t
  | none => #[]

/-- S^-1 c for the inverse si (ckern.rs: mul_c) -/
def mulC (si : Array Nat) (c : Nat) : Nat :=
  forUpTo 3 0 fun rr r =>
    let o := forUpTo 3 0 fun k o => if (si[rr]! >>> k) &&& 1 == 1 then o ^^^ ((c >>> (3 * k)) &&& 7) else o
    r ||| (o <<< (3 * rr))

/-- does the target have the symmetry (b, c) -> (b S, S^-1 c) for every S in GL3?  (his check, tsolve3) -/
def symCheck (tb : Tables) (tt : ByteArray) : Bool :=
  tb.gl3.all fun s =>
    let si := invIn tb.gl3 s
    (List.range 9).all fun x =>
      let img := forUpTo 9 (Array.replicate 81 (0 : Nat)) fun y img => forUpTo 9 img fun z img =>
        if tt[x * 81 + y * 9 + z]! != 0 then
          let by_ := mulB (1 <<< y) s
          let cz := mulC si (1 <<< z)
          forUpTo 9 img fun y2 img =>
            if (by_ >>> y2) &&& 1 == 1 then
              forUpTo 9 img fun z2 img => if (cz >>> z2) &&& 1 == 1 then img.modify (y2 * 9 + z2) (· ^^^ 1) else img
            else img
        else img
      (List.range 81).all fun k => img[k]! == tt[x * 81 + k]!.toNat

def Target.new (tb : Tables) (tt : ByteArray) (xl : Nat) (wantSym : Bool) : Target :=
  -- T(X) for every functional X
  let tx := forUpTo xl (Array.replicate (9 * xl) (0 : UInt16)) fun x tx =>
    if x == 0 then tx else
    forUpTo 9 tx fun y tx =>
      let row := forUpTo 9 (0 : UInt16) fun z row =>
        let v := forUpTo 9 (0 : UInt8) fun xb v => if (x >>> xb) &&& 1 == 1 then v ^^^ tt[xb * 81 + y * 9 + z]! else v
        row ||| (v.toUInt16 <<< z.toUInt16)
      tx.set! (9 * x + y) row
  let txt := forUpTo xl (Array.replicate (9 * xl) (0 : UInt16)) fun x txt =>
    forUpTo 9 txt fun z txt =>
      let col := forUpTo 9 (0 : UInt16) fun y col =>
        if (tx[9 * x + y]! >>> z.toUInt16) &&& 1 == 1 then col ||| ((1 : UInt16) <<< y.toUInt16) else col
      txt.set! (9 * x + z) col
  let res0 := (Array.range xl).map fun x =>
    let (r0, r1) := packRows fun y => (tx[9 * x + y]!).toUInt64
    let (t0, t1) := packRows fun z => (txt[9 * x + z]!).toUInt64
    ({ r0, r1, t0, t1 } : Res)
  let sym := wantSym && symCheck tb tt
  let info0 := forUpTo xl (Store.new xl) fun x st =>
    if x == 0 then st else st.write tb.hyp0 x res0[x]!
  let xsOf := (Array.range xl).map fun a =>
    if a == 0 then #[] else (Array.range xl).filter fun x => x != 0 && parityOdd (a &&& x)
  let xsMask := xsOf.map fun xs => xs.foldl (init := M512.zero) fun m x => m.setBit x.toUInt64
  { xl, tt, res0, sym, info0, xsOf, xsMask, zeros := ⟨Array.replicate xl 0⟩ }

/-! ## The search (`Solver` of ckern.rs) -/

def MAXR : Nat := 32
def NLEV : Nat := MAXR + 1

structure Solver where
  r : Nat
  a : Array Nat          -- the first factors
  grp : Array Nat        -- the first term with the same first factor
  gsz : Array Nat        -- group sizes
  res : Array Res        -- a functional: Res(X) and its transpose
  u : ByteArray          -- u(X): unassigned terms with X(a_l) = 1
  assigned : Nat         -- a bit per term
  bsel : Array Nat
  csel : Array Nat
  nodes : Nat
  maxnodes : Nat
  aborted : Bool
  found : Bool
  -- per level of the search and functional: rank, information and the two sets.  A functional's current state is
  -- kept at the level of the last assignment through it (level 0: the target).
  lvl : ByteArray        -- xl
  prev : ByteArray       -- (level, X) -> the level X had before
  rkV : ByteArray        -- (level, X) -> rank valid
  infV : ByteArray       -- (level, X) -> information valid
  rkC : ByteArray        -- (level, X) -> rank
  st : Store             -- (level, X) -> information
  tl : Array Nat         -- scratch: the slots of the tight functionals of a term
  ntl : Nat
  sl : Array Nat         -- scratch: the slots of its slack-1 functionals
  nsl : Nat
  killer : Array Nat     -- per depth: the term that had no candidate at the last dead node
  fastDead : Bool

def Solver.new (t : Target) : Solver :=
  let xl := t.xl
  let nslots := NLEV * xl
  -- level 0 belongs to the target
  let st := Store.new nslots
  let st := forUpTo xl st fun x st =>
    if x == 0 then st else
    { iN := (st.iN.set! (2 * x) t.info0.iN[2 * x]!).set! (2 * x + 1) t.info0.iN[2 * x + 1]!,
      iCB := forUpTo 9 st.iCB fun i a => a.set! (9 * x + i) t.info0.iCB[9 * x + i]!,
      iRB := forUpTo 9 st.iRB fun i a => a.set! (9 * x + i) t.info0.iRB[9 * x + i]!,
      colC := st.colC.set! x t.info0.colC[x]!,
      rowC := st.rowC.set! x t.info0.rowC[x]! }
  let rkC : ByteArray := forUpTo xl ⟨Array.replicate nslots 0⟩ fun x a =>
    if x == 0 then a else a.set! x t.info0.iN[2 * x]!
  let valid0 : ByteArray := forUpTo xl ⟨Array.replicate nslots 0⟩ fun x a =>
    if x == 0 then a else a.set! x 1
  { r := 0, a := Array.replicate MAXR 0, grp := Array.replicate MAXR 0, gsz := Array.replicate MAXR 0,
    res := t.res0, u := ⟨Array.replicate xl 0⟩, assigned := 0,
    bsel := Array.replicate MAXR 0, csel := Array.replicate MAXR 0,
    nodes := 0, maxnodes := 0, aborted := false, found := false,
    lvl := ⟨Array.replicate xl 0⟩, prev := ⟨Array.replicate nslots 0⟩,
    rkV := valid0, infV := valid0, rkC, st,
    tl := Array.replicate xl 0, ntl := 0, sl := Array.replicate xl 0, nsl := 0,
    killer := Array.replicate (MAXR + 1) 255, fastDead := true }

/-- u(X) += 1 for every X with X(a) = 1 -/
def addU (xs : Array Nat) (u : ByteArray) (i : Nat) (n : Nat) : ByteArray :=
  match n with
  | 0 => u
  | n + 1 => let x := xs[i]!; addU xs (u.set! x (u[x]! + 1)) (i + 1) n
termination_by structural n

/-- the first l2 < l with the same first factor, or l -/
def firstEqual (inst : Array Nat) (l : Nat) (l2 : Nat) (n : Nat) : Nat :=
  match n with
  | 0 => l
  | n + 1 => if inst[l2]! == inst[l]! then l2 else firstEqual inst l (l2 + 1) n
termination_by structural n

/-- is some rank of T(X) larger than u(X)?  (his "hyperplane fail": no search) -/
def hpFail (t : Target) (u : ByteArray) (x : Nat) (n : Nat) : Bool :=
  match n with
  | 0 => false
  | n + 1 => if t.info0.iN[2 * x]! > u[x]! then true else hpFail t u (x + 1) n
termination_by structural n

/-- load an instance; false when a hyperplane count already fails -/
def Solver.load (t : Target) (s : Solver) (inst : Array Nat) : Solver × Bool :=
  let xl := t.xl
  let r := inst.size
  let s := { s with r := r, res := t.res0,
                    u := t.zeros.copySlice 0 s.u 0 xl, lvl := t.zeros.copySlice 0 s.lvl 0 xl }
  let s := forUpTo r s fun l s =>
    let g := firstEqual inst l 0 l
    { s with a := s.a.set! l inst[l]!, grp := s.grp.set! l g,
             u := let xs := t.xsOf[inst[l]!]!; addU xs s.u 0 xs.size }
  let s := { s with gsz := forUpTo r (forUpTo r s.gsz fun l g => g.set! l 0) fun l g =>
                      let k := s.grp[l]!; g.set! k (g[k]! + 1) }
  let s := { s with assigned := 0, nodes := 0, aborted := false, found := false }
  (s, !hpFail t s.u 1 (xl - 1))

/-! ### Ranks and information, kept per level -/

/-- the rank of the nine rows packed in r0 and r1; the basis is kept in two words, 9 bits a pivot (pivots 0..6
in lo) -/
def rankGo (r0 r1 : UInt64) (i : Nat) (v lo hi : UInt64) (rk : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => rk
  | fuel + 1 =>
    if v == 0 then
      if i + 1 < 9 then rankGo r0 r1 (i + 1) (rowOf r0 r1 (i + 1).toUInt64) lo hi rk fuel else rk
    else
      let h := v.log2
      let bh := if h < 7 then (lo >>> (9 * h)) &&& 0x1FF else (hi >>> (9 * (h - 7))) &&& 0x1FF
      if bh == 0 then
        if h < 7 then
          if i + 1 < 9 then rankGo r0 r1 (i + 1) (rowOf r0 r1 (i + 1).toUInt64) (lo ||| (v <<< (9 * h))) hi (rk + 1) fuel
          else rk + 1
        else
          if i + 1 < 9 then rankGo r0 r1 (i + 1) (rowOf r0 r1 (i + 1).toUInt64) lo (hi ||| (v <<< (9 * (h - 7)))) (rk + 1) fuel
          else rk + 1
      else rankGo r0 r1 i (v ^^^ bh) lo hi rk fuel
termination_by structural fuel

@[inline] def rank9 (r : Res) : Nat :=
  rankGo r.r0 r.r1 0 (rowOf r.r0 r.r1 0) 0 0 0 100

/-- the tight and the slack-1 functionals of a term, as slots of the level store (ckern.rs: classify) -/
def classifyGo (t : Target) (tb : Tables) (xs : Array Nat) (i : Nat) (s : Solver) (n : Nat) : Solver :=
  match n with
  | 0 => s
  | n + 1 =>
    let x := xs[i]!
    let slot := s.lvl[x]!.toNat * t.xl + x
    -- rank_of
    let (s, rk) :=
      if s.rkV[slot]! != 0 then (s, s.rkC[slot]!.toNat)
      else
        let rk := rank9 s.res[x]!
        ({ s with rkC := s.rkC.set! slot rk.toUInt8, rkV := s.rkV.set! slot 1 }, rk)
    let ux := s.u[x]!.toNat
    if ux == rk || ux == rk + 1 then
      -- ensure_info
      let s := if s.infV[slot]! != 0 then s
        else { s with st := s.st.write tb.hyp0 slot s.res[x]!, infV := s.infV.set! slot 1 }
      let s := if ux == rk then { s with tl := s.tl.set! s.ntl slot, ntl := s.ntl + 1 }
        else { s with sl := s.sl.set! s.nsl slot, nsl := s.nsl + 1 }
      classifyGo t tb xs (i + 1) s n
    else classifyGo t tb xs (i + 1) s n
termination_by structural n

def classify (t : Target) (tb : Tables) (s : Solver) (l : Nat) : Solver :=
  let xs := t.xsOf[s.a[l]!]!
  classifyGo t tb xs 0 { s with ntl := 0, nsl := 0 } xs.size

/-! ### Candidate pairs -/

/-- the intersection of the row spaces (rows = true) or column spaces of the slots ls[i ..] -/
def andSets (sets : Array M512) (ls : Array Nat) (i : Nat) (acc : M512) (n : Nat) : M512 :=
  match n with
  | 0 => acc
  | n + 1 => andSets sets ls (i + 1) (acc.andAcc sets[ls[i]!]!) n
termination_by structural n

/-- for b: the c with c.x = 1 for every tight functional, where Res x = b -/
def tightGo (hyp0 : Array M512) (st : Store) (tl : Array Nat) (b : UInt32) (i : Nat) (cb : M512) (n : Nat) : M512 :=
  match n with
  | 0 => cb
  | n + 1 =>
    let slot := tl[i]!
    let x := preGo st.iCB (9 * slot) b 0 st.iN[2 * slot]!.toNat
    tightGo hyp0 st tl b (i + 1) (cb.andnAcc hyp0[x.toNat]!) n
termination_by structural n

/-- for c: the b with y.b = 1 for every tight functional, where y^T Res = c^T -/
def tightC (hyp0 : Array M512) (st : Store) (tl : Array Nat) (c : UInt32) (i : Nat) (bc : M512) (n : Nat) : M512 :=
  match n with
  | 0 => bc
  | n + 1 =>
    let slot := tl[i]!
    let y := preGo st.iRB (9 * slot) c 0 st.iN[2 * slot + 1]!.toNat
    tightC hyp0 st tl c (i + 1) (bc.andnAcc hyp0[y.toNat]!) n
termination_by structural n

/-- a slack-1 functional: b in its column space, or c in its row space -/
def slackB (st : Store) (sl : Array Nat) (b : UInt64) (i : Nat) (cb : M512) (n : Nat) : M512 :=
  match n with
  | 0 => cb
  | n + 1 =>
    let slot := sl[i]!
    let cb := if st.colC[slot]!.tst b then cb else cb.andAcc st.rowC[slot]!
    slackB st sl b (i + 1) cb n
termination_by structural n

def slackC (st : Store) (sl : Array Nat) (c : UInt64) (i : Nat) (bc : M512) (n : Nat) : M512 :=
  match n with
  | 0 => bc
  | n + 1 =>
    let slot := sl[i]!
    let bc := if st.rowC[slot]!.tst c then bc else bc.andAcc st.colC[slot]!
    slackC st sl c (i + 1) bc n
termination_by structural n

/-- count from the b side: for every b in bl (word w, bits left), the number of its c -/
def cntB (tb : Tables) (s : Solver) (c0 bl : M512) (w bits : UInt64) (tot cap : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => tot
  | fuel + 1 =>
    if bits == 0 then
      if w < 7 then cntB tb s c0 bl (w + 1) (bl.word (w + 1)) tot cap fuel else tot
    else
      let b := (w <<< 6) + ctz64 bits
      let bits := bits &&& (bits - 1)
      let cb := tightGo tb.hyp0 s.st s.tl b.toUInt32 0 c0 s.ntl
      if cb.isZero then cntB tb s c0 bl w bits tot cap fuel
      else
        let cb := slackB s.st s.sl b 0 cb s.nsl
        let tot := tot + cb.pop
        if tot > cap then tot else cntB tb s c0 bl w bits tot cap fuel
termination_by structural fuel

/-- count from the c side -/
def cntC (tb : Tables) (s : Solver) (c0 bl : M512) (w bits : UInt64) (tot cap : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => tot
  | fuel + 1 =>
    if bits == 0 then
      if w < 7 then cntC tb s c0 bl (w + 1) (c0.word (w + 1)) tot cap fuel else tot
    else
      let c := (w <<< 6) + ctz64 bits
      let bits := bits &&& (bits - 1)
      let bc := tightC tb.hyp0 s.st s.tl c.toUInt32 0 bl s.ntl
      if bc.isZero then cntC tb s c0 bl w bits tot cap fuel
      else
        let bc := slackC s.st s.sl c 0 bc s.nsl
        let tot := tot + bc.pop
        if tot > cap then tot else cntC tb s c0 bl w bits tot cap fuel
termination_by structural fuel

/-- the number of candidate pairs of the classified term as his program counts them (c = 0 is counted when no
functional is tight); exact when at most cap, some number above cap otherwise -/
def countPairs (tb : Tables) (s : Solver) (cap : Nat) (sym : Bool) : Nat :=
  let c0 := andSets s.st.rowC s.tl 0 M512.all s.ntl
  let bl := (andSets s.st.colC s.tl 0 M512.all s.ntl).clr0
  let bl := if sym then bl.andAcc tb.orbitMin else bl
  let nb := bl.pop
  if nb == 0 then 0 else
  let nc := c0.pop
  if s.ntl != 0 && nc == 1 then 0 else
  if nb ≤ nc then cntB tb s c0 bl 0 bl.w0 0 cap 600
  else cntC tb s c0 bl 0 c0.w0 0 cap 600

@[inline] def count (t : Target) (tb : Tables) (s : Solver) (l cap : Nat) (sym : Bool) : Solver × Nat :=
  let s := classify t tb s l
  (s, countPairs tb s cap sym)

/-- the c of cb (word w, bits left) as pairs b << 9 | c -/
def pushC (b : UInt32) (cb : M512) (w bits : UInt64) (out : Array UInt32) (fuel : Nat) : Array UInt32 :=
  match fuel with
  | 0 => out
  | fuel + 1 =>
    if bits == 0 then
      if w < 7 then pushC b cb (w + 1) (cb.word (w + 1)) out fuel else out
    else
      let c := (w <<< 6) + ctz64 bits
      pushC b cb w (bits &&& (bits - 1)) (out.push ((b <<< 9) ||| c.toUInt32)) fuel
termination_by structural fuel

def listGo (tb : Tables) (s : Solver) (c0 bl : M512) (w bits : UInt64) (out : Array UInt32) (fuel : Nat) :
    Array UInt32 :=
  match fuel with
  | 0 => out
  | fuel + 1 =>
    if bits == 0 then
      if w < 7 then listGo tb s c0 bl (w + 1) (bl.word (w + 1)) out fuel else out
    else
      let b := (w <<< 6) + ctz64 bits
      let bits := bits &&& (bits - 1)
      let cb := tightGo tb.hyp0 s.st s.tl b.toUInt32 0 c0 s.ntl
      let cb := slackB s.st s.sl b 0 cb s.nsl
      listGo tb s c0 bl w bits (pushC b.toUInt32 cb 0 cb.w0 out 600) fuel
termination_by structural fuel

/-- the candidate pairs of the classified term, c nonzero -/
def listPairs (tb : Tables) (s : Solver) (sym : Bool) (size : Nat) : Array UInt32 :=
  let c0 := (andSets s.st.rowC s.tl 0 M512.all s.ntl).clr0
  let bl := (andSets s.st.colC s.tl 0 M512.all s.ntl).clr0
  let bl := if sym then bl.andAcc tb.orbitMin else bl
  listGo tb s c0 bl 0 bl.w0 (Array.emptyWithCapacity size) 600

/-! ### Assignments -/

def applyGo (xl : Nat) (xs : Array Nat) (b c : UInt64) (child : Nat) (i : Nat) (s : Solver) (n : Nat) : Solver :=
  match n with
  | 0 => s
  | n + 1 =>
    let x := xs[i]!
    let res := s.res.modify x (·.flip b c)
    -- the old level is read in a step of its own: in one update with the write of lvl, the compiler writes first,
    -- keeps a second reference for the read, and so copies lvl at every functional
    let old := s.lvl[x]!
    let s := { s with res, u := s.u.set! x (s.u[x]! - 1), prev := s.prev.set! (child * xl + x) old }
    let s := { s with lvl := s.lvl.set! x child.toUInt8 }
    applyGo xl xs b c child (i + 1) s n
termination_by structural n

def unapplyGo (xl : Nat) (xs : Array Nat) (b c : UInt64) (child : Nat) (i : Nat) (s : Solver) (n : Nat) : Solver :=
  match n with
  | 0 => s
  | n + 1 =>
    let x := xs[i]!
    let res := s.res.modify x (·.flip b c)
    let s := { s with res, u := s.u.set! x (s.u[x]! + 1), lvl := s.lvl.set! x s.prev[child * xl + x]! }
    unapplyGo xl xs b c child (i + 1) s n
termination_by structural n

def apply (t : Target) (s : Solver) (l : Nat) (b c : UInt64) (child : Nat) : Solver :=
  let xs := t.xsOf[s.a[l]!]!
  let s := applyGo t.xl xs b c child 0 s xs.size
  { s with rkV := t.zeros.copySlice 0 s.rkV (child * t.xl) t.xl,
           infV := t.zeros.copySlice 0 s.infV (child * t.xl) t.xl }

def unapply (t : Target) (s : Solver) (l : Nat) (b c : UInt64) (child : Nat) : Solver :=
  let xs := t.xsOf[s.a[l]!]!
  unapplyGo t.xl xs b c child 0 s xs.size

/-! ### The depth-first search -/

@[inline] def isAssigned (s : Solver) (l : Nat) : Bool := (s.assigned >>> l) &&& 1 == 1

/-- is every residual zero? -/
def allZero (res : Array Res) (i : Nat) (n : Nat) : Bool :=
  match n with
  | 0 => true
  | n + 1 => let r := res[i]!; if r.r0 != 0 || r.r1 != 0 then false else allZero res (i + 1) n
termination_by structural n

/-- is some term alone in its group? -/
def anySingle (s : Solver) (l : Nat) (n : Nat) : Bool :=
  match n with
  | 0 => false
  | n + 1 => if s.gsz[s.grp[l]!]! == 1 then true else anySingle s (l + 1) n
termination_by structural n

/-- the dead-node test of ckern.rs over the terms l .. r-1: true when some term has no candidate -/
def deadScan (t : Target) (tb : Tables) (depth k : Nat) (symScan : Bool) (seen : Nat) (l : Nat) (s : Solver)
    (n : Nat) : Solver × Bool :=
  match n with
  | 0 => (s, false)
  | n + 1 =>
    if isAssigned s l then deadScan t tb depth k symScan seen (l + 1) s n else
    let g := s.grp[l]!
    if symScan then
      if s.gsz[g]! != 1 then deadScan t tb depth k symScan seen (l + 1) s n else
      let (s, c) := count t tb s l 0 true
      if c == 0 then ({ s with killer := s.killer.set! depth l }, true)
      else deadScan t tb depth k symScan seen (l + 1) s n
    else
      if (seen >>> g) &&& 1 == 1 || l == k then deadScan t tb depth k symScan seen (l + 1) s n else
      let seen := seen ||| (1 <<< g)
      let (s, c) := count t tb s l 0 false
      if c == 0 then ({ s with killer := s.killer.set! depth l }, true)
      else deadScan t tb depth k symScan seen (l + 1) s n
termination_by structural n

structure Best where
  s : Solver
  best : Nat
  bc : Nat

def INF : Nat := 1 <<< 40

/-- the first term alone in its group with the fewest candidates, under the symmetry -/
def scanSym (t : Target) (tb : Tables) (l : Nat) (acc : Best) (n : Nat) : Best :=
  match n with
  | 0 => acc
  | n + 1 =>
    let s := acc.s
    if s.gsz[s.grp[l]!]! == 1 then
      let (s, c) := count t tb s l acc.bc true
      if c < acc.bc then
        if c == 0 then { s, best := l, bc := 0 } else scanSym t tb (l + 1) { s, best := l, bc := c } n
      else scanSym t tb (l + 1) { acc with s } n
    else scanSym t tb (l + 1) acc n
termination_by structural n

/-- the first unassigned term with the fewest candidates -/
def scanPlain (t : Target) (tb : Tables) (seen : Nat) (l : Nat) (acc : Best) (n : Nat) : Best :=
  match n with
  | 0 => acc
  | n + 1 =>
    let s := acc.s
    if isAssigned s l then scanPlain t tb seen (l + 1) acc n else
    let g := s.grp[l]!
    -- a later term with the same first factor has the same count and never wins
    if (seen >>> g) &&& 1 == 1 then scanPlain t tb seen (l + 1) acc n else
    let seen := seen ||| (1 <<< g)
    let (s, c) := count t tb s l acc.bc false
    if c < acc.bc then
      if c == 0 then { s, best := l, bc := 0 } else scanPlain t tb seen (l + 1) { s, best := l, bc := c } n
    else scanPlain t tb seen (l + 1) { acc with s } n
termination_by structural n

/-- pairs of terms with one first factor are non-decreasing along the term index: is (b, c) out of order? -/
def badInGroup (s : Solver) (l key : Nat) (l2 : Nat) (n : Nat) : Bool :=
  match n with
  | 0 => false
  | n + 1 =>
    if l2 != l && s.grp[l2]! == s.grp[l]! && isAssigned s l2 then
      let k2 := 512 * s.bsel[l2]! + s.csel[l2]!
      if (l2 < l && key < k2) || (l2 > l && key > k2) then true else badInGroup s l key (l2 + 1) n
    else badInGroup s l key (l2 + 1) n
termination_by structural n

def dfs (t : Target) (tb : Tables) (fuel : Nat) (s : Solver) (depth : Nat) : Solver :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
  if s.aborted || s.found then s else
  let s := { s with nodes := s.nodes + 1 }
  if s.nodes > s.maxnodes then { s with aborted := true } else
  let r := s.r
  if s.assigned == (1 <<< r) - 1 then
    if allZero s.res 1 (t.xl - 1) then { s with found := true } else s
  else
  -- his scan takes the first term with the fewest candidates and stops at a term with none.  A node with such a
  -- term is dead whichever term shows it, so that is tested first, cheaply (a count with cap 0 ends at the first
  -- candidate), starting with the term that killed the last node of this depth.
  let symScan := t.sym && depth == 0 && anySingle s 0 r
  let (s, dead) :=
    if s.fastDead then
      let k := s.killer[depth]!
      let (s, deadK) :=
        if !symScan && k < r && !isAssigned s k then
          let (s, c) := count t tb s k 0 false
          (s, c == 0)
        else (s, false)
      if deadK then (s, true) else deadScan t tb depth k symScan 0 0 s r
    else (s, false)
  if dead then s else
  let sb := if symScan then scanSym t tb 0 { s, best := INF, bc := INF } r else { s, best := INF, bc := INF }
  let symNow := sb.best != INF
  let sb := if symNow then sb else scanPlain t tb 0 0 { s := sb.s, best := INF, bc := INF } r
  let s := sb.s
  if sb.best == INF || sb.bc == 0 then s else
  let l := sb.best
  let s := classify t tb s l
  let cands := listPairs tb s symNow sb.bc
  let s := { s with assigned := s.assigned ||| (1 <<< l) }
  let inGroup := s.gsz[s.grp[l]!]! > 1
  let s := cands.foldl (init := s) fun (s : Solver) (p : UInt32) =>
    if s.found || s.aborted then s else
    let b := (p >>> 9).toNat
    let c := (p &&& 511).toNat
    if inGroup && badInGroup s l (512 * b + c) 0 r then s else
    let s := apply t s l b.toUInt64 c.toUInt64 (depth + 1)
    let s := { s with bsel := s.bsel.set! l b, csel := s.csel.set! l c }
    let s := dfs t tb fuel s (depth + 1)
    unapply t s l b.toUInt64 c.toUInt64 (depth + 1)
  { s with assigned := s.assigned ^^^ (1 <<< l) }  -- bit l is set
termination_by structural fuel

/-! ### The root test (cpp/include/rootcut.h; ckern_lib.rs: root_alive) -/

/-- for b in bl: is there a c with the conditions of the tight functionals tl and the slack-1 functionals sl? -/
def rootB (tb : Tables) (t : Target) (tl sl : Array Nat) (ntl nsl : Nat) (c0 bl : M512) (w bits : UInt64)
    (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if bits == 0 then
      if w < 7 then rootB tb t tl sl ntl nsl c0 bl (w + 1) (bl.word (w + 1)) fuel else false
    else
      let b := (w <<< 6) + ctz64 bits
      let bits := bits &&& (bits - 1)
      let cb := tightGo tb.hyp0 t.info0 tl b.toUInt32 0 c0 ntl
      if cb.isZero then rootB tb t tl sl ntl nsl c0 bl w bits fuel
      else
        let cb := slackB t.info0 sl b 0 cb nsl
        if !cb.isZero then true else rootB tb t tl sl ntl nsl c0 bl w bits fuel
termination_by structural fuel

/-- does every term have a pair (b, c), both nonzero, that meets the conditions of the tight and slack-1 functionals
through its first factor?  (after load) -/
def rootAlive (t : Target) (tb : Tables) (s : Solver) : Bool :=
  let tight (x : Nat) : Bool := s.u[x]!.toNat == t.info0.iN[2 * x]!.toNat
  let slack (x : Nat) : Bool := s.u[x]!.toNat == t.info0.iN[2 * x]!.toNat + 1
  (List.range s.r).all fun l =>
    if s.grp[l]! != l then true else  -- an equal first factor was tested
    let xs := t.xsOf[s.a[l]!]!
    -- the functionals in increasing order, as the bit loops of ckern_lib.rs take them
    let tl := xs.filter tight
    let sl := xs.filter slack
    let c0 := (andSets t.info0.rowC tl 0 M512.all tl.size).clr0
    let bl := (andSets t.info0.colC tl 0 M512.all tl.size).clr0
    rootB tb t tl sl tl.size sl.size c0 bl 0 bl.w0 600

/-! ### A found assignment -/

/-- is the assignment found a decomposition of the target? -/
def verify (t : Target) (s : Solver) : Bool :=
  let nx := Nat.log2 t.xl
  (List.range nx).all fun x => (List.range 9).all fun y => (List.range 9).all fun z =>
    let v := forUpTo s.r 0 fun l v =>
      v ^^^ (((s.a[l]! >>> x) &&& 1) &&& ((s.bsel[l]! >>> y) &&& 1) &&& ((s.csel[l]! >>> z) &&& 1))
    v == t.tt[x * 81 + y * 9 + z]!.toNat

/-- the result of one instance: verdict (0 UNSAT, 1 SAT, 2 over the node limit), nodes, hyperplane fail,
root fail, SAT verified -/
structure Outcome where
  verdict : Nat
  nodes : Nat
  hp : Bool
  root : Bool
  ok : Bool

/-- solve one instance with the solver s (whose killer table carries over, as in ckern.rs) -/
def solveOne (t : Target) (tb : Tables) (s : Solver) (inst : Array Nat) (maxnodes : Nat) (useRoot : Bool) :
    Solver × Outcome :=
  let s := { s with maxnodes }
  let (s, pre) := s.load t inst
  if !pre then (s, { verdict := 0, nodes := 0, hp := true, root := false, ok := true }) else
  if useRoot && !rootAlive t tb s then (s, { verdict := 0, nodes := 0, hp := false, root := true, ok := true }) else
  let s := dfs t tb (s.r + 2) s 0
  let verdict := if s.found then 1 else if s.aborted then 2 else 0
  let ok := if s.found then verify t s else true
  (s, { verdict, nodes := s.nodes, hp := false, root := false, ok })

end Leancal
