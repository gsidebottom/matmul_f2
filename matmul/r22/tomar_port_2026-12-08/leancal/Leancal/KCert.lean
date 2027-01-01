/-
Leancal/KCert.lean: the certificates of emptiness of the dead nodes (compiled code only; see `certCheck` in
Leancal/KNat.lean for what a certificate shows and how the kernel checks it).

For a dead node of the search by the hints, `certify` looks at each unassigned term and each side (b or c) and builds
the certificate with the fewest lanes plus 4 a functional:
- the lanes E: a basis of the space orthogonal to B0, the intersection of the column spaces of the tight functionals
  of the term, from their left kernels; the functionals one at a time, the one that adds most first;
- the groups: for each nonzero value of B0, the smallest refutation (lanes P and K, at most 4); or, if it has fewer
  groups, one shape that refutes each value of a basis of B0 (linear).  The shapes use the first `SHAPE_T` tight
  functionals of the term, at most `SHAPES` shapes;
- the witness lanes that show each of its functionals tight (see `certCheck`).
A certificate has at most 32 lanes.  Without one, the node keeps the count, with the cheapest dead term.  The theorems
do not refer to this code: the search takes it as a function (`Improve`).
-/
import Leancal.KNat

namespace Leancal.KNat
namespace Cert

/-- parity of v < 512 -/
def PAR : Array Bool := (Array.range 512).map fun v => Id.run do
  let mut x := v
  let mut p := false
  for _ in [0:9] do
    if x &&& 1 == 1 then p := !p
    x := x >>> 1
  return p

@[inline] def par (v : Nat) : Bool := PAR[v &&& 511]!

/-- the reduced basis of the span of vs: (pivot, vector), in the order of insertion -/
def basisOf (vs : Array Nat) : Array (Nat × Nat) := Id.run do
  let mut bs : Array (Nat × Nat) := #[]
  for v0 in vs do
    let mut v := v0
    for (p, b) in bs do
      if (v >>> p) &&& 1 == 1 then v := v ^^^ b
    if v != 0 then
      let p := Nat.log2 v
      bs := bs.map fun (q, b) => if (b >>> p) &&& 1 == 1 then (q, b ^^^ v) else (q, b)
      bs := bs.push (p, v)
  return bs

/-- v reduced by a reduced basis -/
def reduce (bs : Array (Nat × Nat)) (v0 : Nat) : Nat := Id.run do
  let mut v := v0
  for (p, b) in bs do
    if (v >>> p) &&& 1 == 1 then v := v ^^^ b
  return v

/-- the reduced basis with the vector v (reduced by it, nonzero) added -/
def insertBasis (bs : Array (Nat × Nat)) (v : Nat) : Array (Nat × Nat) :=
  let p := Nat.log2 v
  (bs.map fun (q, b) => if (b >>> p) &&& 1 == 1 then (q, b ^^^ v) else (q, b)).push (p, v)

/-- a basis of {x : r.x = 0 for every r in rows} -/
def kernelBasis (rows : Array Nat) : Array Nat := Id.run do
  let bs := basisOf rows
  let mut out := #[]
  for f in [0:9] do
    if !(bs.any fun (p, _) => p == f) then
      let mut x := 1 <<< f
      for (p, b) in bs do
        if (b >>> f) &&& 1 == 1 then x := x ||| (1 <<< p)
      out := out.push x
  return out

/-- a residual from one side: from the side of c, the transpose -/
structure F where
  rows : Array Nat
  colset : Nat
  lker : Array Nat     -- w with w^T R = 0
  rker : Array Nat     -- x with R x = 0
  pre : Array Nat      -- pre[b] = x + 1 for the smallest x with R x = b, 0 if none
  deriving Inhabited

/-- the sums of the vectors vs[i] over the bits i of x, for x < 512 (vs: nine vectors): R x for the columns of R,
w^T R for its rows -/
def images (vs : Array Nat) : Array Nat := Id.run do
  let mut im := Array.replicate 512 0
  for x in [1:512] do
    let lb := x ^^^ (x &&& (x - 1))
    im := im.set! x (im[x ^^^ lb]! ^^^ vs[Nat.log2 lb]!)
  return im

/-- the residual in a lane of 324 bits (rows at bit 18y, columns at 162 + 18z), from the side of b or of c (tr) -/
def mkF (lane : Nat) (tr : Bool) : F := Id.run do
  let r0 := (Array.range 9).map fun y => (lane >>> (18 * y)) &&& 511
  let c0 := (Array.range 9).map fun z => (lane >>> (162 + 18 * z)) &&& 511
  let (rows, cols) := if tr then (c0, r0) else (r0, c0)
  let im := images cols
  let mut pre := Array.replicate 512 0
  let mut colset := 0
  for x in [0:512] do
    let b := im[x]!
    if pre[b]! == 0 then
      pre := pre.set! b (x + 1)
      colset := colset ||| (1 <<< b)
  return ⟨rows, colset, kernelBasis cols, kernelBasis rows, pre⟩

/-- v as a sum of one vector from the span of each part: the vectors, or none (the elimination of gen_certs.py) -/
def solveComb (v0 : Nat) (parts : Array (Array Nat)) : Option (Array Nat) := Id.run do
  let gens := (parts.mapIdx fun i p => p.map fun k => (i, k)).flatten
  let mut rows : Array (Nat × Nat × Nat) := #[]
  for gi in [0:gens.size] do
    let mut vec := gens[gi]!.2
    let mut mk := 1 <<< gi
    for (p, b, m) in rows do
      if (vec >>> p) &&& 1 == 1 then
        vec := vec ^^^ b
        mk := mk ^^^ m
    if vec != 0 then
      let p := Nat.log2 vec
      rows := rows.map fun (q, b, m) => if (b >>> p) &&& 1 == 1 then (q, b ^^^ vec, m ^^^ mk) else (q, b, m)
      rows := rows.push (p, vec, mk)
  let mut v := v0
  let mut mk := 0
  for (p, b, m) in rows do
    if (v >>> p) &&& 1 == 1 then
      v := v ^^^ b
      mk := mk ^^^ m
  if v != 0 then return none
  let mut out := Array.replicate parts.size 0
  for gi in [0:gens.size] do
    if (mk >>> gi) &&& 1 == 1 then out := out.modify gens[gi]!.1 (· ^^^ gens[gi]!.2)
  return some out

/-- the k-subsets of xs, in the order of itertools.combinations -/
partial def combos (xs : Array Nat) (k : Nat) : Array (Array Nat) :=
  if k == 0 then #[#[]] else Id.run do
    let mut out := #[]
    for i in [0:xs.size] do
      for rest in combos (xs.extract (i + 1) xs.size) (k - 1) do
        out := out.push (#[xs[i]!] ++ rest)
    return out

/-- a lane of a certificate: kind (0 P, 1 K, 2 E, 3 Wb1, 4 Wc1, 5 Wb0, 6 Wc0), functional, vector -/
abbrev Lane := Nat × Nat × Nat

/-- the lanes of the shape (sp, q) that refute value b, or none -/
def refuteShape (fs : Array F) (b : Nat) (sp q : Array Nat) : Option (Array Lane) := Id.run do
  let mut v := 0
  for x in sp do v := v ^^^ (fs[x]!.pre[b]! - 1)
  let parts := (sp.map fun x => fs[x]!.rker) ++ (q.map fun y => fs[y]!.rker)
  -- first the test whether v is in the span, without the decomposition
  let mut bs : Array (Nat × Nat) := #[]
  for p in parts do
    for k in p do
      let r := reduce bs k
      if r != 0 then bs := insertBasis bs r
  if reduce bs v != 0 then return none
  match solveComb v parts with
  | none => return none
  | some sol =>
    let ps := sp.mapIdx fun i x => ((0 : Nat), x, (fs[x]!.pre[b]! - 1) ^^^ sol[i]!)
    let ks := q.mapIdx fun j y => ((1 : Nat), y, sol[sp.size + j]!)
    return some (ps ++ ks)

/-- the shapes (sp, q) in the order of the search: sizes 2 to 4, then 1 or 3 lanes P, then the subsets in order; at
most `SHAPES` of them -/
def SHAPES : Nat := 20000
/-- the shapes use the first `SHAPE_T` tight functionals only -/
def SHAPE_T : Nat := 12
def shapesOf (t0 : Array Nat) : Array (Array Nat × Array Nat) := Id.run do
  let t := t0.extract 0 SHAPE_T
  let mut out := #[]
  for size in [2:5] do
    for ns in [1, 3] do
      if ns ≤ size && ns ≤ t.size then
        let nq := size - ns
        for sp in combos t ns do
          let rest := t.filter fun x => !sp.contains x
          if nq ≤ rest.size then
            for q in combos rest nq do
              if out.size < SHAPES then out := out.push (sp, q)
  return out

/-- the fewest lanes that refute value b (b in the column spaces of the tight functionals; sh: their shapes) -/
def refute (fs : Array F) (sh : Array (Array Nat × Array Nat)) (b : Nat) : Option (Array Lane) := Id.run do
  for (sp, q) in sh do
    if let some r := refuteShape fs b sp q then return some r
  return none

/-- one shape that refutes each value of a basis: the groups, or none -/
def refuteLinear (fs : Array F) (sh : Array (Array Nat × Array Nat)) (bv : Array Nat) :
    Option (Array (Array Lane)) := Id.run do
  for (sp, q) in sh do
    let mut gs := #[]
    let mut ok := true
    for b in bv do
      if ok then
        match refuteShape fs b sp q with
        | some r => gs := gs.push r
        | none => ok := false
    if ok then return some gs
  return none

/-- the witness lanes that show X tight at the node (see `certCheck`), from the residual of the parent rp (rows at
bit 18y) and the last assignment (bp, cp); d = u_p(X) - rank_p(X) -/
def witnesses (x : Nat) (rp : Array Nat) (bp cp d : Nat) : Array Lane := Id.run do
  if d == 0 then return #[]
  let cols := (Array.range 9).map fun z => (Array.range 9).foldl (init := 0) fun c y =>
    c ||| (((rp[y]! >>> z) &&& 1) <<< y)
  let ri := images rp      -- w^T R
  let ci := images cols    -- R k
  let lk := (List.range 511).map (· + 1) |>.find? fun w => ri[w]! == 0 && par (w &&& bp)
  let rk := (List.range 511).map (· + 1) |>.find? fun k => ci[k]! == 0 && par (k &&& cp)
  if d == 2 then
    return #[(3, x, lk.getD 0), (4, x, rk.getD 0)]
  if let some w := lk then return #[(3, x, w)]
  if let some k := rk then return #[(4, x, k)]
  let xv := ((List.range 512).find? fun v => ci[v]! == bp).getD 0
  let yv := ((List.range 512).find? fun v => ri[v]! == cp).getD 0
  return #[(6, x, xv), (5, x, yv)]

/-- a certificate: its cost, side, groups, lanes E, witness lanes, functionals, values, linear -/
structure C where
  cost : Nat
  side : Nat
  groups : Array (Array Lane)
  e : Array Lane
  w : Array Lane
  funcs : Array Nat
  vals : Array Nat
  lin : Nat

/-- the certificate of a term from one side (fs: the residuals from that side; tight: the tight functionals of the
term in increasing order; wit X: the witness lanes of X), or none -/
def certificate (fs : Array F) (tight : Array Nat) (wit : Nat → Array Lane) (side : Nat) : Option C := Id.run do
  if tight.isEmpty then return none
  let mut b0 := (1 <<< 512) - 1
  for x in tight do b0 := b0 &&& fs[x]!.colset
  let vals := (Array.range 511).map (· + 1) |>.filter fun v => (b0 >>> v) &&& 1 == 1
  -- B0 is a space of 2^dim elements
  let dim := Nat.log2 (pop512 b0)
  let need := 9 - dim
  -- the lanes E: the functional whose left kernel adds most to the span so far (bs, reduced), first
  let mut e : Array Lane := #[]
  let mut bs : Array (Nat × Nat) := #[]
  let mut used : Array Nat := #[]
  while bs.size < need do
    let mut best := none
    let mut bk := (0, 0)
    for x in tight do
      if !used.contains x then
        let mut tmp := bs
        for w in fs[x]!.lker do
          let r := reduce tmp w
          if r != 0 then tmp := insertBasis tmp r
        let k := (tmp.size, 1000 - (wit x).size)
        if best.isNone || k.1 > bk.1 || (k.1 == bk.1 && k.2 > bk.2) then
          best := some x
          bk := k
    let some x := best | return none
    used := used.push x
    for w in fs[x]!.lker do
      let r := reduce bs w
      if r != 0 then
        bs := insertBasis bs r
        e := e.push (2, x, w)
  -- the groups
  let bv := Id.run do
    let mut bb : Array (Nat × Nat) := #[]
    for v in vals do
      if bb.size < dim then
        let r := reduce bb v
        if r != 0 then bb := insertBasis bb r
    return bb.map (·.2) |>.qsort (· < ·)
  let sh := shapesOf tight
  let lin := if bv.size ≥ 2 then refuteLinear fs sh bv else none
  let mut groups : Option (Array (Array Lane)) := none
  if vals.size ≤ 8 then
    let mut gs := #[]
    let mut ok := true
    for b in vals do
      if ok then
        match refute fs sh b with
        | some r => gs := gs.push r
        | none => ok := false
    if ok then groups := some gs
  let mut gvals := vals
  let mut linear := 0
  if let some l := lin then
    if groups.isNone || l.size < (groups.getD #[]).size then
      groups := some l
      gvals := bv
      linear := 1
  let some gs := groups | return none
  let mut funcs : Array Nat := #[]
  for (_, x, _) in e do
    if !funcs.contains x then funcs := funcs.push x
  for g in gs do
    for (_, x, _) in g do
      if !funcs.contains x then funcs := funcs.push x
  funcs := funcs.qsort (· < ·)
  let w := (funcs.map wit).flatten
  let m := 4 * gs.size + e.size + w.size
  if m > 32 then return none
  return some ⟨m + 4 * funcs.size, side, gs, e, w, funcs, gvals, linear⟩

/-- the record of a certificate (see `certCheck`) and its length -/
def record (c : C) : Nat × Nat := Id.run do
  let mut lanes : Array Lane := #[]
  for g in c.groups do
    let mut blk := g.filter (·.1 == 0) ++ g.filter (·.1 == 1)
    let f0 := blk[0]!.2.1
    while blk.size < 4 do blk := blk.push (1, f0, 0)
    lanes := lanes ++ blk
  lanes := lanes ++ c.e ++ c.w
  let m := lanes.size
  let gN := c.groups.size
  let mut bits := 1 ||| (c.side <<< 1) ||| (c.funcs.size <<< 2) ||| (m <<< 8) ||| (gN <<< 14) ||| (c.lin <<< 18)
  let mut off := 19
  for v in c.vals do
    bits := bits ||| (v <<< off)
    off := off + 9
  for (_, _, v) in lanes do
    bits := bits ||| (v <<< off)
    off := off + 9
  for kind in [0, 3, 4, 5, 6] do
    let mut mk := 0
    for i in [0:m] do
      if lanes[i]!.1 == kind then mk := mk ||| (1 <<< i)
    bits := bits ||| (mk <<< off)
    off := off + m
  for x in c.funcs do
    let mut cm := 0
    for i in [0:m] do
      if lanes[i]!.2.1 == x then cm := cm ||| (1 <<< i)
    bits := bits ||| ((x ||| (cm <<< 9)) <<< off)
    off := off + 9 + m
  return (bits, off)

/-- the certificate of a dead node with the fewest lanes plus 4 a functional, over the unassigned terms (without the
symmetry of the root) and both sides: (term, record, length); without one, (the cheapest dead term, 0, 1) -/
def certify (t : KTarget) (lf : KLeaf) (nd : KNode) (assigned : Nat) (symScan : Bool) (l0 : Nat) : Nat × Nat × Nat :=
  Id.run do
  let lane (x : Nat) : Nat := (nd.res >>> (324 * x)) &&& M324
  let xp := xsOf t nd.la
  let pt := pat nd.lb nd.lc
  -- the residuals of the tight functionals, from both sides
  let mut fb : Array F := Array.replicate t.xl ⟨#[], 0, #[], #[], #[]⟩
  let mut fc : Array F := Array.replicate t.xl ⟨#[], 0, #[], #[], #[]⟩
  for x in [1:t.xl] do
    if (nd.tight >>> (8 * x)) &&& 1 == 1 then
      fb := fb.set! x (mkF (lane x) false)
      fc := fc.set! x (mkF (lane x) true)
  -- the witness lanes of each tight functional, once
  let mut wits : Array (Array Lane) := Array.replicate t.xl #[]
  for x in [1:t.xl] do
    if (nd.tight >>> (8 * x)) &&& 1 == 1 then
      let inxs := (xp >>> (8 * x)) &&& 1
      let d := ((nd.u >>> (8 * x)) &&& 255) + inxs - ((nd.prk >>> (8 * x)) &&& 255)
      if d != 0 then
        let lp := lane x ^^^ (if inxs == 1 then pt else 0)
        wits := wits.set! x (witnesses x ((Array.range 9).map fun y => (lp >>> (18 * y)) &&& 511) nd.lb nd.lc d)
  let wit (x : Nat) : Array Lane := wits[x]!
  let mut best : Option (Nat × C) := none
  for l in [0:lf.r] do
    if (assigned >>> l) &&& 1 == 0 && !(symScan && isSingle lf l) then
      let a := faOf lf l
      let tight := (Array.range t.xl).filter fun x =>
        x != 0 && ((xsOf t a &&& nd.tight) >>> (8 * x)) &&& 1 == 1
      for (side, fs) in [(0, fb), (1, fc)] do
        if let some c := certificate fs tight wit side then
          if best.isNone || c.cost < (best.map (·.2.cost)).getD 0 then best := some (l, c)
  match best with
  | none => return (cheapestDead t lf nd assigned symScan l0, 0, 1)
  | some (l, c) =>
    let (bits, n) := record c
    return (l, bits, n)

end Cert
end Leancal.KNat
