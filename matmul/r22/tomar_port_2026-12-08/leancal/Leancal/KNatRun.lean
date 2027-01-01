/-
Leancal/KNatRun.lean: the target of Leancal/Kern.lean in the layout of Leancal/KNat.lean, and the search of KNat over
all instances.  Compiled code: the gate (leancal --knat) and the generator of the kernel tests use it.
-/
import Leancal.Kern
import Leancal.KNat
import Leancal.KCert

namespace Leancal.KNat
open Leancal

/-- the residual of one functional in the layout of KNat: row y at bit 18y, row z of the transpose at 162 + 18z -/
def resOf (r : Res) : Nat :=
  forUpTo 9 0 fun y acc =>
    acc ||| ((rowOf r.r0 r.r1 y.toUInt64).toNat <<< (18 * y)) |||
      ((rowOf r.t0 r.t1 y.toUInt64).toNat <<< (162 + 18 * y))

def ofM512 (m : M512) : Nat :=
  m.w0.toNat ||| (m.w1.toNat <<< 64) ||| (m.w2.toNat <<< 128) ||| (m.w3.toNat <<< 192) |||
  (m.w4.toNat <<< 256) ||| (m.w5.toNat <<< 320) ||| (m.w6.toNat <<< 384) ||| (m.w7.toNat <<< 448)

/-- n entries of 512 bits: entry j the set of v with v.(j << shift) odd -/
def oddTable (n shift : Nat) : Nat :=
  forUpTo n 0 fun j acc =>
    let s := forUpTo 512 0 fun v s => if parityOdd (v &&& (j <<< shift)) then s ||| (1 <<< v) else s
    acc ||| (s <<< (512 * j))

def KTarget.ofTarget (tb : Tables) (t : Target) : KTarget :=
  let xl := t.xl
  let k := Nat.log2 xl
  let mx8 := 2 ^ (8 * xl) - 1
  let l8 := mx8 / 255
  let res0 := forUpTo xl 0 fun x acc => acc ||| (resOf t.res0[x]! <<< (324 * x))
  let xs8 := forUpTo xl 0 fun a acc => acc ||| (walsh a 8 k <<< (8 * xl * a))
  let lone := (2 ^ (324 * xl) - 1) / (2 ^ 324 - 1)
  let lgT := forUpTo 512 0 fun k acc => acc ||| (k <<< (9 * (2 ^ k % 523)))
  let lgXT := forUpTo 512 0 fun x acc => acc ||| (x <<< (9 * (2 ^ (8 * x) % 1031)))
  -- xl k sym res0 rk0 info0 xs8 oddLo oddHi orbitMin mx8 l8 h8 c127 lgT lgXT lone lf18 lm18 lm162 lidaug lguard l15
  let t0 : KTarget := KTarget.mk xl k t.sym res0 0 0 xs8 (oddTable 32 0) (oddTable 16 5) (ofM512 tb.orbitMin)
    mx8 l8 (128 * l8) (127 * l8) lgT lgXT
    lone (lone * F18) (lone * M18) (lone * M162) (lone * IDAUG) (lone <<< 162) (lone * 15)
  let (rk0, info0) := forUpTo xl (0, 0) fun x (rk, inf) =>
    let ec := elim (colsOf res0 x ||| IDAUG)
    let er := elim (rowsOf res0 x ||| IDAUG)
    (rk ||| (ec.rank <<< (8 * x)), inf ||| (infoOfK t0 ec.toLane er.toLane <<< (2048 * x)))
  { t0 with rk0 := rk0, info0 := info0 }

/-- the ranks and the information of all functionals of the target from the eliminations of all lanes at once (and
the spaces from `spaces`): they must equal rk0 and info0, which come from one elimination and one `kmask` at a time -/
def lanesCheck (t : KTarget) : Bool :=
  let ec := elimAll t (((t.res0 >>> 162) &&& t.lm162) ||| t.lidaug)
  let er := elimAll t ((t.res0 &&& t.lm162) ||| t.lidaug)
  rank8 t ec.free == t.rk0 && infoLanes t ec er t.l8 0 == t.info0

/-- an instance in one number: first factor l at bit 9l -/
def packInst (inst : Array Nat) : Nat :=
  (inst.foldl (init := (0, 0)) fun (acc, l) a => (acc ||| (a <<< (9 * l)), l + 1)).1

/-- the instances in order with one killer table, as with one thread in ckern.rs, by the scans: what each search
returns (with its hints), and whether its hyperplane count failed -/
def solveAllK (kt : KTarget) (insts : Array (Array Nat)) (maxnodes : Nat) : Array (KOut × Bool) :=
  (insts.foldl (init := (KILL0, Array.emptyWithCapacity insts.size)) fun (killer, acc) inst =>
    let (o, hp) := solveOne kt inst.size (packInst inst) maxnodes killer false false noImprove 0
    (o.killer, acc.push (o, hp))).2

/-- the hints of one instance for the kernel: the hints that the scans recorded (hs), with the cheapest dead term at
each dead node -/
def improveHints (kt : KTarget) (inst : Array Nat) (maxnodes hs : Nat) : Nat :=
  (solveOne kt inst.size (packInst inst) maxnodes KILL0 true true
    (fun lf nd assigned symScan l => (cheapestDead kt lf nd assigned symScan l, 0, 1)) hs).1.hints

/-- the hints of one instance with the certificates of emptiness (see `Cert.certify`), from the hints hs that the
scans recorded: (hints, certificates, their length in bits) -/
def certHints (kt : KTarget) (inst : Array Nat) (maxnodes hs : Nat) : Nat × Nat × Nat :=
  let o := (solveOne kt inst.size (packInst inst) maxnodes KILL0 true true (Cert.certify kt) hs).1
  (o.hints, o.cs, o.cpos)

/-- the hints of the instances: those that the scans recorded (resK: the results of `solveAllK`), with the cheapest
dead terms if improve -/
def hintsK (kt : KTarget) (insts : Array (Array Nat)) (maxnodes : Nat) (resK : Array (KOut × Bool)) (improve : Bool) :
    Array Nat :=
  (insts.zip resK).map fun (inst, r) => if improve then improveHints kt inst maxnodes r.1.hints else r.1.hints

/-- hints as one hexadecimal number, as ../kernel/ckern.rs --hints-out writes them -/
def hexOfNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def natOfHex (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)) 0

/-- the instances by their hints, as the kernel theorems run them: no killer table -/
def followAllK (kt : KTarget) (insts : Array (Array Nat)) (maxnodes : Nat) (hs : Array Nat) : Array (KOut × Bool) :=
  (insts.zip hs).map fun (inst, h) => solveOne kt inst.size (packInst inst) maxnodes KILL0 true false noImprove h

/-- the instances by their hints and their certificates of emptiness (see `certCheck`), as the kernel theorems with
certificates run them -/
def followAllKC (kt : KTarget) (insts : Array (Array Nat)) (maxnodes : Nat) (hs cs : Array Nat) :
    Array (KOut × Bool) :=
  ((insts.zip hs).zip cs).map fun ((inst, h), c) =>
    solveOne kt inst.size (packInst inst) maxnodes KILL0 true false noImprove h c

end Leancal.KNat
