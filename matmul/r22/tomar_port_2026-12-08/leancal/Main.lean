/-
leancal: the driver of Leancal.Kern, with the options of ../kernel/ckern.rs.

usage: leancal [--target TENSORFILE | --E e1,e2,..] [--maxnodes N] [--nodes-out FILE] [--max N] [--nosym]
               [--plain-scan] [--root] [--repeat K] [--knat [--improve] [--hints-in F] [--hints-out F] [--certs-in F] [--certs [--certs-out F]]] INSTANCES
  INSTANCES: one line per instance, "v1 .. vR" or "tag: v1 .. vR"; with --E the values are 9-bit matrices and are
  reduced modulo E; with --target (lines "x y z") they are in the coordinates of the target.  Without --target and
  --E the target is <3,3,3>.
  --root: the root test of ckern_lib.rs (root_alive) before the search, as admis does.
  --repeat K: solve the instances K times (for timing); the output is of the last pass.
  --knat: the search of Leancal/KNat.lean (written for the kernel) in place of Leancal/Kern.lean; no root test.
    After it, the search by the hints that it recorded must give the same verdicts and node counts.
  --improve: with --knat, the hints with the cheapest dead terms (as in the kernel theorems; slow, about 0.2 s a leaf).
  --hints-in F: with --knat, the hints of the file F ("NODES HEX" a line, as ../kernel/ckern.rs --hints-out writes).
  --hints-out F: with --knat, write the hints that the search by the hints used, in that form.
  --certs-in F: with --knat, the hints and the certificates of emptiness of the file F ("NODES HINTS CERTS BITS" a
    line, hexadecimal; see certCheck in Leancal/KNat.lean): the search by them must give the verdicts and the node
    counts of the scans, and read every certificate.
  --certs: with --knat, write the certificates of emptiness (Leancal/KCert.lean) after the hints, and run the search
    by them in the same way.  --certs-out F: write them in the form of --certs-in.
One thread.  The time of the search alone is printed in nanoseconds.
-/
import Leancal

open Leancal

/-- the quotient map of ckern.rs for --E: a 9-bit value -> its coordinates modulo E; and the quotient dimension -/
def quotientMap (e : List Nat) : Array Nat × Nat := Id.run do
  let mut basis : Array (Nat × Nat) := #[]
  for v0 in e do
    let mut v := v0
    for pb in basis do
      if (v >>> pb.1) &&& 1 == 1 then v := v ^^^ pb.2
    if v != 0 then
      let p := Nat.log2 v
      basis := basis.map fun pb => if (pb.2 >>> p) &&& 1 == 1 then (pb.1, pb.2 ^^^ v) else pb
      basis := basis.push (p, v)
  let piv := basis.map (·.1)
  let comp := (List.range 9).filter fun x => !piv.contains x
  let mut lt : Array Nat := Array.replicate 512 0
  for a in [0:512] do
    let mut r := a
    for pb in basis do
      if (r >>> pb.1) &&& 1 == 1 then r := r ^^^ pb.2
    let mut o := 0
    for (c, i2) in comp.zipIdx do
      if (r >>> c) &&& 1 == 1 then o := o ||| (1 <<< i2)
    lt := lt.set! a o
  return (lt, comp.length)

def matmulTensor (lt : Array Nat) : ByteArray := Id.run do
  let mut tt : ByteArray := ⟨Array.replicate 729 0⟩
  for i3 in [0:3] do
    for j in [0:3] do
      for k in [0:3] do
        let (x, y, z) := (3 * i3 + j, 3 * j + k, 3 * k + i3)
        let lx := lt[1 <<< x]!
        for xp in [0:9] do
          if (lx >>> xp) &&& 1 == 1 then
            tt := tt.set! (xp * 81 + y * 9 + z) (tt[xp * 81 + y * 9 + z]! ^^^ 1)
  return tt

structure Opts where
  target : Option String := none
  e : Option (List Nat) := none
  inst : Option String := none
  nodesOut : Option String := none
  maxnodes : Nat := 1 <<< 62
  maxInst : Nat := 1 <<< 62
  nosym : Bool := false
  plainScan : Bool := false
  root : Bool := false
  repeat_ : Nat := 1
  knat : Bool := false
  improve : Bool := false
  hintsIn : Option String := none
  hintsOut : Option String := none
  certsIn : Option String := none
  certs : Bool := false
  certsOut : Option String := none

partial def parseArgs (args : List String) (o : Opts) : Opts :=
  match args with
  | "--target" :: f :: rest => parseArgs rest { o with target := some f }
  | "--E" :: l :: rest => parseArgs rest { o with e := some ((l.splitOn ",").map String.toNat!) }
  | "--nodes-out" :: f :: rest => parseArgs rest { o with nodesOut := some f }
  | "--maxnodes" :: n :: rest => parseArgs rest { o with maxnodes := n.toNat! }
  | "--max" :: n :: rest => parseArgs rest { o with maxInst := n.toNat! }
  | "--nosym" :: rest => parseArgs rest { o with nosym := true }
  | "--plain-scan" :: rest => parseArgs rest { o with plainScan := true }
  | "--root" :: rest => parseArgs rest { o with root := true }
  | "--repeat" :: n :: rest => parseArgs rest { o with repeat_ := n.toNat! }
  | "--knat" :: rest => parseArgs rest { o with knat := true }
  | "--improve" :: rest => parseArgs rest { o with improve := true }
  | "--hints-in" :: f :: rest => parseArgs rest { o with hintsIn := some f }
  | "--hints-out" :: f :: rest => parseArgs rest { o with hintsOut := some f }
  | "--certs-in" :: f :: rest => parseArgs rest { o with certsIn := some f }
  | "--certs" :: rest => parseArgs rest { o with certs := true }
  | "--certs-out" :: f :: rest => parseArgs rest { o with certsOut := some f }
  | f :: rest => parseArgs rest { o with inst := some f }
  | [] => o

def main (args : List String) : IO UInt32 := do
  let o := parseArgs args {}
  let some instFile := o.inst | do IO.eprintln "no instance file"; return 1
  let tb := Tables.new
  -- the target, and the map from the values of the instance file to its coordinates
  let mut tt : ByteArray := ⟨Array.replicate 729 0⟩
  let mut lt : Array Nat := Array.range 512
  let mut xlTarget := 512
  if let some tf := o.target then
    for line in (← IO.FS.lines tf) do
      let v := parseInts line
      if v.size == 3 then
        let i := v[0]! * 81 + v[1]! * 9 + v[2]!
        tt := tt.set! i (tt[i]! ^^^ 1)
    let mut mx := 0
    for x in [0:9] do
      if (List.range 81).any (fun k => tt[x * 81 + k]! != 0) then mx := x
    xlTarget := 1 <<< (mx + 1)
  else if let some e := o.e then
    let (l, dq) := quotientMap e
    lt := l
    tt := matmulTensor lt
    xlTarget := 1 <<< dq
  else
    tt := matmulTensor lt
  -- the instances
  let lines ← IO.FS.lines instFile
  let mut insts : Array (Array Nat) := #[]
  for line in lines do
    if insts.size ≥ o.maxInst then break
    let v := parseInts line
    if v.isEmpty then continue
    let a := v.map fun x => lt[x &&& 511]!
    if a.any (· == 0) then
      IO.eprintln "a first factor inside E"; return 1
    insts := insts.push a
  let orA := insts.foldl (init := 0) fun acc p => p.foldl (init := acc) (· ||| ·)
  let mut xl := xlTarget
  while xl < 512 && orA ≥ xl do xl := xl <<< 1
  let t0 ← IO.monoNanosNow
  let t := Target.new tb tt xl (!o.nosym)
  let s0 := Solver.new t
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"target: {xl - 1} functionals, symmetry {if t.sym then "on" else "off"}; {insts.size} instances of {(insts[0]?.map (·.size)).getD 0} terms; set-up {(t1 - t0) / 1000000} ms"
  if o.knat then
    if o.root then
      IO.eprintln "--knat has no root test"; return 1
    let kt := KNat.KTarget.ofTarget tb t
    let t2 ← IO.monoNanosNow
    IO.eprintln s!"knat: layout of the target {(t2 - t1) / 1000000} ms"
    if !KNat.lanesCheck kt then
      IO.eprintln "knat: the eliminations of all lanes differ from those of one lane at a time"; return 1
    let mut resK : Array (KNat.KOut × Bool) := #[]
    let mut timesK : Array Nat := #[]
    for _ in [0:o.repeat_] do
      let a ← IO.monoNanosNow
      resK := KNat.solveAllK kt insts o.maxnodes
      let nodes := resK.foldl (init := 0) fun n r => n + r.1.nodes
      let b ← IO.monoNanosNow
      timesK := timesK.push (b - a)
      IO.eprintln s!"pass: {nodes} nodes, {b - a} ns"
    -- the search by the hints that the scans recorded (with --improve: with the cheapest dead terms, as in the kernel
    -- theorems), as the kernel theorems run it
    let a0 ← IO.monoNanosNow
    let cl ← match o.certsIn with
      | some f => do pure ((← IO.FS.lines f).filter (· != ""))
      | none => pure #[]
    if o.certsIn.isSome && cl.size != insts.size then
      IO.eprintln s!"knat: the certificate file has {cl.size} lines for {insts.size} instances"; return 1
    let csK := cl.map fun l => KNat.natOfHex ((l.splitOn " ").getD 2 "0")
    let hsK ← match (if o.certsIn.isSome then o.certsIn else o.hintsIn) with
      | some f => do
        let ls := (← IO.FS.lines f).filter (· != "")
        if ls.size != insts.size then
          IO.eprintln s!"knat: {f} has {ls.size} lines for {insts.size} instances"; return 1
        pure (ls.map fun l => KNat.natOfHex ((l.splitOn " ").getD 1 "0"))
      | none => pure (KNat.hintsK kt insts o.maxnodes resK o.improve)
    let n0 := hsK.foldl (init := 0) fun n h => n + h % 2
    let a ← IO.monoNanosNow
    let fol := if o.certsIn.isSome then KNat.followAllKC kt insts o.maxnodes hsK csK
      else KNat.followAllK kt insts o.maxnodes hsK
    let bad := (fol.zip resK).foldl (init := 0) fun n (f, r) =>
      if f.2 == r.2 && f.1.flags == r.1.flags && f.1.nodes == r.1.nodes && f.1.cs == 0 then n else n + 1
    let b ← IO.monoNanosNow
    if let some f := o.hintsOut then
      let h ← IO.FS.Handle.mk f .write
      for (r, hs) in resK.zip hsK do
        h.putStrLn s!"{r.1.nodes} {KNat.hexOfNat hs}"
    let kind := if o.certsIn.isSome then " and certificates of the file" else if o.hintsIn.isSome then " of the file"
      else if o.improve then " with the cheapest dead terms" else ""
    IO.eprintln (s!"knat: the search by the hints{kind}: " ++
      s!"{fol.size - bad} of {fol.size} instances give the verdict and " ++
      s!"the node count of the scans; {b - a} ns (the hints took {a - a0} ns; {n0})")
    if bad != 0 then return 1
    if o.certs then
      -- the certificates, from the hints of the scans (or of the file), then the search by them
      let c0 ← IO.monoNanosNow
      let ch := (insts.zip hsK).map fun (inst, h) => KNat.certHints kt inst o.maxnodes h
      let nbits := ch.foldl (init := 0) fun n c => n + c.2.2
      let c1 ← IO.monoNanosNow
      let folc := KNat.followAllKC kt insts o.maxnodes (ch.map (·.1)) (ch.map (·.2.1))
      let badc := (folc.zip resK).foldl (init := 0) fun n (f, r) =>
        if f.2 == r.2 && f.1.flags == r.1.flags && f.1.nodes == r.1.nodes && f.1.cs == 0 then n else n + 1
      let c2 ← IO.monoNanosNow
      if let some f := o.certsOut then
        let h ← IO.FS.Handle.mk f .write
        for (r, c) in resK.zip ch do
          h.putStrLn s!"{r.1.nodes} {KNat.hexOfNat c.1} {KNat.hexOfNat c.2.1} {c.2.2}"
      IO.eprintln (s!"knat: the search by the hints and certificates: {folc.size - badc} of {folc.size} instances " ++
        s!"give the verdict and the node count of the scans, and read every certificate; {c2 - c1} ns " ++
        s!"(the certificates took {c1 - c0} ns, {nbits} bits)")
      if badc != 0 then return 1
    let verdict (r : KNat.KOut × Bool) : Nat := if r.1.flags == 1 then 1 else if r.1.flags == 2 then 2 else 0
    let n := resK.size
    let nun := (resK.filter (verdict · == 0)).size
    let nsat := (resK.filter (verdict · == 1)).size
    let nab := (resK.filter (verdict · == 2)).size
    let nhp := (resK.filter (·.2)).size
    let nodes := resK.foldl (init := 0) fun n r => n + r.1.nodes
    let le1 := (resK.filter (·.1.nodes ≤ 1)).size
    IO.println (s!"knat: instances {n}: UNSAT {nun} (hyperplane count {nhp}), SAT {nsat}, " ++
      s!"over the node limit {nab}; search ns per pass {timesK}")
    IO.println s!"nodes {nodes} in all; {le1} instances with at most one node"
    if let some f := o.nodesOut then
      let h ← IO.FS.Handle.mk f .write
      for r in resK do
        let v := if verdict r == 0 then "UNSAT" else if verdict r == 1 then "SAT" else "ABORT"
        h.putStrLn s!"{v} {r.1.nodes}{if r.2 then " hp" else ""}"
    return 0
  -- the search, timed
  let mut res : Array Outcome := #[]
  let mut times : Array Nat := #[]
  for _ in [0:o.repeat_] do
    let a ← IO.monoNanosNow
    res := solveAll t tb s0 insts o.maxnodes o.root o.plainScan
    -- force the results before the clock is read
    let nodes := res.foldl (init := 0) fun n r => n + r.nodes
    let b ← IO.monoNanosNow
    times := times.push (b - a)
    IO.eprintln s!"pass: {nodes} nodes, {b - a} ns"
  let n := res.size
  let nun := (res.filter (·.verdict == 0)).size
  let nsat := (res.filter (·.verdict == 1)).size
  let nab := (res.filter (·.verdict == 2)).size
  let nhp := (res.filter (·.hp)).size
  let nroot := (res.filter (·.root)).size
  let nbad := (res.filter (!·.ok)).size
  let nodes := res.foldl (init := 0) fun n r => n + r.nodes
  let le1 := (res.filter (·.nodes ≤ 1)).size
  IO.println s!"instances {n}: UNSAT {nun} (hyperplane count {nhp}, root test {nroot}), SAT {nsat} ({nbad} not verified), over the node limit {nab}; search ns per pass {times}"
  IO.println s!"nodes {nodes} in all; {le1} instances with at most one node"
  if let some f := o.nodesOut then
    let h ← IO.FS.Handle.mk f .write
    for r in res do
      let v := if r.verdict == 0 then "UNSAT" else if r.verdict == 1 then "SAT" else "ABORT"
      h.putStrLn s!"{v} {r.nodes}{if r.hp then " hp" else ""}{if r.root then " root" else ""}"
  return 0
