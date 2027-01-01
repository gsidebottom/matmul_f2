/-
kernel/GenKLeaves.lean FIRST COUNT: kernel/K460.lean and one theorem a leaf (decide +kernel) for the leaves FIRST ..
FIRST+COUNT-1 of inputs/q460_20k.a.  Theorem i: the search of Leancal/KNat.lean on leaf i, by its hints, is UNSAT
with the node count of ckern (runs/gate/class460_20k.ckern.nodes).  The compiled search writes the hints: the scans,
with the killer table that leaves 0 .. i-1 leave, and then the cheapest dead term at each dead node (`improveHints`).
The hints need no trust: a wrong hint makes the theorem false.
Run: lake env lean --run kernel/GenKLeaves.lean FIRST COUNT [plain | hints=FILE | certs | certs=FILE] > kernel/KPer_FIRST_COUNT.lean
(plain: the hints of the scans, without the cheapest dead terms; hints=FILE: the hints that ../kernel/ckern.rs
--hints-out wrote for inputs/q460_20k.a, line i for leaf i, in place of those of the compiled search here;
certs: the hints with the certificates of emptiness that Leancal/KCert.lean writes; certs=FILE: hints and
certificates of a file, "NODES HINTS CERTS BITS" a line, hexadecimal, line i for leaf i; with both, theorem i is
`checkCert`, the search by the hints with the certificates)
-/
import Leancal.KNatRun
import Leancal.Run
open Leancal Leancal.KNat

def main (args : List String) : IO UInt32 := do
  let first := args[0]!.toNat!
  let count := args[1]!.toNat!
  let plain := args.length > 2 && args[2]! == "plain"
  let hfile := if args.length > 2 && args[2]!.startsWith "hints=" then some (args[2]!.drop 6).toString
    else if args.length > 2 && args[2]!.startsWith "certs=" then some (args[2]!.drop 6).toString else none
  let certs := args.length > 2 && args[2]!.startsWith "certs"
  let certsHere := args.length > 2 && args[2]! == "certs"
  let hlines ← match hfile with
    | some f => IO.FS.lines f
    | none => pure #[]
  let tb := Tables.new
  let mut tt : ByteArray := ⟨Array.replicate 729 0⟩
  for line in (← IO.FS.lines "inputs/q460.t") do
    let v := (line.splitOn " ").filterMap String.toNat?
    if v.length == 3 then
      let i := v[0]! * 81 + v[1]! * 9 + v[2]!
      tt := tt.set! i (tt[i]! ^^^ 1)
  let kt := KTarget.ofTarget tb (Target.new tb tt 64 true)
  let insts := (← IO.FS.lines "inputs/q460_20k.a").filterMap fun l =>
    let v := parseInts l; if v.isEmpty then none else some v
  let ckn ← IO.FS.lines "runs/gate/class460_20k.ckern.nodes"
  IO.print (← IO.FS.readFile "kernel/K460.lean")
  IO.println "\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false"
  IO.println "set_option profiler true\nset_option profiler.threshold 0\n"
  let mut killer := KILL0
  for i in [0:first + count] do
    let inst := insts[i]!
    let fa := packInst inst
    let (o, hp) := solveOne kt inst.size fa (2 ^ 62) killer false false noImprove 0
    let n := ((ckn[i]!.splitOn " ")[1]!).toNat!
    if n != o.nodes || o.flags != 0 then
      IO.eprintln s!"leaf {i}: {o.nodes} nodes, ckern {n}"; return 1
    -- the theorem runs the search by the hints, with the cheapest dead terms: check that first
    let ch := if certsHere then certHints kt inst (2 ^ 62) o.hints else (0, 0, 0)
    let hs := if certsHere then ch.1 else if hfile.isSome then natOfHex ((hlines[i]!.splitOn " ").getD 1 "0")
      else if plain then o.hints else improveHints kt inst (2 ^ 62) o.hints
    let cs := if certsHere then ch.2.1 else if certs then natOfHex ((hlines[i]!.splitOn " ").getD 2 "0") else 0
    let (f, hpf) := solveOne kt inst.size fa (2 ^ 62) KILL0 true false noImprove hs cs
    if f.nodes != n || f.flags != 0 || hpf != hp || f.cs != 0 then
      IO.eprintln s!"leaf {i}: the search by the hints gives {f.nodes} nodes and flags {f.flags}, ckern {n}"; return 1
    if i ≥ first then
      IO.println s!"/-- leaf {i}: {n} nodes -/"
      if certs then
        IO.println (s!"theorem kleaf_{i} : checkCert kt460 {inst.size} {fa} {n} {hp} {hs} {cs} = true := " ++
          "by decide +kernel\n")
      else
        IO.println (s!"theorem kleaf_{i} : checkHint kt460 {inst.size} {fa} {n} {hp} {hs} = true := " ++
          "by decide +kernel\n")
    killer := o.killer
  return 0
