/-
kernel/GenKLeaves.lean FIRST COUNT: kernel/K460.lean and one theorem a leaf (decide +kernel) for the leaves FIRST ..
FIRST+COUNT-1 of inputs/q460_20k.a.  Theorem i: the search of Leancal/KNat.lean on leaf i, with the killer table that
leaves 0 .. i-1 leave, gives the node count of ckern (runs/gate/class460_20k.ckern.nodes) and the next killer table.
The tables come from the compiled search; the theorems check every link of the chain.
Run: lake env lean --run kernel/GenKLeaves.lean FIRST COUNT > kernel/KPer_FIRST_COUNT.lean
-/
import Leancal.KNatRun
import Leancal.Run
open Leancal Leancal.KNat

def main (args : List String) : IO UInt32 := do
  let first := args[0]!.toNat!
  let count := args[1]!.toNat!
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
    let (o, hp) := solveOne kt inst.size fa (2 ^ 62) killer
    let n := ((ckn[i]!.splitOn " ")[1]!).toNat!
    if n != o.nodes || o.flags != 0 then
      IO.eprintln s!"leaf {i}: {o.nodes} nodes, ckern {n}"; return 1
    if i ≥ first then
      IO.println s!"/-- leaf {i}: {n} nodes -/"
      IO.println (s!"theorem kleaf_{i} : checkOne kt460 {inst.size} {fa} {n} {hp} {killer} {o.killer} = true := " ++
        "by decide +kernel\n")
    killer := o.killer
  return 0
