/-
Leancal/Run.lean: reading a target and instances from text, and the search over all instances.
Main.lean (the executable) and NativeCheck.lean (a theorem proved with native_decide) both use it.
-/
import Leancal.Kern

namespace Leancal

/-- the numbers of a line, after a "tag:" if there is one -/
def parseInts (line : String) : Array Nat :=
  let body := match line.splitOn ":" with
    | [_, b] => b
    | _ => line
  let toks := body.splitToList (fun c => c == ' ' || c == ',' || c == '\t' || c == '\r')
  toks.foldl (init := #[]) fun acc tk => match tk.toNat? with
    | some v => acc.push v
    | none => acc

/-- the target of a file of lines "x y z" (a 1 at each), and the number of functionals it needs -/
def targetOfText (text : String) : ByteArray × Nat :=
  let tt := (text.splitOn "\n").foldl (init := (⟨Array.replicate 729 0⟩ : ByteArray)) fun tt line =>
    let v := parseInts line
    if v.size == 3 then
      let i := v[0]! * 81 + v[1]! * 9 + v[2]!
      tt.set! i (tt[i]! ^^^ 1)
    else tt
  let mx := forUpTo 9 0 fun x mx => if (List.range 81).any (fun k => tt[x * 81 + k]! != 0) then x else mx
  (tt, 1 <<< (mx + 1))

/-- the instances of a text, one a line -/
def instancesOfText (text : String) : Array (Array Nat) :=
  (text.splitOn "\n").foldl (init := #[]) fun acc line =>
    let v := parseInts line
    if v.isEmpty then acc else acc.push (v.map (· &&& 511))

/-- the number of functionals: that of the target, doubled until it holds every first factor (ckern.rs) -/
def functionals (xlTarget : Nat) (insts : Array (Array Nat)) : Nat :=
  let orA := insts.foldl (init := 0) fun acc p => p.foldl (init := acc) (· ||| ·)
  forUpTo 9 xlTarget fun _ xl => if xl < 512 && orA ≥ xl then xl <<< 1 else xl

/-- solve the instances in order with one solver (its killer table carries over, as with one thread in ckern.rs) -/
def solveAll (t : Target) (tb : Tables) (s0 : Solver) (insts : Array (Array Nat)) (maxnodes : Nat)
    (useRoot plainScan : Bool) : Array Outcome :=
  let s0 := { s0 with fastDead := !plainScan }
  (insts.foldl (init := (s0, Array.emptyWithCapacity insts.size)) fun (s, out) inst =>
    let (s, o) := solveOne t tb s inst maxnodes useRoot
    (s, out.push o)).2

/-- the search on every instance of `instText` for the target of `targetText` (with its symmetry, no node limit):
true when every instance is UNSAT and the nodes add up to `nodes` -/
def checkText (targetText instText : String) (nodes : Nat) : Bool :=
  let tb := Tables.new
  let (tt, xlTarget) := targetOfText targetText
  let insts := instancesOfText instText
  let t := Target.new tb tt (functionals xlTarget insts) true
  let res := solveAll t tb (Solver.new t) insts (1 <<< 62) false false
  res.all (·.verdict == 0) && res.foldl (init := 0) (fun n o => n + o.nodes) == nodes

end Leancal
