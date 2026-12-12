/-
NativeCheck.lean: the search of Leancal on the 20,000 leaves of plane class 460, evaluated by `native_decide`.
Leancal is precompiled (lakefile.toml), so native_decide runs the compiled search.  Build: lake build NativeCheck
-/
import Leancal.Run
open Leancal

set_option profiler true

/-- every one of the 20,000 leaves of plane class 460 is UNSAT, with 203,610 nodes in all -/
theorem class460_20k : checkText (include_str "inputs/q460.t") (include_str "inputs/q460_20k.a") 203610 = true := by
  native_decide

#print axioms class460_20k
