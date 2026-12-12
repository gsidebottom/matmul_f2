-- the first 2,000 leaves of inputs/q460_20k.a, evaluated by Lean's interpreter (no compiled library is loaded):
-- head -2000 inputs/q460_20k.a > first2000.a; lake env lean runs/interpreter/Interp2000.lean
import Leancal.Run
open Leancal
set_option profiler true
#eval checkText (include_str "../../inputs/q460.t") (include_str "../../first2000.a") 50645
