#!/bin/bash
# make_two.sh: kernel/Leaves01.lean = Data460.lean + a theorem that the kernel evaluates (decide +kernel): the search
# on leaves 0 and 1 of inputs/q460_20k.a, one solver as in the executable, gives UNSAT with one node each.
cd "$(dirname "$0")/.."
v() { sed -n "$(($1 + 1))p" inputs/q460_20k.a | sed 's/^[0-9]*: //; s/ /, /g'; }
{ sed 's/^import Leancal.Kern$/import Leancal.Kern\nimport Leancal.Run/' kernel/Data460.lean
  echo
  echo "set_option maxRecDepth 1000000"
  echo "set_option maxHeartbeats 0"
  echo "set_option profiler true"
  echo
  echo "def leaf0 : Array Nat := #[$(v 0)]"
  echo "def leaf1 : Array Nat := #[$(v 1)]"
  echo
  echo "/-- leaves 0 and 1 of inputs/q460_20k.a, one solver (as in the executable): UNSAT with one node each -/"
  echo "theorem leaves01_unsat : (((solveAll target460 tables460 (Solver.new target460) #[leaf0, leaf1] (2 ^ 62) false false).map"
  echo "    (fun o => o.verdict * 1000 + o.nodes)) == #[1, 1]) = true := by decide +kernel"
} > kernel/Leaves01.lean
