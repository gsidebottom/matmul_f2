#!/bin/bash
# make_leaf.sh IDX NODES: kernel/Leaf<IDX>.lean = Data460.lean + a theorem that the kernel evaluates (decide +kernel):
# the completion search on leaf IDX of inputs/q460_20k.a gives UNSAT with NODES nodes.
cd "$(dirname "$0")/.."
i=$1; n=$2
vals=$(sed -n "$((i + 1))p" inputs/q460_20k.a | sed 's/^[0-9]*: //; s/ /, /g')
{ cat kernel/Data460.lean
  echo
  echo "set_option maxRecDepth 1000000"
  echo "set_option maxHeartbeats 0"
  echo "set_option profiler true"
  echo
  echo "def leaf$i : Array Nat := #[$vals]"
  echo
  echo "/-- leaf $i of inputs/q460_20k.a: UNSAT with $n nodes (ckern: $n) -/"
  echo "theorem leaf${i}_unsat : (let o := (solveOne target460 tables460 (Solver.new target460) leaf$i (2 ^ 62) false).2"
  echo "    o.verdict == 0 && o.nodes == $n) = true := by decide +kernel"
} > kernel/Leaf$i.lean
