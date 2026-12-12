#!/bin/bash
# run_leaves.sh: the kernel checks of kernel/Leaf*.lean, one after the other, each with a limit of 40 minutes.
cd "$(dirname "$0")/.."
for i in 0 13045 87 62; do
  echo "leaf $i start $(date +%T)"
  /usr/bin/time -l timeout 2400 lake env lean kernel/Leaf$i.lean > kernel/runs/leaf$i.out 2>&1
  echo "leaf $i exit $? $(date +%T)"
done
echo "all done $(date +%T)"
