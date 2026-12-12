#!/bin/bash
# run_kleaves.sh NAME..: the kernel checks of kernel/<NAME>.lean, one after the other, each under watch.sh (24 GB,
# 1 hour); output in kernel/runs/<NAME>.out
cd "$(dirname "$0")/.."
for n in "$@"; do
  echo "$n start $(date +%T)"
  kernel/watch.sh 24 3600 /usr/bin/time -l lake env lean kernel/$n.lean > kernel/runs/$n.out 2>&1
  echo "$n exit $? $(date +%T): $(grep -E '^\s+type checking [0-9.]+m?s' kernel/runs/$n.out | tr -s ' \t' ' ')"
done
echo "all done $(date +%T)"
