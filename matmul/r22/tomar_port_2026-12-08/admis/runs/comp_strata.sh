#!/bin/bash
# completion search (leafreasons_v5, full tensor) on a random 30,000 sets of each part of the frontier
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
cd $S/admis
for part in head mid rest; do
  python3 -I - "$part" <<'PY'
import random, sys
part = sys.argv[1]
lines = [l for l in open(f"strata_{part}.txt") if l.strip()]
rng = random.Random(5)
pick = lines if len(lines) <= 30000 else rng.sample(lines, 30000)
open(f"strata_{part}_30k.txt", "w").writelines(pick)
print(f"{part}: {len(lines)} sets in the file, {len(pick)} taken")
PY
  echo "== $part"
  LR_THREADS=10 /usr/bin/time -l $S/leafreasons/leafreasons_v5 --target $S/leafreasons/full333.t --nodes-out strata_${part}_30k.nodes strata_${part}_30k.txt 2>&1 | grep -E "^leaves|^nodes of|^refuted|^by search| real | instructions retired" | cut -c1-330
done
echo DONE
