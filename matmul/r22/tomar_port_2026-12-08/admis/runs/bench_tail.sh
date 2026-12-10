#!/bin/bash
S=/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar
cd $S/admis
for v in tail taildual notail; do
  case $v in tail) o="";; taildual) o="--dual";; notail) o="--no-tail";; esac
  rm -f bench_$v.jobs
  ADMIS_THREADS=2 /usr/bin/time -l ./admis_c search $S/tables/kept_C3eD479c4d.txt --order 321 --kmin 14 --typecut --split 5 --root-test --job-range 900,915 $o --check-canon 5000 --job-stats bench_$v.jobs > bench_$v.log 2>&1
  python3 -I - "$v" <<'PY'
import sys
v=sys.argv[1]
S="/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar/admis/"
base={int(l.split()[0]):l.split() for l in open(S+"caseII_full.jobs")}
bad=badn=0; n=s=f=0; t=0.0
for l in open(S+f"bench_{v}.jobs"):
    q=l.split(); b=base[int(q[0])]
    if (q[2],q[3],q[4],q[5])!=(b[2],b[3],b[4],b[5]): bad+=1
    if q[1]!=b[1]: badn+=1
    n+=int(q[1]); s+=int(q[2]); f+=int(q[4]); t+=float(q[6])
print(f"{v:9s}: nodes {n}, sets {s}, final {f}, thread-seconds {t:.1f}; jobs differing from the full run in sets/final/check value: {bad}, in node count: {badn}")
PY
  grep -E "canonicity cross" bench_$v.log | cut -c1-150
done
echo DONE
