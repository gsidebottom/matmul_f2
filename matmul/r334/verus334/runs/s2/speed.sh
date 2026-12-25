#!/bin/bash
# The speed of the verified completion search (examples/ksolve_v.rs) against the unverified one (../csolve), one
# thread each, on the 64 costly leaves and on the 2,000 leaves of class 619.  The runs alternate in pairs; the
# measure is the count of CPU cycles and instructions of each process (/usr/bin/time -l), since the machine has
# other load.  Both programs must give the node count of the gate.
# usage: bash runs/s2/speed.sh [WORK] [PAIRS]
set -u
HERE=$(cd "$(dirname "$0")/../.." && pwd)
R=$(cd "$HERE/.." && pwd)
I=${I:-$HOME/projects/rank444-f2-search/src/search/inputs}
W=${1:-$(mktemp -d)}; P=${2:-3}
mkdir -p "$W/q619"
OUT=$HERE/runs/s2/speed.txt
K=$HERE/target/release/examples/ksolve_v
python3 -I "$R/leafq.py" "$I/seeded334.tsv" 619 /dev/null "$W/q619" > /dev/null || exit 1
say() { echo "$*" | tee -a "$OUT"; }
: > "$OUT"
say "speed of the completion search, $(date '+%Y-%m-%d %H:%M'); load average $(uptime | sed 's/.*averages: //')"
num() { grep "$2" "$1" | awk '{print $1}'; }
for f in monster_c619 inst126_c619; do
  say "file ../gate/$f.a"
  for p in $(seq 1 "$P"); do
    /usr/bin/time -l "$R/csolve" "$W/q619/qS_c619.t" "$R/gate/$f.a" --pairsym --gauge --threads 1 > "$W/c.res" 2> "$W/c.err"
    /usr/bin/time -l "$K" "$I/seeded334.tsv" 619 "$R/gate/$f.a" --pairsym --gauge > "$W/v.res" 2> "$W/v.err"
    cn=$(awk '{for(i=1;i<=NF;i++) if($i=="nodes") n+=$(i+1)} END{print n}' "$W/c.res")
    vn=$(tail -1 "$W/v.res" | sed -E 's/.* nodes ([0-9]+) .*/\1/')
    cc=$(num "$W/c.err" "cycles elapsed"); vc=$(num "$W/v.err" "cycles elapsed")
    ci=$(num "$W/c.err" "instructions retired"); vi=$(num "$W/v.err" "instructions retired")
    say "  pair $p: nodes csolve $cn verified $vn; cycles csolve $cc verified $vc ratio $(echo "scale=3; $vc / $cc" | bc); instructions csolve $ci verified $vi ratio $(echo "scale=3; $vi / $ci" | bc)"
  done
done
echo done > "$W/done"
