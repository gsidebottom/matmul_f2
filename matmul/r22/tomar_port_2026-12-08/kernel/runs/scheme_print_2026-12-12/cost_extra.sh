#!/bin/bash
# cost_extra.sh: two measurements of the cost of the print, beside those of regate.sh.  Each pair of the new
# binary (ckern_bin) and the binary from before the print (ckern_old_bin) runs 3 times, under taskpolicy -b:
#  - the start: an empty instance file, and la_drop22.txt (23 instances, 4 nodes in all), with --E 0.  The new
#    binary runs the gate of its two checks at every start.
#  - class460_20k of ../../../leancal (--target, 1 thread): 20,000 instances, 10 nodes each on average.
# For each run it prints the instructions retired, the cycles elapsed and the user seconds of /usr/bin/time -l.
#   ./cost_extra.sh > cost_extra.out 2>&1
R=$(cd "$(dirname "$0")" && pwd)
cd "$R" || exit 1
L=$(cd "$R/../../../leancal" && pwd)
TMP=${TMPDIR:-/tmp}/ckern_cost_$$
mkdir -p "$TMP"
: > "$TMP/empty.txt"
run() {  # run LABEL BINARY ckern-arguments..
  local label=$1 b=$2
  shift 2
  CKERN_THREADS=1 taskpolicy -b /usr/bin/time -l "./$b" "$@" > "$TMP/out.txt" 2>&1
  printf "%-13s %-14s %s\n" "$label" "$b" "$(awk '/instructions retired/ {i=$1} /cycles elapsed/ {c=$1} / user / {u=$3}
    END {print "instructions", i, "cycles", c, "user", u}' "$TMP/out.txt")"
}
echo "start $(date '+%Y-%m-%d %H:%M:%S')"
for k in 1 2 3; do
  for b in ckern_bin ckern_old_bin; do
    run empty "$b" --E 0 "$TMP/empty.txt"
    run la_drop22 "$b" --E 0 la_drop22.txt
    run class460_20k "$b" --target "$L/inputs/q460.t" "$L/inputs/q460_20k.a"
  done
done
rm -rf "$TMP"
echo "end $(date '+%Y-%m-%d %H:%M:%S')"
