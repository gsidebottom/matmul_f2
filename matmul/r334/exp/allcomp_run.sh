#!/bin/bash
# exp/allcomp_run.sh DIR CLASS V [THREADS] : every completion of every leaf with a completion of the point search in
# DIR (class CLASS, point v = V: 84 for class 708, 10 for class 707), each with the lift test (exp/allcomp --rank2
# --canon; exp/lift.rs).  The leaves: the SAT lines of DIR/completions.txt, and the leaves over the time limit (ABORT
# lines) that exp/oneleaf decided SAT (DIR/open_leaves/decided.txt), each once.
# Writes DIR/allcomp/leaves.a (the cosets), DIR/allcomp/allcomp.out (a line per completion and per leaf) and
# DIR/allcomp_result.txt, whose first word is:
#   NONE   no leaf with a completion
#   OK     every lift of every completion leaves a remainder of rank 3 or more (no decomposition of <3,3,4> with 28
#          terms or fewer comes from these leaves)
#   RANK2  a lift of rank 2 (a decomposition with 28 terms, in the SCHEME lines), none of rank 1 or 0
#   RANK1  a lift of rank 1 or 0 (a decomposition with 27 or 26 terms, in the SCHEME lines)
#   ERROR  a leaf over the time limit without a verdict, a completion that does not multiply out, a scheme that does
#          not, a leaf whose search did not end, or a count that does not add up
# Exit status: 0 for NONE, OK and RANK2; 4 for RANK1; 1 for ERROR.  ALLCOMP: the program (default exp/allcomp beside
# this script).
set -u
D=${1:?folder of the point search}; C=${2:?class}; V=${3:?point}; TH=${4:-4}
HERE=$(cd "$(dirname "$0")" && pwd); ALLCOMP=${ALLCOMP:-$HERE/allcomp}
O=$D/allcomp; mkdir -p "$O" || exit 1
T=$D/qS_c$C.t; [ -s "$T" ] || { echo "ERROR no target file $T" | tee "$D/allcomp_result.txt"; exit 1; }
# the cosets of the SAT lines, and of the ABORT lines whose labels exp/oneleaf decided SAT
awk -F'|' -v dec="$D/open_leaves/decided.txt" '
  BEGIN { while ((getline ln < dec) > 0) if (ln ~ /^SAT /) { split(ln, p, "|"); s = p[1]; sub(/^SAT +/, "", s); sub(/ +$/, "", s); sat[s] = 1 } }
  /^SAT / || /^ABORT / { lab = $1; kind = (lab ~ /^SAT /) ? "SAT" : "ABORT"; sub(/^(SAT|ABORT) +/, "", lab); sub(/ +$/, "", lab)
    cs = $2; sub(/^ *cosets +/, "", cs); sub(/ +$/, "", cs)
    if (kind == "ABORT" && !(lab in sat)) { und[lab] = 1; next }
    if (!(cs in seen)) { seen[cs] = 1; n++; print "s" n ": " cs } }
  END { m = 0; for (k in und) m++; print m > "/dev/stderr" }' "$D/completions.txt" > "$O/leaves.a" 2> "$O/undecided.n"
und=$(cat "$O/undecided.n"); nl=$(grep -c . "$O/leaves.a")
if [ "$und" -gt 0 ]; then echo "ERROR $und leaves over the time limit have no verdict of exp/oneleaf yet ($nl leaves with a completion)" | tee "$D/allcomp_result.txt"; exit 1; fi
if [ "$nl" = 0 ]; then echo "NONE no leaf with a completion in $D" | tee "$D/allcomp_result.txt"; exit 0; fi
"$ALLCOMP" "$T" "$O/leaves.a" --point "$V" --threads "$TH" --rank2 --canon --out "$O/allcomp.out" 2> "$O/allcomp.err" || { echo "ERROR allcomp failed (rc $?)" | tee "$D/allcomp_result.txt"; exit 1; }
r=$(awk -F' [|] ' -v nl="$nl" '
  /^LEAF / { leaves++; for (i = 2; i <= NF; i++) { split($i, a, " ");
      if (a[1] == "completions") comp += a[2]; if (a[1] == "min1") m1 += a[2]; if (a[1] == "min2") m2 += a[2]; if (a[1] == "errors") err += a[2]
      if (a[1] == "classes") cls += a[2] }
    if ($NF != "done" || $0 ~ /MISMATCH/) bad++ }
  /^COMP / { nc++; if ($0 ~ /ERROR/) err++ }
  /^SCHEME / { sch++; if ($0 !~ /multiplied out 1$/) err++ }
  END { st = (leaves != nl || bad > 0 || err > 0 || nc != comp) ? "ERROR" : (m1 > 0 ? "RANK1" : (m2 > 0 ? "RANK2" : "OK"))
    printf "%s %d leaves with a completion (of %d), %d completions, %d classes under GL4; lifts of rank <= 1: %d, of rank 2: %d; schemes %d; leaves not ended %d, errors %d", st, leaves, nl, comp, cls, m1, m2, sch + 0, bad + 0, err + 0 }' "$O/allcomp.out")
echo "$r ($(date '+%F %T'), exp/allcomp --point $V --rank2 --canon)" | tee "$D/allcomp_result.txt"
case "$r" in OK*|RANK2*) exit 0;; RANK1*) exit 4;; *) exit 1;; esac
