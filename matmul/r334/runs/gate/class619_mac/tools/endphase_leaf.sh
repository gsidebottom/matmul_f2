#!/bin/bash
# endphase_leaf.sh H: the first pass of endphase.sh for one leaf, W/leaf_H.txt: leafcheck on one thread and the GPU
# (--gpu --gauge --levels 3 --gpugauge) with the limit of TLIM seconds.  endphase.sh sets the environment (LC T RAWS
# TLIM O W LOG D).  The verdict UNSAT or SAT goes to O/decided.txt; a leaf over the limit goes to W/over.txt; a leaf
# with a completion makes W/SAT and W/STOP (and DIR/open_decided.txt starts with SAT), a leaf without a verdict
# makes W/ERROR and W/STOP.  After W/STOP it starts nothing.
set -u
h=$1; f=$W/leaf_$h
[ -e "$W/STOP" ] && exit 0
leaf=$(cat "$f.txt")
"$LC" "$T" $RAWS --in "$f.txt" --threads 1 --gpu --gauge --levels 3 --gpugauge --timelimit "$TLIM" --sat "$f.sat" > "$f.out" 2> "$f.err"; rc=$?
fin=$(sed -n 's/^FINAL //p' "$f.out")
st=$(grep '^leaves 1:' "$f.out")
nodes=$(printf '%s' "$st" | sed -E -n 's/.*; nodes ([0-9]+);.*/\1/p')
secs=$(printf '%s' "$st" | sed -E -n 's/.*; ([0-9.]+)s on 1 threads.*/\1/p')
g=$(grep -c '^GPU: ' "$f.err"); [ "$g" -gt 0 ] && g="GPU" || g="NO GPU"
case "$fin" in
  UNSAT)
    if [ -z "$nodes" ] || [ -z "$secs" ]; then
      echo "$(date '+%F %T') leaf $h: UNSAT without a node count (rc $rc)" >> "$LOG"; touch "$W/ERROR" "$W/STOP"; exit 0
    fi
    echo "UNSAT $leaf | nodes $nodes time ${secs}s (leafcheck --gpu --gauge --levels 3 --gpugauge, 1 thread)" >> "$O/decided.txt"
    echo "$(date '+%F %T') leaf $h: UNSAT nodes $nodes time ${secs}s ($g)" >> "$LOG";;
  OPEN)
    echo "$h" >> "$W/over.txt"
    echo "$(date '+%F %T') leaf $h: over the limit of $TLIM s after $nodes nodes ($g); it goes to exp/oneleaf" >> "$LOG";;
  SAT)
    echo "SAT $leaf | nodes $nodes time ${secs}s (leafcheck --gpu --gauge --levels 3 --gpugauge, 1 thread)" >> "$O/decided.txt"
    echo "SAT: a leaf over the time limit HAS a completion (open_leaves/endphase/leaf_$h.sat)" > "$D/open_decided.txt"
    echo "$(date '+%F %T') leaf $h: SAT, a completion in leaf_$h.sat" >> "$LOG"
    touch "$W/SAT" "$W/STOP";;
  *)
    echo "$(date '+%F %T') leaf $h: no verdict (rc $rc)" >> "$LOG"; touch "$W/ERROR" "$W/STOP";;
esac
exit 0
