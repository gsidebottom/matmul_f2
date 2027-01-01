#!/bin/bash
# endphase.sh DIR CLASS MOPUP_PID [SLOTS] [TLIM]
#
# The end of a plane raise whose leaves over the time limit of leafcheck (the ABORT lines of DIR/completions.txt) are
# decided by mopup_open.sh (WATCH=1) one after another on a few threads.  This script waits until the raise has its
# result line (DIR/result.txt) and its leaf checker has ended.  Then it stops mopup_open.sh (MOPUP_PID, checked by its
# command line, and its child exp/oneleaf; 0: no such script) and decides the leaves without a verdict with the whole
# machine:
#   1. each leaf with leafcheck on one thread and the GPU (--gpu --gauge --levels 3 --gpugauge, the options of the
#      raise), SLOTS leaves at a time (default 16), each with the limit of TLIM seconds (default 5400);
#   2. the leaves over that limit one after another with exp/oneleaf --gauge on NT threads (default 14), with a record.
# A verdict line goes to DIR/open_leaves/decided.txt in the form of mopup_open.sh ("UNSAT|SAT <leaf> | nodes N time
# Ts"), with the program after it.  When every ABORT line has the verdict UNSAT, DIR/open_decided.txt gets a line in
# the form of mopup_open.sh.  A leaf with a completion ends the script at once with exit status 3 (DIR/open_decided.txt
# starts with SAT).  Exit status 1: an error (a leaf without a verdict, a process that would not stop).
# Files: DIR/open_leaves/endphase/: endphase.log; leaf_H.txt (H: the first 12 hex digits of the SHA-1 of the leaf, so
# a second run finds the records of the first), .out .err .sat of leafcheck, .oout .oerr .log .osat of exp/oneleaf.
# The end of the raise is its final result line in DIR/result.txt, "c<CLASS> L=<L> OPEN: ..." (run_plane4.sh writes
# it when the search has done every job and some leaves ran over the time limit), and the end of its leaf checker.
# Other result lines (the search stopped cleanly or not finished, leafcheck failed) are no end: the script waits on,
# since the raise can be resumed.  DIR/open_decided.txt that starts with UNSAT is no end either: mopup_open.sh writes
# such an interim line each time it has caught up with the ABORT lines; this script checks every ABORT line again and
# writes the line anew at its end.  A line with SAT in completions.txt, open_decided.txt or decided.txt ends the
# script at once with exit status 3.
# Environment: RAW=0 for leaves "tag: v1 .. vR" (the gates; default 1: 9-bit labels with --raw), NT, POLL (seconds
# between the checks for the end of the raise, default 60), CHECKER (a pattern of the command line of the raise's leaf
# checker, default DIR/bin/leafcheck), LC and ONELEAF (the programs; default the copies beside this script), B334;
# DRYRUN=1 (the gates): stop after the list of the leaves without a verdict; DRYRUN=2: stop after the first pass.
# Written 2026-12-26 for class 619 at L = 24 (queue q7): its leaves over the time limit came faster than mopup_open.sh
# on 5 threads decided them, and leafcheck with the GPU needs 1.7 times less CPU than the CPU search on costly leaves.
set -u
D=${1:?folder of the raise}; C=${2:?class}; MP=${3:?pid of mopup_open.sh, or 0}
SLOTS=${4:-16}; TLIM=${5:-5400}; NT=${NT:-14}
HERE=$(cd "$(dirname "$0")" && pwd)
LC=${LC:-$HERE/leafcheck}; ONELEAF=${ONELEAF:-$HERE/oneleaf}
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
RAW=${RAW:-1}; POLL=${POLL:-60}; CHECKER=${CHECKER:-$D/bin/leafcheck}
O=$D/open_leaves; W=$O/endphase
mkdir -p "$W" || exit 2
LOG=$W/endphase.log
log() { echo "$(date '+%F %T') $*" >> "$LOG"; }
T=$(ls "$D"/qS_c$C.t 2> /dev/null) || { echo "no target file in $D"; exit 2; }
for p in "$LC" "$ONELEAF"; do [ -x "$p" ] || { echo "no program $p"; exit 2; }; done
if [ "$RAW" = 1 ]; then RAWS="--raw $I/seeded334.tsv $C"; [ -s "$I/seeded334.tsv" ] || { echo "no $I/seeded334.tsv"; exit 2; }; else RAWS=""; fi
export LC T RAWS TLIM O W LOG D
touch "$O/decided.txt"
log "start (pid $$): DIR $D class $C mopup_open.sh $MP, $SLOTS leaves at a time, limit $TLIM s, exp/oneleaf on $NT threads"

# 1. wait for the end of the raise (its final result line, and its leaf checker ended)
sat_check() {
  if grep -q '^SAT' "$D/completions.txt" 2> /dev/null; then log "completions.txt has a SAT line: the raise has a completion; nothing to do"; exit 3; fi
  if grep -q '^SAT' "$D/open_decided.txt" 2> /dev/null; then log "open_decided.txt starts with SAT: a leaf over the time limit has a completion"; exit 3; fi
  if grep -q '^SAT ' "$O/decided.txt" 2> /dev/null; then log "decided.txt has a SAT line: a leaf over the time limit has a completion"; exit 3; fi
}
noted=""
while :; do
  sat_check
  if grep -q -E "^c$C L=[0-9]+ OPEN: " "$D/result.txt" 2> /dev/null; then
    pgrep -f "$CHECKER" > /dev/null || break
    m="the final result line is there, but the leaf checker still runs: waiting"
  elif [ -s "$D/result.txt" ]; then
    m="result.txt is no final line of a finished search ($(head -1 "$D/result.txt" | cut -c1-200)): waiting"
  else m=""; fi
  [ -n "$m" ] && [ "$m" != "$noted" ] && { log "$m"; noted=$m; }
  sleep "$POLL"
done
log "the raise has ended: $(head -1 "$D/result.txt" | cut -c1-300)"

# 2. stop mopup_open.sh and its exp/oneleaf
if [ "$MP" != 0 ] && kill -0 "$MP" 2> /dev/null; then
  a=$(ps -o args= -p "$MP")
  case "$a" in
    *mopup_open.sh*"$D"*) ;;
    *) log "pid $MP is not mopup_open.sh of $D: $(echo "$a" | cut -c1-160)"; exit 1;;
  esac
  kids=$(pgrep -P "$MP" | tr '\n' ' ')
  kill "$MP"; sleep 1
  for k in $kids; do kill "$k" 2> /dev/null; done
  sleep 3
  if kill -0 "$MP" 2> /dev/null; then log "mopup_open.sh $MP did not stop"; exit 1; fi
  for k in $kids; do if kill -0 "$k" 2> /dev/null; then log "its child $k did not stop"; exit 1; fi; done
  log "stopped mopup_open.sh $MP and its child ${kids}(its last line: $(tail -1 "$O/mopup.log" 2> /dev/null | cut -c1-120))"
fi
sat_check

# 3. the leaves without a verdict (the test of mopup_open.sh: a line with " LEAF |")
grep '^ABORT ' "$D/completions.txt" 2> /dev/null | sed 's/^ABORT //' | sort -u > "$W/abort.txt"
: > "$W/todo.txt"
while IFS= read -r leaf; do grep -q -F -e " $leaf |" "$O/decided.txt" || printf '%s\n' "$leaf" >> "$W/todo.txt"; done < "$W/abort.txt"
na=$(grep -c . "$W/abort.txt"); nt=$(grep -c . "$W/todo.txt")
log "$na distinct leaves over the time limit, $nt of them without a verdict"
if [ "${DRYRUN:-0}" = 1 ]; then log "DRYRUN=1: stop before the first pass"; exit 0; fi

# 4. each leaf with leafcheck on one thread and the GPU, SLOTS at a time
stop_tree() {   # xargs, its helpers and their programs, in this order (a helper must not see its program die)
  local x=$1 hs ps h p
  hs=$(pgrep -P "$x" | tr '\n' ' '); ps=""
  for h in $hs; do ps="$ps $(pgrep -P "$h" | tr '\n' ' ')"; done
  kill "$x" 2> /dev/null
  for h in $hs; do kill "$h" 2> /dev/null; done
  for p in $ps; do kill "$p" 2> /dev/null; done
  sleep 2
  log "stopped xargs $x, helpers $hs, programs $ps"
}
rm -f "$W/STOP" "$W/SAT" "$W/ERROR" "$W/over.txt" "$W/hashes.txt"; touch "$W/over.txt" "$W/hashes.txt"
while IFS= read -r leaf; do
  h=$(printf '%s' "$leaf" | shasum | cut -c1-12)
  printf '%s\n' "$leaf" > "$W/leaf_$h.txt"; echo "$h" >> "$W/hashes.txt"
done < "$W/todo.txt"
if [ "$nt" -gt 0 ]; then
  log "pass 1: $nt leaves with leafcheck on one thread and the GPU, $SLOTS at a time, limit $TLIM s"
  xargs -P "$SLOTS" -n 1 bash "$HERE/endphase_leaf.sh" < "$W/hashes.txt" &
  xp=$!
  while kill -0 "$xp" 2> /dev/null; do
    if [ -e "$W/STOP" ]; then stop_tree "$xp"; break; fi
    sleep 2
  done
  wait "$xp" 2> /dev/null
  if [ -e "$W/SAT" ]; then log "a leaf has a completion (exit 3)"; exit 3; fi
  if [ -e "$W/ERROR" ]; then log "a leaf has no verdict (exit 1)"; exit 1; fi
  log "pass 1 ended: $(grep -c . "$W/over.txt") leaves over the limit of $TLIM s"
fi
if [ "${DRYRUN:-0}" = 2 ]; then log "DRYRUN=2: stop after the first pass"; exit 0; fi

# 5. the leaves over the limit, one after another, with exp/oneleaf on NT threads
for h in $(cat "$W/over.txt"); do
  f=$W/leaf_$h; leaf=$(cat "$f.txt")
  grep -q -F -e " $leaf |" "$O/decided.txt" && continue
  log "leaf $h: exp/oneleaf on $NT threads"
  "$ONELEAF" "$T" $RAWS --in "$f.txt" --threads "$NT" --gauge --log "$f.log" --logmin 300 --sat "$f.osat" --progress 60 > "$f.oout" 2>> "$f.oerr"; rc=$?
  l1=$(head -1 "$f.oout"); vd=${l1%% *}
  nn=$(printf '%s' "$l1" | sed -E -n 's/.*\| nodes ([0-9]+) time ([0-9.]+)s.*/\1/p'); tt=$(printf '%s' "$l1" | sed -E -n 's/.*\| nodes ([0-9]+) time ([0-9.]+)s.*/\2/p')
  case "$vd" in
    UNSAT) if [ -z "$nn" ]; then log "leaf $h: no node count from exp/oneleaf (rc $rc)"; exit 1; fi
           echo "UNSAT $leaf | nodes $nn time ${tt}s (exp/oneleaf --gauge, $NT threads)" >> "$O/decided.txt"
           log "leaf $h: UNSAT nodes $nn time ${tt}s (exp/oneleaf)";;
    SAT)   echo "SAT $leaf | nodes $nn time ${tt}s (exp/oneleaf --gauge, $NT threads)" >> "$O/decided.txt"
           echo "SAT: a leaf over the time limit HAS a completion (open_leaves/endphase/leaf_$h.oout)" > "$D/open_decided.txt"
           log "leaf $h: SAT (exit 3)"; exit 3;;
    *)     log "leaf $h: no verdict from exp/oneleaf (rc $rc)"; exit 1;;
  esac
done

# 6. every leaf over the time limit has the verdict UNSAT
miss=0
while IFS= read -r leaf; do grep -q -F -e "UNSAT $leaf |" "$O/decided.txt" || miss=$((miss + 1)); done < "$W/abort.txt"
if [ "$miss" -gt 0 ]; then log "$miss of $na leaves have no verdict UNSAT: open_decided.txt not written (exit 1)"; exit 1; fi
n1=$(grep -c 'leafcheck --gpu' "$O/decided.txt"); n2=$(grep -c 'exp/oneleaf --gauge, ' "$O/decided.txt")
n0=$(grep '^UNSAT ' "$O/decided.txt" | grep -v -c -E 'leafcheck --gpu|exp/oneleaf --gauge, ')
sum=$(awk -F'nodes ' '{split($2,a," "); s+=a[1]} END{print s}' "$O/decided.txt")
echo "UNSAT: all $na leaves over the time limit have no completion (lines of decided.txt: $n0 by mopup_open.sh with exp/oneleaf --gauge during the raise; at its end $n1 by leafcheck --gpu --gauge --levels 3 --gpugauge on one thread and $n2 by exp/oneleaf --gauge on $NT threads; $sum nodes in all; the lines are in open_leaves/decided.txt)" > "$D/open_decided.txt"
log "done: $(cut -c1-220 "$D/open_decided.txt")"
exit 0
