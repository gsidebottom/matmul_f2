#!/bin/bash
# mopup_open.sh DIR CLASS THREADS [--gauge] : decides the leaves of the raise in DIR that ran over the time limit of
# leafcheck (the ABORT lines of DIR/completions.txt), one after another, with exp/oneleaf on THREADS threads (the
# completion search of one leaf shared by the threads, with a record for restarts).
#   DIR/open_leaves/leaf<k>.txt .out .err .log   the leaf, the result line, the progress lines, the record
#   DIR/open_leaves/decided.txt                  one line a decided leaf: "UNSAT|SAT <labels> | nodes N time Ts"
#   DIR/open_decided.txt                         written when every ABORT line has a verdict: its first line starts
#                                                with UNSAT (no completion in any of them) or with SAT
# --gauge as the raise ran (run_plane4.sh GAUGE=1).  WATCH=1: when all are decided, wait for new ABORT lines until the
# raise has a result line (result.txt), so it can run beside a raise.  ONELEAF: the program (default: exp/oneleaf in
# the folder of this script).  B334: Tomar's archive (default ~/projects/rank444-f2-search), for seeded334.tsv.
# A leaf with a completion (SAT) ends the script at once with exit status 3.
set -u
D=${1:?folder of the raise}; C=${2:?class}; TH=${3:?threads}; G=${4:-}
HERE=$(cd "$(dirname "$0")" && pwd); ONELEAF=${ONELEAF:-$HERE/exp/oneleaf}
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
O=$D/open_leaves; mkdir -p "$O" || exit 2
touch "$O/decided.txt"
T=$(ls "$D"/qS_c$C.t 2> /dev/null) || { echo "no target file in $D"; exit 2; }
while :; do
  todo=0
  while IFS= read -r line; do
    leaf=${line#ABORT }
    grep -q -F " $leaf |" "$O/decided.txt" && continue
    todo=1
    k=$(( $(ls "$O" | grep -c '^leaf[0-9]*\.txt$') + 1 ))
    # a leaf that was started before keeps its number (and its record)
    for f in "$O"/leaf*.txt; do [ -e "$f" ] && [ "$(cat "$f")" = "$leaf" ] && k=$(basename "$f" .txt | sed 's/leaf//'); done
    echo "$leaf" > "$O/leaf$k.txt"
    echo "$(date '+%F %T') leaf $k starts ($TH threads${G:+, $G})" >> "$O/mopup.log"
    "$ONELEAF" "$T" --raw "$I/seeded334.tsv" "$C" --in "$O/leaf$k.txt" --threads "$TH" $G --log "$O/leaf$k.log" --logmin 300 \
      --sat "$O/leaf$k.sat" --progress 60 > "$O/leaf$k.out" 2>> "$O/leaf$k.err"; rc=$?
    v=$(head -1 "$O/leaf$k.out" | sed -E -n 's/^(UNSAT|SAT) raw: (.*)\| nodes ([0-9]+) time ([0-9.]+)s.*/\1 \2 | nodes \3 time \4s/p')
    [ -n "$v" ] || { echo "$(date '+%F %T') leaf $k: no verdict (rc $rc)" >> "$O/mopup.log"; exit 1; }
    echo "$v" >> "$O/decided.txt"
    echo "$(date '+%F %T') leaf $k: $(echo "$v" | cut -c1-5) $(echo "$v" | sed 's/.*| //')" >> "$O/mopup.log"
    case "$v" in SAT*) echo "SAT: a leaf over the time limit HAS a completion (open_leaves/leaf$k.out)" > "$D/open_decided.txt"; exit 3;; esac
  done < <(grep '^ABORT ' "$D/completions.txt" 2> /dev/null)
  # (distinct leaves: a job that runs again after a hard stop writes the ABORT line of its leaf a second time)
  na=$(grep '^ABORT ' "$D/completions.txt" 2> /dev/null | sort -u | grep -c .); nd=$(grep '^UNSAT ' "$O/decided.txt" | sed 's/ |.*//' | sort -u | grep -c .)
  if [ "$todo" = 0 ]; then
    if [ "${na:-0}" -gt 0 ] && [ "$nd" -ge "$na" ]; then
      echo "UNSAT: all $na leaves over the time limit have no completion (exp/oneleaf${G:+ $G}, $(awk -F'nodes ' '{split($2,a," "); s+=a[1]} END{print s}' "$O/decided.txt") nodes in all; the lines are in open_leaves/decided.txt)" > "$D/open_decided.txt"
    fi
    [ "${WATCH:-0}" = 1 ] && [ ! -s "$D/result.txt" ] || break
    sleep 60
  fi
done
