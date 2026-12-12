#!/bin/bash
# regate.sh: the regate of ckern after the scheme print.  The new binary (ckern_bin) and the binary built from
# ckern.rs before the print (ckern_old_bin) run on three sets of instances with known results:
#  A. the four families of ckern's gate of 2026-12-09 (../gate.sh, records ../gate_four_families.out): the node files
#     (verdict and nodes per instance) must equal that gate's node files of ckern (g_NAME.ck), and against
#     leafreasons (his tsolve4 again, g_NAME.ref) the verdicts and the node counts of the refuted instances must be
#     the same.  The inputs are in the scratchpad of that gate (GATE_DIR), named by sha256 in inputs.sha256.
#  B. the families of ../../leancal/gate.sh: the node files must equal the node files kept in ../../leancal/runs/gate
#     (class460_all: its sha256).
#  C. the 22 files of solutions over the node limit of the route (../../classes/runs/full and small, *.hard.uniq),
#     with the flags of run_classes.sh and run_small_classes.sh: the lines "instances .." (up to the seconds) and
#     "nodes .. in all" must equal those of the full runs (*.hard.log).
# Every run is timed by /usr/bin/time -l.  C runs PROCS processes at once, each on one thread (a file of fewer than
# 64 instances runs on one thread anyway).  For correctness alone, beside timed work of others:
#   taskpolicy -b ./regate.sh > regate.out 2>&1
# PARTS (default ABC) names the parts to run.  C skips a run whose log already ends in its "nodes" line and its
# timing and whose node file exists, so a second run finishes a part C that a time limit stopped:
#   PARTS=C PROCS=10 ./regate.sh > regate_c.out 2>&1
R=$(cd "$(dirname "$0")" && pwd)
cd "$R" || exit 1
P=$(cd "$R/../../.." && pwd)
S=${GATE_DIR:-/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar}
K=$S/kernel
LC=$P/leancal
PROCS=${PROCS:-4}
PARTS=${PARTS:-ABC}
TMP=${TMPDIR:-/tmp}/ckern_regate_$$
mkdir -p "$TMP"
echo "start $(date '+%Y-%m-%d %H:%M:%S')"

# A. the families of ckern's gate
fa() {  # fa NAME FILE ckern-options..
  local name=$1 f=$2
  shift 2
  : > "A_$name.schemes"
  CKERN_THREADS=10 /usr/bin/time -l ./ckern_bin "$@" --schemes-out "A_$name.schemes" --nodes-out "A_$name.new.nodes" "$f" \
      > "A_$name.new.log" 2>&1
  CKERN_THREADS=10 /usr/bin/time -l ./ckern_old_bin "$@" --nodes-out "A_$name.old.nodes" "$f" > "A_$name.old.log" 2>&1
  local a=DIFFERENT b=DIFFERENT
  cmp -s "A_$name.new.nodes" "$K/g_$name.ck" && a=equal
  cmp -s "A_$name.old.nodes" "$K/g_$name.ck" && b=equal
  paste -d' ' "$K/g_$name.ref" "A_$name.new.nodes" | awk -v n="$name" -v a=$a -v b=$b '
    {t++; v1=$1; n1=$2; i=3; if($3=="hp"||$3=="rz"){i=4} if($i=="hp"||$i=="rz"){i++} v2=$i; n2=$(i+1);
     if(v1!=v2) dv++; else if(v1=="UNSAT" && n1!=n2) dn++; if(v1=="UNSAT") {u++; s+=n1} if(v1=="SAT") sat++; if(v1=="ABORT") ab++}
    END{printf "A %-14s %6d instances: UNSAT %d (%d nodes), SAT %d, over the limit %d | against leafreasons: verdicts differing %d, UNSAT node counts differing %d | node file of the 2026-12-09 gate: new %s, old %s\n",
        n, t, u, s, sat+0, ab+0, dv+0, dn+0, a, b}'
  echo "  new: $(grep -c '^SCHEME' "A_$name.new.log") SCHEME lines; $(grep '^schemes found' "A_$name.new.log")"
}
if [[ $PARTS == *A* ]]; then
  fa class485_line "$K/c485_50k.txt" --E 20,10
  fa cap436_hard "$S/leafreasons/c436/leaves_two_jobs.txt" --E 1,34,80 --maxnodes 300000
  fa point "$S/point/point_leaves_30k.txt" --E 1
  fa full_tensor "$S/admis/strata_head_30k.txt"
  shasum -a 256 "$K/c485_50k.txt" "$S/leafreasons/c436/leaves_two_jobs.txt" "$S/point/point_leaves_30k.txt" \
      "$S/admis/strata_head_30k.txt" "$K"/g_*.ref "$K"/g_*.ck | sed "s|$S/||" > inputs.sha256
  if [ -s A_cap436_hard.schemes ]; then
    cp "$S/leafreasons/c436/leaves_two_jobs.txt" cap436_leaves_two_jobs.txt
    python3 -I check_scheme_lines.py A_cap436_hard.schemes cap436_leaves_two_jobs.txt > A_cap436_hard.check.out
    echo "  check of the schemes of cap436_hard from their text: $(tail -1 A_cap436_hard.check.out)"
  fi
fi

# B. the families of leancal's gate (one thread, as there)
fb() {  # fb NAME REF ckern-options.. INSTANCES; REF is a node file or the sha256 file of one
  local name=$1 ref=$2
  shift 2
  CKERN_THREADS=1 /usr/bin/time -l ./ckern_bin "$@" --nodes-out "$TMP/B_$name.new.nodes" > "B_$name.new.log" 2>&1
  CKERN_THREADS=1 /usr/bin/time -l ./ckern_old_bin "$@" --nodes-out "$TMP/B_$name.old.nodes" > "B_$name.old.log" 2>&1
  local a=DIFFERENT b=DIFFERENT
  case $ref in
    *.sha256)
      h=$(awk '{print $1}' "$ref")
      [ "$(shasum -a 256 < "$TMP/B_$name.new.nodes" | awk '{print $1}')" = "$h" ] && a=equal
      [ "$(shasum -a 256 < "$TMP/B_$name.old.nodes" | awk '{print $1}')" = "$h" ] && b=equal;;
    *)
      cmp -s "$TMP/B_$name.new.nodes" "$ref" && a=equal
      cmp -s "$TMP/B_$name.old.nodes" "$ref" && b=equal;;
  esac
  echo "B $name: $(wc -l < "$TMP/B_$name.new.nodes" | tr -d ' ') instances, $(awk '{s+=$2} END {print s}' "$TMP/B_$name.new.nodes") nodes; node file kept by leancal: new $a, old $b; $(grep -c '^SCHEME' "B_$name.new.log") SCHEME lines"
}
if [[ $PARTS == *B* ]]; then
  fb class460_20k "$LC/runs/gate/class460_20k.ckern.nodes" --target "$LC/inputs/q460.t" "$LC/inputs/q460_20k.a"
  fb full_tensor_3k "$LC/runs/gate/full_tensor_3k.ckern.nodes" "$LC/inputs/ts3k.txt"
  zstd -q -dc "$LC/inputs/q460.a.zst" > "$TMP/q460.a"
  fb class460_all "$LC/runs/gate/class460_all.nodes.sha256" --target "$LC/inputs/q460.t" "$TMP/q460.a"
fi

# C. the hard files of the route, largest first
CR=$P/classes/runs
{
  for c in 485 420 470 487 490 465 455; do echo "c$c $CR/full/c$c.hard.uniq $(awk '{print $1}' "$P/inputs/e1g/ip/hcap/run/c$c/eb") $CR/full/c$c.hard.log"; done
  for nm in e303 e284 e321 e205 e236 e204 e203 e207 e213 e212 e218 e394 e237 e159 e245; do
    echo "$nm $CR/small/$nm.hard.uniq $(awk '{print $1}' "$P/inputs/small_classes/ip/c${nm#?}/eb") $CR/small/$nm.hard.log"
  done
} > C_files.txt
[[ $PARTS == *C* ]] || { rm -rf "$TMP"; echo "end $(date '+%Y-%m-%d %H:%M:%S')"; exit 0; }
while read name f e ref; do
  for v in new old; do
    if [ -s "C_$name.$v.nodes" ] && grep -q '^nodes' "C_$name.$v.log" 2>/dev/null &&
        grep -q 'instructions retired' "C_$name.$v.log"; then echo "C $name $v: finished before, kept"; continue; fi
    echo "$name $v $f $e" >> "$TMP/C_runs.txt"
  done
done < C_files.txt
[ -s "$TMP/C_runs.txt" ] && xargs -P "$PROCS" -n 4 sh -c '
  if [ "$2" = new ]; then b=./ckern_bin; x="--schemes-out C_$1.schemes"; : > "C_$1.schemes"; else b=./ckern_old_bin; x=""; fi
  rm -f "C_$1.$2.nodes"
  CKERN_THREADS=1 /usr/bin/time -l $b --E "$4" --maxnodes 2000000000 $x --nodes-out "C_$1.$2.nodes" "$3" > "C_$1.$2.log" 2>&1' _ \
  < "$TMP/C_runs.txt"
bad=0
while read name f e ref; do
  want=$(grep '^instances' "$ref" | sed 's/;.*//'); wantn=$(grep '^nodes' "$ref")
  st=""
  for v in new old; do
    got=$(grep '^instances' "C_$name.$v.log" | sed 's/;.*//'); gotn=$(grep '^nodes' "C_$name.$v.log")
    if [ "$got" = "$want" ] && [ "$gotn" = "$wantn" ]; then st="$st $v as the full run;"; else
      bad=$((bad + 1)); st="$st $v DIFFERENT ($got | $gotn);"; fi
  done
  same=DIFFERENT; cmp -s "C_$name.new.nodes" "C_$name.old.nodes" && same=equal
  echo "C $name (E $e): $want; $wantn |$st node files of new and old $same; $(grep -c '^SCHEME' "C_$name.new.log") SCHEME lines"
done < C_files.txt
echo "C: runs different from the full run: $bad"
rm -rf "$TMP"
echo "end $(date '+%Y-%m-%d %H:%M:%S')"
