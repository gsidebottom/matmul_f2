#!/bin/bash
# run.sh: the gate of ckern --hints-out (2026-12-13).  The option must leave the search unchanged: the node files and
# the SCHEME lines of ckern_bin (../../ckern.rs with the option) must equal those of ckern_prev_bin (ckern.rs of the
# commit before; sources.sha256 has both sources), with the option off and on.
#   ckern_bin       ../../ckern.rs after the change
#   ckern_prev_bin  ckern.rs of the commit before
# Usage: PARTS=TABHL ./run.sh > run.out 2>&1
#  T. the 20 tests of ../scheme_print_2026-12-12 (as ../share_threads_2026-12-12/run.sh, 14 threads): prev, new with
#     the option off, new with it on; the node files must equal those of the tests there, and the SCHEME lines those
#     of prev.
#  A. the four families of ckern's gate on 10 threads: prev, off, on in 2 rounds (the order turns); the node files
#     must equal those of the 2026-12-09 gate, and the SCHEME lines (sorted, without their number) those of prev.  The
#     times of prev and off.
#  B. the families of leancal's gate on one thread: class460_20k, full_tensor_3k and class460_all; prev, off, on.
#  H. the hints of class460_20k and full_tensor_3k on 10 threads must equal those on one thread (B).
#  L. leancal --knat --hints-in: the search of Leancal/KNat.lean by the hints of B gives the verdict and the node count
#     of its scans on all 20,000 + 3,000 instances.
# The hint files stay in a temporary folder (15.5 MB for cap436_hard): parts A, B and H compare their sha256 with
# hints.sha256, and part L unpacks B_class460_20k.hints.zst and B_full_tensor_3k.hints.zst there.
R=$(cd "$(dirname "$0")" && pwd)
cd "$R" || exit 1
P=$(cd "$R/../../.." && pwd)
SP=$R/../scheme_print_2026-12-12
S=${GATE_DIR:-/private/tmp/claude-501/-Users-greg-projects-and-i-try/fdf9efe8-cc23-466a-af28-b22f9fdc339a/scratchpad/tomar}
K=$S/kernel
LC=$P/leancal
C=${CLONE:-$HOME/projects/rank333-f2}/data/checks/controls
PARTS=${PARTS:-TABHL}
TMP=${TMPDIR:-/tmp}/ckern_hints_$$
mkdir -p "$TMP"
echo "start $(date '+%Y-%m-%d %H:%M:%S')"
tm() {  # the times and counts of /usr/bin/time -l in a log
  awk '$2 == "real" { r = $1; u = $3; s = $5 } /instructions retired/ { i = $1 } /cycles elapsed/ { c = $1 }
       END { printf "real %s user %s sys %s instructions %s cycles %s", r, u, s, i, c }' "$1"
}
busy() { ps -Ao pcpu,comm -r | grep -v ckern | awk 'NR>1 && $1>50 {printf "%s(%s) ", $2, $1}'; }
recorded() {  # recorded FILE NAME: does the sha256 of FILE equal the one of NAME in hints.sha256?
  local want got
  want=$(awk -v n="$2" '$2 == n {print $1}' hints.sha256)
  got=$(shasum -a 256 < "$1" | awk '{print $1}')
  [ -n "$want" ] && [ "$want" = "$got" ] && echo equal || echo DIFFERENT
}
run() {  # run VERSION LOG NODES THREADS [options] FILE: prev, off or on
  local v=$1 lg=$2 nd=$3 th=$4 b=./ckern_bin
  shift 4
  [ "$v" = prev ] && b=./ckern_prev_bin
  local ho=()
  [ "$v" = on ] && ho=(--hints-out "${nd%.nodes}.hints")
  CKERN_THREADS=$th /usr/bin/time -l $b "${ho[@]}" "$@" --nodes-out "$nd" > "$lg" 2>&1 < /dev/null
}

# T. the tests
if [[ $PARTS == *T* ]]; then
  ft() {  # ft NAME INSTFILE [ckern options]
    local name=$1 inst=$2
    shift 2
    for v in prev off on; do
      run $v "T_$name.$v.log" "$TMP/T_$name.$v.nodes" 14 "$@" --maxnodes 100000000 "$inst"
    done
    local same=equal
    for v in prev off on; do cmp -s "$TMP/T_$name.$v.nodes" "$SP/$name.new.nodes" || same=DIFFERENT; done
    local sch=equal
    for v in off on; do
      cmp -s <(grep '^SCHEME' "T_$name.prev.log") <(grep '^SCHEME' "T_$name.$v.log") || sch=DIFFERENT
    done
    echo "T $name: node files of prev, off and on as in the test before: $same; SCHEME lines" \
         "$(grep -c '^SCHEME' "T_$name.on.log") (before $(grep -c '^SCHEME' "$SP/$name.new.log")), off and on as prev: $sch"
  }
  ft lader "$C/lader.a"
  ft lader_e0 "$C/lader.a" --E 0
  for k in 0 1 2 3 4 5 6 7 8 9 10 11; do
    ft pos$k "$C/pos$k.a" --target "$C/pos$k.t"
  done
  ft la_r23 "$SP/la_r23.txt"
  ft la_drop22 "$SP/la_drop22.txt"
  ft la_e1_r22 "$SP/la_e1_r22.txt" --E 1
  ft la_e1_r22_reps "$SP/la_e1_r22_reps.txt" --E 1
  ft la_e12_r21 "$SP/la_e12_r21.txt" --E 1,2
  ft la_e124_r20 "$SP/la_e124_r20.txt" --E 1,2,4
fi

# A. the families of ckern's gate, 10 threads
if [[ $PARTS == *A* ]]; then
  fa() {  # fa ROUND VERSION NAME FILE [ckern options]
    local r=$1 v=$2 name=$3 f=$4
    shift 4
    echo "A r$r $v $name start $(date +%T), other busy: $(busy)" >> load.log
    run $v "A_$name.$v.r$r.log" "$TMP/A_$name.$v.nodes" 10 "$@" "$f"
    local same=DIFFERENT sch=DIFFERENT
    cmp -s "$TMP/A_$name.$v.nodes" "$K/g_$name.ck" && same=equal
    # a SCHEME line starts with "SCHEME n", n in the order that the threads found them: compare the rest, sorted
    cmp -s <(grep '^SCHEME' "A_$name.prev.r1.log" | cut -d' ' -f3- | sort) \
           <(grep '^SCHEME' "A_$name.$v.r$r.log" | cut -d' ' -f3- | sort) && sch=equal
    echo "A r$r $v $name: node file of the 2026-12-09 gate $same; $(grep -c '^SCHEME' "A_$name.$v.r$r.log") SCHEME lines," \
         "as prev $sch; $(tm "A_$name.$v.r$r.log")"
  }
  fa4() {  # fa4 ROUND VERSION
    fa $1 $2 class485_line "$K/c485_50k.txt" --E 20,10
    fa $1 $2 cap436_hard "$S/leafreasons/c436/leaves_two_jobs.txt" --E 1,34,80 --maxnodes 300000
    fa $1 $2 point "$S/point/point_leaves_30k.txt" --E 1
    fa $1 $2 full_tensor "$S/admis/strata_head_30k.txt"
  }
  fa4 1 prev; fa4 1 off; fa4 1 on
  fa4 2 on; fa4 2 off; fa4 2 prev
  for name in class485_line cap436_hard point full_tensor; do
    echo "A hints of $name: as in hints.sha256 $(recorded "$TMP/A_$name.on.hints" "A_$name.hints")"
  done
fi

# B. the families of leancal's gate, one thread
if [[ $PARTS == *B* ]]; then
  fb() {  # fb VERSION NAME REF [ckern options] INSTANCES; REF is a node file or the sha256 file of one
    local v=$1 name=$2 ref=$3 same=DIFFERENT
    shift 3
    run $v "B_$name.$v.log" "$TMP/B_$name.$v.nodes" 1 "$@"
    case $ref in
      *.sha256) [ "$(shasum -a 256 < "$TMP/B_$name.$v.nodes" | awk '{print $1}')" = "$(awk '{print $1}' "$ref")" ] && same=equal;;
      *) cmp -s "$TMP/B_$name.$v.nodes" "$ref" && same=equal;;
    esac
    echo "B $v $name: node file kept by leancal $same; $(tm "B_$name.$v.log")"
  }
  T460=$LC/inputs/q460.t
  for v in prev off on; do
    fb $v class460_20k "$LC/runs/gate/class460_20k.ckern.nodes" --target "$T460" "$LC/inputs/q460_20k.a"
    fb $v full_tensor_3k "$LC/runs/gate/full_tensor_3k.ckern.nodes" "$LC/inputs/ts3k.txt"
  done
  zstd -q -dc "$LC/inputs/q460.a.zst" > "$TMP/q460.a"
  for v in prev off on; do
    fb $v class460_all "$LC/runs/gate/class460_all.nodes.sha256" --target "$T460" "$TMP/q460.a"
  done
  for name in class460_20k full_tensor_3k class460_all; do
    echo "B hints of $name: as in hints.sha256 $(recorded "$TMP/B_$name.on.hints" "B_$name.hints")"
  done
fi

# H. the hints do not depend on the number of threads
if [[ $PARTS == *H* ]]; then
  run on H_class460_20k.log "$TMP/H_class460_20k.nodes" 10 --target "$LC/inputs/q460.t" "$LC/inputs/q460_20k.a"
  run on H_full_tensor_3k.log "$TMP/H_full_tensor_3k.nodes" 10 "$LC/inputs/ts3k.txt"
  for name in class460_20k full_tensor_3k; do
    same=DIFFERENT
    same=$(recorded "$TMP/H_$name.hints" "B_$name.hints")
    echo "H $name: the hints on 10 threads and those of one thread (hints.sha256): $same"
  done
fi

# L. the search of KNat.lean by the hints
if [[ $PARTS == *L* ]]; then
  for name in class460_20k full_tensor_3k; do  # the records keep these two as .zst
    zstd -q -dc "B_$name.hints.zst" > "$TMP/L_$name.hints"
    echo "L hints of $name unpacked: as in hints.sha256 $(recorded "$TMP/L_$name.hints" "B_$name.hints")"
  done
  (cd "$LC" && .lake/build/bin/leancal --knat --hints-in "$TMP/L_class460_20k.hints" --target inputs/q460.t \
      inputs/q460_20k.a) > L_class460_20k.log 2>&1
  (cd "$LC" && .lake/build/bin/leancal --knat --hints-in "$TMP/L_full_tensor_3k.hints" inputs/ts3k.txt) \
      > L_full_tensor_3k.log 2>&1
  for name in class460_20k full_tensor_3k; do
    echo "L $name: $(grep 'the search by the hints' "L_$name.log" | sed 's/; [0-9]* ns.*//')"
  done
fi
rm -rf "$TMP"
echo "end $(date '+%Y-%m-%d %H:%M:%S')"
