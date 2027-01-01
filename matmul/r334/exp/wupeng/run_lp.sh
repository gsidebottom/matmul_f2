#!/bin/bash
# run_lp.sh WP_SRC TOMAR_INPUTS ROUTE_TXT OUT_DIR : the linear-program test of Wu and Peng's relaxation for <3,4,4>
# (wp_lp.py, wp_exact.py) with its controls, each case into its own file of OUT_DIR, which must be new or empty.
#   WP_SRC        their repository, unpacked (verify_rectangular_bootstrap.py, disjoint-relaxation-witnesses.json)
#   TOMAR_INPUTS  the folder with seeded334.tsv and table_v2.tsv of Tomar's search archive
#   ROUTE_TXT     route.txt of the verified run (verus334/runs/route/make_route.sh makes it)
# The cases, in this order (2 to 4 minutes in all, on one or two threads):
#   lp_gate32.out                   control: length 32 with their constraints; their witness fits every row; FEASIBLE
#   lp_gate31_elastic.out           control: length 31 with their constraints; NOT FEASIBLE (their paper proves that)
#   lp_gate31x_elastic.out          the same without "no rectangular coefficient of rank one": FEASIBLE
#   lp_test32.out, lp_test32b.out   length 32 with our bounds and no rectangular coefficient of rank one
#   lp_test32_elastic_notriple.out  the same with no entry that needs three slots
#   exact.out, witness_344_32_ours.json   a witness in exact arithmetic, through their own check
# OUT_DIR also gets wp_mod.py, the copy of their verifier that mk_mod.py makes (their program: not for this repository).
# The Python runs have no network access where sandbox-exec exists (macOS); elsewhere the caller sees to that.
# python3 -E and not -I for the two programs that need scipy: see the header of wp_lp.py.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
WP=${1:?their repository}; IN=${2:?the folder of Tomar inputs}; ROUTE=${3:?route.txt}; OUT=${4:?the output folder}
mkdir -p "$OUT" || exit 2
[ -z "$(ls -A "$OUT")" ] || { echo "$OUT is not empty: the test starts clean" >&2; exit 2; }
OUT=$(cd "$OUT" && pwd)
py() {
  if command -v sandbox-exec > /dev/null 2>&1; then sandbox-exec -p '(version 1) (allow default) (deny network*)' python3 "$@"
  else python3 "$@"; fi
}
one() {
  f=$1; shift
  { date '+%Y-%m-%d %H:%M:%S'; py -E -u "$@"; echo "rc $?"; date '+%Y-%m-%d %H:%M:%S'; } > "$OUT/$f" 2>&1
  echo "$f: $(grep -h -E '^RESULT|^THEIR CHECK|^rc ' "$OUT/$f" | tr '\n' ' ')"
}
py -I "$HERE/mk_mod.py" "$WP/verify_rectangular_bootstrap.py" "$OUT/wp_mod.py" || exit 1
L=$HERE/wp_lp.py
one lp_gate32.out "$L" "$WP" "$IN" "$ROUTE" gate32 --time 600
one lp_gate31_elastic.out "$L" "$WP" "$IN" "$ROUTE" gate31 --elastic --time 1200
one lp_gate31x_elastic.out "$L" "$WP" "$IN" "$ROUTE" gate31x --elastic --time 600
one lp_test32.out "$L" "$WP" "$IN" "$ROUTE" test32 --time 600
one lp_test32b.out "$L" "$WP" "$IN" "$ROUTE" test32b --time 600
one lp_test32_elastic_notriple.out "$L" "$WP" "$IN" "$ROUTE" test32 --elastic --notriple --time 600
one exact.out "$HERE/wp_exact.py" "$WP" "$IN" "$ROUTE" "$OUT/wp_mod.py" "$OUT/witness_344_32_ours.json"
echo "done: $(ls "$OUT" | tr '\n' ' ')"
