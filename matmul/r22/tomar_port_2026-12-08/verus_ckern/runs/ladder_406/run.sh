#!/bin/bash
# A worked example of the ladder (stage R3 of PLAN_reduction.md, src/ladder.rs) for the paper doc/verus_rank23.tex:
# the raise of class 406 from the bounds of Rudich and Rousseau.  The witness finder (../../../classes/rowcls.rs,
# not verified) gives every row of the 8 IPs its class and a group element.  Then the verified ladder runs twice:
#   1. class 406 alone: 25 of its 372 rows need bounds above RR's, so Ladder::raise must refuse it;
#   2. the 7 classes of dimension 5 that those 25 rows need (203, 206, 213, 218, 232, 234, 239), then class 406.
#   bash run.sh [TH]     TH threads (default 8); WORK=<a folder for the binary and the witness files>
# Records: ladder_406.log (without the times) and times.txt.
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
L=${L:-$P/verus_ckern/target/release/examples/ladder_v}
TH=${1:-8}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/ladder406.XXXXXX")}
T=$P/classes/class_table.tsv
mkdir -p "$WORK/wit" || exit 1
B=$WORK/rowcls_bin
(cd "$P/classes" && rustc --edition 2021 -O -C target-cpu=native rowcls.rs -o "$B") 2>/dev/null || { echo "cannot build rowcls"; exit 1; }
notime() { sed -E 's/ \([0-9.]+ s\)$//; s/; [0-9.]+ s( on [0-9]+ threads)?$//'; }
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads $TH" > "$R/times.txt"
: > "$R/ladder_406.log"
for c in c203 c206 c213 c218 c232 c234 c239 c406; do
  d=$P/inputs/small_classes/ip/$c
  echo "== rowcls $c" >> "$R/ladder_406.log"
  "$B" ip "$T" "$d/ipns" "$(awk '{print $1}' "$d/eb")" "$WORK/wit/$c.wit" --threads "$TH" 2>/dev/null \
    | sed 's/; search [0-9.]* s on [0-9]* threads//' >> "$R/ladder_406.log"
done
echo "== ladder: class 406 alone" >> "$R/ladder_406.log"
/usr/bin/time -p "$L" raise "$T" "$P" "$WORK/wit" "c406" --threads "$TH" > "$R/a.raw" 2> "$R/a.time"
notime < "$R/a.raw" >> "$R/ladder_406.log"
echo "== ladder: the 7 classes of dimension 5, then class 406" >> "$R/ladder_406.log"
/usr/bin/time -p "$L" raise "$T" "$P" "$WORK/wit" "c203,c206,c213,c218,c232,c234,c239,c406" --threads "$TH" > "$R/b.raw" 2> "$R/b.time"
notime < "$R/b.raw" >> "$R/ladder_406.log"
{ echo "class 406 alone:"; tail -1 "$R/a.raw"; cat "$R/a.time"; echo "the 7 classes, then class 406:"; tail -1 "$R/b.raw"; cat "$R/b.time"; } >> "$R/times.txt"
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')" >> "$R/times.txt"
rm -f "$R/a.raw" "$R/a.time" "$R/b.raw" "$R/b.time"
cat "$R/ladder_406.log"
