#!/bin/bash
# The verified driver writes the schemes that it finds (ipenum_v --schemes-out), on <2,2,3> with 11 terms.
#
# <2,2,3> is the quotient of <3,3,3> by E, the span of the five matrix units outside the upper left 2x2 block of the
# first factor (../mm223/run.sh makes the IP files).  The leaf keeps the kernel's second and third factors when the
# kernel finds a scheme (IpLeaf::found, src/ip_leaf.rs).  The driver writes each scheme with the vectors of the labels
# as its first factors, after the verified check_scheme (src/scheme.rs) has checked its terms: a decomposition of
# <3,3,3> modulo E, first factors outside E, nonzero second and third factors.
# 1. One thread, with the split 3 of ipenum's record: the first 100 schemes in the order of the search.  The lines
#    must equal those of ipenum's record ../../../../../../doc/verus_rank23_scheme223.txt (unverified ipenum, its two
#    checks) in the job, the number of terms, E and the 11 terms; doc/verus_rank23_scheme223.py checks them again by
#    multiplying matrices.  The lines go to r11_schemes.txt beside this script.
# 2. All 522 schemes, on one thread and on four threads: the same lines; all pass both checks.
# 3. Controls at run time (--spoil-scheme K, four threads, all 522 schemes): K = a, c, ein, b0 must make the verified
#    check fail on every scheme (ein and b0 add a term that keeps a decomposition modulo E, so only the tests of the
#    factors can fail them); K = e must pass every scheme.
# 4. With 10 terms: no scheme, an empty file.
#   bash run.sh      WORK=<a folder for the IP files and the logs> (a new temporary folder by default)
set -u
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
TOP=$(cd "$P/../../.." && pwd)
V=${V:-$P/verus_ckern/target/release/examples/ipenum_v}
WORK=${WORK:-$(mktemp -d "${TMPDIR:-/tmp}/mm223s.XXXXXX")}
mkdir -p "$WORK" || exit 1
python3 "$P/verus_ckern/runs/mm223/make_ip.py" "$WORK" || exit 1
CHK=$TOP/doc/verus_rank23_scheme223.py
REC=$TOP/doc/verus_rank23_scheme223.txt
ARGS="--order $WORK/order.txt --complete --E 4,32,64,128,256 --maxnodes 1000000 --split 3"
echo "start $(date '+%Y-%m-%d %H:%M:%S'); driver $(shasum -a 256 "$V" | cut -c1-12)"

echo "== 1. one thread, the first 100 schemes"
/usr/bin/time -p "$V" "$WORK/r11.ip" $ARGS --threads 1 --schemes-out "$R/r11_schemes.txt" > "$WORK/t1.log" 2>&1
echo "exit $?"
grep '^verified completion search\|^schemes:\|^real\|^user' "$WORK/t1.log"
python3 - "$R/r11_schemes.txt" "$REC" <<'EOF'
import sys
def load(p):
    out = []
    for line in open(p):
        if line.startswith("SCHEME"):
            head, terms = line.rstrip("\n").split(": ", 1)
            f = head.split()
            out.append((f[1], f[2] + " " + f[3], f[5], f[7], terms))
    return out
v, i = load(sys.argv[1]), load(sys.argv[2])
same = sum(1 for a, b in zip(v, i) if a == b)
print("%d of %d lines equal ipenum's record (%d lines) in n, the job, the number of terms, E and the terms" % (same, len(v), len(i)))
EOF
python3 "$CHK" "$R/r11_schemes.txt" | head -1

echo "== 2. all 522 schemes, on one thread and on four threads"
for th in 1 4; do
  "$V" "$WORK/r11.ip" $ARGS --threads $th --schemes-out "$WORK/all_t$th.txt" --schemes-max 1000 > "$WORK/all_t$th.log" 2>&1
  echo "threads $th: exit $?; $(grep '^schemes:' "$WORK/all_t$th.log")"
  echo "  $(python3 "$CHK" "$WORK/all_t$th.txt" | head -1)"
done
if cmp -s <(sed 's/^SCHEME [0-9]* //' "$WORK/all_t1.txt") <(sed 's/^SCHEME [0-9]* //' "$WORK/all_t4.txt"); then
  echo "the two files have the same lines in the same order"
else
  echo "the two files DIFFER"
fi

echo "== 3. controls at run time (--spoil-scheme), four threads, all 522 schemes"
for k in a c ein b0 e; do
  "$V" "$WORK/r11.ip" $ARGS --threads 4 --schemes-out "$WORK/spoil_$k.txt" --schemes-max 1000 --spoil-scheme $k > "$WORK/spoil_$k.log" 2>&1
  echo "$k: exit $?; $(grep -c 'verified-check FAILED' "$WORK/spoil_$k.txt") FAILED, $(grep -c 'verified-check ok' "$WORK/spoil_$k.txt") ok"
done
python3 - "$CHK" "$WORK/spoil_ein.txt" "$WORK/spoil_b0.txt" <<'EOF'
import importlib.util, sys
spec = importlib.util.spec_from_file_location("chk", sys.argv[1])
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
for p in sys.argv[2:]:
    sch = [[tuple(m.num(f) for f in t.split(":")) for t in line.split(": ", 1)[1].split()] for line in open(p)]
    good = sum(1 for terms in sch if m.gives(terms, m.MOD_E))
    print("%s: %d of %d schemes with %d terms are still decompositions modulo E (16 x 512 pairs)" % (p.split("/")[-1], good, len(sch), len(sch[0])))
EOF

echo "== 4. ten terms"
"$V" "$WORK/r10.ip" $ARGS --threads 4 --schemes-out "$WORK/r10.txt" > "$WORK/r10.log" 2>&1
echo "exit $?; $(grep '^verified completion search' "$WORK/r10.log")"
echo "$(grep '^schemes:' "$WORK/r10.log" | cut -c1-60); the file has $(wc -l < "$WORK/r10.txt" | tr -d ' ') lines"
echo "DONE $(date '+%Y-%m-%d %H:%M:%S')"
