#!/bin/bash
# split_jobs.sh SRC DST K : from the folder SRC of a stopped raise of run_plane4.sh, the job list and the state file of
# a new folder DST in which every job that is not done is cut into its sub-jobs K levels below: the nodes of the
# search itself at that depth (--roots of lp/lineenum9vrf.cc), so the sub-jobs of a job hold exactly its leaves.
#   DST/frontier3.txt  the done jobs of SRC (their prefixes), then the sub-jobs, numbered in that order; the search
#                      takes prefixes of any length (--frontierfile), and run_plane4.sh resumes from this list
#   DST/state.txt      the lines of the done jobs with their new numbers
#   DST/split.txt      the record: counts, options, and the nodes of the search above the sub-jobs (in no job's count)
# run_plane4.sh calls this script at a resume with SPLIT=K and exchanges the two lists in the raise's own folder: use
# that.  By hand, the caller copies ip.txt and the other files of the raise (completions.txt, assume.txt, raisex.txt
# and mkip.log too: the result line and the leaf checks read them).  The search program and its options must be those of the
# raise: ENUM (default SRC/bin/enum), LPARGS (e.g. "--lp 1 20 --sepmode 1 --inherit 1 --lpadd 10 --donate 12 --sibk 4")
# and the environment of run_plane4.sh (INHTAU, WARMX, WXI, FREEX, SKIPX; for a point IP also SEPT, WTAU, ..).  TH: threads.
set -u
SRC=${1:?folder of the stopped raise}; DST=${2:?new folder}; K=${3:?levels}
TH=${TH:-2}; ENUM=${ENUM:-$SRC/bin/enum}; LPARGS=${LPARGS:?the options of the search as the raise ran it}
[ -s "$SRC/ip.txt" ] && [ -s "$SRC/frontier3.txt" ] || { echo "no ip.txt or frontier3.txt in $SRC"; exit 1; }
mkdir -p "$DST" || exit 1
[ -e "$DST/frontier3.txt" ] && { echo "$DST has a job list already"; exit 1; }
touch "$SRC/state.txt" 2> /dev/null
python3 - "$SRC" "$DST" <<'PY' || exit 1
import sys
src, dst = sys.argv[1], sys.argv[2]
fr = [l.split() for l in open(src + '/frontier3.txt') if l.strip()]
assert all(int(f[0]) == i for i, f in enumerate(fr)), 'the job list is not numbered in order'
done = {}
try:
    for l in open(src + '/state.txt'):
        p = l.split()
        if len(p) == 4: done.setdefault(int(p[0]), l.split(None, 1)[1].rstrip('\n'))
except FileNotFoundError: pass
opn = [f[1] for i, f in enumerate(fr) if i not in done]
assert len(set(f[1] for f in fr)) == len(fr), 'a prefix occurs twice'
open(dst + '/roots.txt', 'w').write(''.join(p + '\n' for p in opn))
print('jobs %d, done %d, to cut %d' % (len(fr), len(done), len(opn)))
PY
( cd "$DST" && DUMPFRONTIER=sub.txt DUMPONLY=1 INHTAU=${INHTAU:-0.5} WARMX=${WARMX:-1} WXI=${WXI:-1e-8} FREEX=${FREEX:-1} SKIPX=${SKIPX:-2} \
    "$ENUM" "$SRC/ip.txt" $LPARGS --threads "$TH" --roots roots.txt "$K" --seed 1 > dump.log 2>&1 ) || { echo "the search failed: $(tail -1 "$DST/dump.log")"; exit 1; }
grep -q '^roots ' "$DST/dump.log" || { echo "no line of the roots in dump.log"; exit 1; }
# a leaf above the sub-jobs would be in no job (it cannot be for K far below the length of the search)
grep '^roots ' "$DST/dump.log" | tail -1 | grep -q 'leaves above 0$' || { echo "leaves above the sub-jobs: $(grep '^roots ' "$DST/dump.log" | tail -1)"; exit 1; }
python3 - "$SRC" "$DST" "$K" "$LPARGS" <<'PY' || exit 1
import sys
src, dst, K, lpargs = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
fr = [l.split() for l in open(src + '/frontier3.txt') if l.strip()]
done = {}
for l in open(src + '/state.txt'):
    p = l.split()
    if len(p) == 4: done.setdefault(int(p[0]), p[1:])
opn = set(f[1] for i, f in enumerate(fr) if i not in done)
sub = [l.split() for l in open(dst + '/sub.txt') if l.strip()]
subs = [s[1] for s in sub]
assert len(set(subs)) == len(subs), 'a sub-job occurs twice'
per = {}
for s in subs:
    v = s.split(',')
    root = None
    for n in range(1, len(v)):                 # the root of a sub-job: its prefix among the cut jobs
        if ','.join(v[:n]) in opn: root = ','.join(v[:n]); break
    assert root is not None, 'a sub-job without a root: ' + s
    assert len(v) == len(root.split(',')) + K, 'a sub-job at another depth: ' + s
    per[root] = per.get(root, 0) + 1
out, st = [], []
for i, f in enumerate(fr):
    if i in done:
        st.append('%d %s\n' % (len(out), ' '.join(done[i]))); out.append(f[1])
nd = len(out)
out += subs
open(dst + '/frontier3.txt', 'w').write(''.join('%d %s\n' % (i, p) for i, p in enumerate(out)))
open(dst + '/state.txt', 'w').write(''.join(st))
rl = [l.strip() for l in open(dst + '/dump.log') if l.startswith('roots ')][-1]
empty = len(opn) - len(per)
rec = ['split_jobs.sh: the jobs of %s that were not done, cut %d levels down' % (src, K),
       'options of the search: %s' % lpargs,
       'jobs before: %d (done %d, cut %d); jobs now: %d (done %d, sub-jobs %d); cut jobs without a sub-job (dead on replay or empty): %d' % (len(fr), nd, len(opn), len(out), nd, len(subs), empty),
       'the search: %s' % rl,
       'sub-jobs a cut job: least %d, most %d' % (min(per.values()) if per else 0, max(per.values()) if per else 0)]
open(dst + '/split.txt', 'w').write('\n'.join(rec) + '\n')
print('\n'.join(rec))
PY
