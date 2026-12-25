#!/bin/bash
# exp/ladder_low.sh DIR [CLASS...] : proves again the bounds of the 40 low plane classes of gate/low_planes.txt (our
# survey of 2026-12-22), which a point search can take as ASSUME=class=bound,... (run_plane4.sh).  Each class gets the
# steps of run_plane4.sh from the bound of Tomar's table up to the listed bound (a step from its own bound L: a search
# of length L over the IP of the class, every leaf refuted).  A step proves the bound for the class of the transposes
# too, so of a pair only the class with the smaller number runs.  A step rests on Tomar's table for the classes above
# the plane and on the step before it for its own class; no step uses another plane class.  A step that ends OPEN (a
# leaf over the time limit) gets mopup_open.sh.
#   DIR       the folder of the steps (c<C>_L<L>/), made if it is missing; a step with a result line is kept
#   CLASS...  only these classes (default: all of the list)
# Environment: STH, CTH (threads of the search and of leafcheck, default 4 and 4), SECS (limit of a search, default
# 3600), LEAFSECS (limit of a leaf, default 300), GPU (default 1; without Metal leafcheck says so and uses the CPU),
# B334 (Tomar's archive, default ~/projects/rank444-f2-search).
# The last lines: the list class=bound that the steps in DIR prove (DIR/low_proved.txt, one line with commas, as ASSUME
# takes it), and whether it is the list of gate/low_planes.txt.
set -u
D=${1:?folder of the steps}; shift
HERE=$(cd "$(dirname "$0")/.." && pwd); B334=${B334:-$HOME/projects/rank444-f2-search}
LIST=$HERE/gate/low_planes.txt
mkdir -p "$D" || exit 2; D=$(cd "$D" && pwd)
only=" $* "; fail=0
while read -r c t p tr; do
  case "$c" in ''|'#'*) continue;; esac
  [ "$tr" -lt "$c" ] && continue                      # the class of the transposes has the smaller number: it runs
  [ $# -gt 0 ] && case "$only" in *" $c "*|*" $tr "*) ;; *) continue;; esac
  L=$t
  while [ "$L" -lt "$p" ]; do
    S=$D/c${c}_L$L
    if ! head -1 "$S/result.txt" 2> /dev/null | grep -q -E "RAISED to $((L+1))|OPEN"; then
      RP4_DIR=$S B334=$B334 CTH=${CTH:-4} SECS=${SECS:-3600} LEAFSECS=${LEAFSECS:-300} GPU=${GPU:-1} \
        bash "$HERE/run_plane4.sh" "$c" "$L" "${STH:-4}" > "$S.out" 2>&1 < /dev/null
    fi
    r=$(head -1 "$S/result.txt" 2> /dev/null | cut -c1-240)
    case "$r" in
      "c$c L=$L RAISED to $((L+1))"*) ;;
      "c$c L=$L OPEN"*) B334=$B334 bash "$HERE/mopup_open.sh" "$S" "$c" "${CTH:-4}" --gauge < /dev/null
        head -1 "$S/open_decided.txt" 2> /dev/null | grep -q '^UNSAT' || {
          echo "class $c at L = $L: a leaf over the limit is not refuted:"
          head -1 "$S/open_decided.txt" 2> /dev/null | cut -c1-110
          fail=1; break; } ;;
      *) echo "class $c at L = $L: $r"; fail=1; break;;
    esac
    size=$(head -1 "$S/result.txt" | sed -n -E 's/.*state: ([0-9]+ jobs, [0-9]+ nodes, [0-9]+ leaves).*/\1/p')
    echo "$(date '+%F %T') class $c (and $tr): $L -> $((L+1))  ($size)"
    L=$((L+1))
  done
done < "$LIST"
# what the steps in DIR prove: for a class and the class of its transposes, one more than the last step in a row
python3 -I - "$D" "$LIST" ${1:+partial} <<'PY'
import os, sys
D, LIST = sys.argv[1], sys.argv[2]
want, got = {}, {}
for l in open(LIST):
    if not l.strip() or l.startswith('#'): continue
    c, t, p, tr = map(int, l.split()); want[c] = p
    if tr < c: continue
    L = t
    while True:
        f = os.path.join(D, 'c%d_L%d' % (c, L))
        try: r = open(os.path.join(f, 'result.txt')).readline()
        except OSError: break
        ok = r.startswith('c%d L=%d RAISED to %d' % (c, L, L + 1))
        if not ok and r.startswith('c%d L=%d OPEN' % (c, L)):
            try: ok = open(os.path.join(f, 'open_decided.txt')).readline().startswith('UNSAT')
            except OSError: ok = False
        if not ok: break
        L += 1
    if L > t: got[c] = L; got[tr] = L
line = ','.join('%d=%d' % (c, got[c]) for c in sorted(got))
open(os.path.join(D, 'low_proved.txt'), 'w').write(line + '\n')
print('proved in %s: %s' % (D, line))
if len(sys.argv) > 3: sys.exit(0)
if {c: b for c, b in got.items()} == want: print('THE LIST IS THE LIST OF gate/low_planes.txt (%d classes)' % len(want))
else:
    low = ' '.join('%d=%d' % (c, want[c]) for c in sorted(want) if got.get(c, 0) < want[c])
    print('THE LIST DIFFERS from gate/low_planes.txt: missing or lower: ' + low)
    sys.exit(1)
PY
rc=$?
[ $# -gt 0 ] && exit $fail
[ $fail = 0 ] && exit $rc; exit 1
