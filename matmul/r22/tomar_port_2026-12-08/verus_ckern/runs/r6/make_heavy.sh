#!/bin/bash
# make_heavy.sh: writes heavy_jobs.txt, the jobs of the route's runs that took more than 300 seconds, each by its
# elements, for the driver rank_v, which splits these jobs again at depth split + 4 so that no long job runs alone on
# one thread.
#
# The route's job logs (../../../classes/runs/full/cN.jobs and ../../../classes/runs/small/eN.jobs, lines "index name
# nodes leaves check seconds ...") name a job by its index in ipenum's job list.  The verified search cuts branches
# before the split depth that ipenum keeps, so its job list is shorter and an index names another job there.  The
# elements of a job (the prefix of the search) name the same job in both lists.
#
# This script builds ipenum (../../../classes/ipenum.rs) with one addition: with IPENUM_LIST_JOBS=FILE it writes its
# job list ("index elements") and stops.  For each class whose job log has a job over 300 s, it runs ipenum with the
# options of the route's run of the class, checks that the list has as many jobs as the job log, and writes a line
# for each long job:  cN index seconds leaves elements
# usage: bash make_heavy.sh     (about a minute; writes heavy_jobs.txt beside this script)
set -eu
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../../.." && pwd)
C=$P/classes
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
cp "$C/ipenum.rs" "$C/ckern_lib.rs" "$W/"
python3 - "$W/ipenum.rs" <<'PY'
import sys
p = sys.argv[1]
t = open(p).read()
anchor = '    let njobs_all = all_jobs.len();\n'
assert t.count(anchor) == 1, 'ipenum.rs: the line before which the job list is written is not there once'
add = '''    if let Ok(p) = env::var("IPENUM_LIST_JOBS") {
        let mut s = String::new();
        for (i, j) in all_jobs.iter().enumerate() {
            let es: Vec<String> = j.iter().map(|x| x.to_string()).collect();
            s.push_str(&format!("{} {}\\n", job_names[i], es.join(",")));
        }
        fs::write(&p, s).expect("cannot write the job list");
        std::process::exit(0);
    }
'''
open(p, 'w').write(t.replace(anchor, add + anchor))
PY
(cd "$W" && rustc --edition 2021 -O -C target-cpu=native ipenum.rs -o ipenum_list 2> rustc.log) || { cat "$W/rustc.log"; exit 1; }
out=$R/heavy_jobs.txt.tmp
{
  echo "# heavy_jobs.txt (make_heavy.sh): the jobs of the route's runs over 300 s, by their elements"
  echo "# class index seconds leaves elements   (index: in ipenum's job list and the job log; seconds, leaves: the job log)"
} > "$out"
for log in "$C"/runs/full/c*.jobs "$C"/runs/small/e*.jobs "$C"/runs/small/h*.jobs; do
  [ -f "$log" ] || continue
  n_long=$(grep -v '^#' "$log" | awk '$6 > 300' | wc -l | tr -d ' ')
  [ "$n_long" = 0 ] && continue
  name=$(basename "$log" .jobs)
  c=${name#?}
  case "$log" in
    */runs/full/*)
      ipd=$P/inputs/e1g/ip/hcap/run/c$c
      chosen=$(cat "$C/runs/full/order_$c.chosen")
      ord=$P/${chosen##*tomar_port_2026-12-08/}
      case $c in 485|487|490) split=5;; *) split=6;; esac;;
    *)
      ipd=$P/inputs/small_classes/ip/c$c
      ord=$ipd/o_tighta
      split=5;;
  esac
  E=$(awk '{print $1}' "$ipd/eb")
  IPENUM_LIST_JOBS="$W/$name.list" "$W/ipenum_list" search "$ipd/ipns" --order "$ord" --split $split \
      --complete --E "$E" --maxnodes 1000000 > "$W/$name.out" 2>&1 || { cat "$W/$name.out"; exit 1; }
  n_list=$(wc -l < "$W/$name.list" | tr -d ' ')
  n_log=$(grep -v '^#' "$log" | wc -l | tr -d ' ')
  [ "$n_list" = "$n_log" ] || { echo "$name: $n_list jobs in ipenum's list, $n_log in the job log"; exit 1; }
  # the job log names each job once, by its index and its name (equal in a run with --split)
  grep -v '^#' "$log" | awk -v n="$n_log" -v nm="$name" '$1 != $2 || $1 < 0 || $1 >= n || seen[$1]++ {print nm ": a bad line in the job log: " $0; bad = 1} END {exit bad}'
  awk -v c="c$c" 'NR == FNR {el[$1] = $2; next} !/^#/ && $6 > 300 {printf "%s %d %s %d %s\n", c, $1, $6, $4, el[$1]}' \
      "$W/$name.list" "$log" | sort -k2,2n >> "$out"
  echo "c$c ($name, split $split): $n_list jobs, $n_long over 300 s"
done
mv "$out" "$R/heavy_jobs.txt"
echo "heavy_jobs.txt: $(grep -c -v '^#' "$R/heavy_jobs.txt") jobs"
