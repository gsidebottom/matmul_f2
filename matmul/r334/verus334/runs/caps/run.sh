#!/bin/bash
# runs/caps/run.sh DIR : the verified driver rank334 on the route of make.sh, on TH threads (default 4) at nice 10,
# at most 6 hours.  The table is Tomar's table_v2.tsv with --set 689=22,690=22,706=24 (see make.sh).
# Output in DIR: rank334.log (every line of the driver), rank334.record (its step lines), run.txt (the command, the
# sha256 of the program and of the table, the times, the exit code).
# The route has no last step.  So the driver ends with "NOT PROVED: the call returned false" and the exit code 1,
# after the line with the bounds that the verified call proved under the premise on the changed table.
set -u
D=${1:?the folder of make.sh}
HERE=$(cd "$(dirname "$0")/../.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
BIN=$HERE/oracle/target/release/rank334
cd "$D" || exit 2
rm -f rank334.log rank334.record run.txt
{ echo "start $(date '+%F %T'); threads ${TH:-4}; load $(uptime | sed 's/.*load averages*: //')"
  echo "rank334 sha256 $(shasum -a 256 "$BIN" | cut -c1-64)"
  echo "table_v2.tsv sha256 $(shasum -a 256 "$I/table_v2.tsv" | cut -c1-64)"
  echo "command: rank334 table_v2.tsv route.txt --threads ${TH:-4} --set 689=22,690=22,706=24 --record rank334.record"; } > run.txt
nice -n 10 timeout 21600 "$BIN" "$I/table_v2.tsv" route.txt --threads "${TH:-4}" --set 689=22,690=22,706=24 --record rank334.record > rank334.log 2>&1
rc=$?
echo "end $(date '+%F %T'); exit code $rc; load $(uptime | sed 's/.*load averages*: //')" >> run.txt
exit $rc
