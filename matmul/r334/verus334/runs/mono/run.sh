#!/bin/bash
# runs/mono/run.sh DIR : the verified driver rank334 on route_mono.txt of make.sh, twice, on TH threads (default 4)
# at nice 10, at most 6 hours a call:
#   A  with --set 690=0                 output mono.log, mono.record
#   B  with the smallest table          output mono_min.log, mono_min.record
# and run.txt (the commands, the sha256 of the program and of the table, the times, the exit codes).
# The route has no last step.  So each call ends with "NOT PROVED: the call returned false" and the exit code 1,
# after the line with the bounds that the verified call proved under the premise on its table.
set -u
D=${1:?the folder of make.sh}
HERE=$(cd "$(dirname "$0")/../.." && pwd)
B334=${B334:-$HOME/projects/rank444-f2-search}; I=$B334/src/search/inputs
BIN=$HERE/oracle/target/release/rank334
cd "$D" || exit 2
rm -f mono.log mono.record mono_min.log mono_min.record run.txt
{ echo "rank334 sha256 $(shasum -a 256 "$BIN" | cut -c1-64)"
  echo "table_v2.tsv sha256 $(shasum -a 256 "$I/table_v2.tsv" | cut -c1-64)"; } > run.txt
echo "A start $(date '+%F %T'); threads ${TH:-4}; load $(uptime | sed 's/.*load averages*: //'); command: rank334 table_v2.tsv route_mono.txt --threads ${TH:-4} --set 690=0 --record mono.record" >> run.txt
nice -n 10 timeout 21600 "$BIN" "$I/table_v2.tsv" route_mono.txt --threads "${TH:-4}" --set 690=0 --record mono.record > mono.log 2>&1
ra=$?
echo "A end $(date '+%F %T'); exit code $ra" >> run.txt
echo "B start $(date '+%F %T'); threads ${TH:-4}; load $(uptime | sed 's/.*load averages*: //'); command: rank334 table_v2.tsv route_mono.txt --threads ${TH:-4} --set \"\$(cat set_min.txt)\" --record mono_min.record" >> run.txt
nice -n 10 timeout 21600 "$BIN" "$I/table_v2.tsv" route_mono.txt --threads "${TH:-4}" --set "$(cat set_min.txt)" --record mono_min.record > mono_min.log 2>&1
rb=$?
echo "B end $(date '+%F %T'); exit code $rb" >> run.txt
[ $ra = 1 ] && [ $rb = 1 ]
