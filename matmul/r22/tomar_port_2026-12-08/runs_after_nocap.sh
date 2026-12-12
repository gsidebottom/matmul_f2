#!/bin/bash
# runs_after_nocap.sh: what is left of the route once the search of case II without the line cap has ended:
# the point with completions (about 4 CPU-hours), the 21 large class enumerations (an estimated 110 to 130
# CPU-hours) and the two small cases with completions (minutes).  Each stage writes its results and its gate beside
# its logs.  The small cases come last: on 2026-12-10 a test at background priority was still writing to their
# directory when the search ended.  The 66 small classes have their own script, classes/run_small_classes.sh.
# Every stage can be stopped and started again.  A launch adds a "start" line and, at its end, an "exit" line to
# runs_after_nocap.launches.txt.
P=$(cd "$(dirname "$0")" && pwd)
echo "start $(date '+%Y-%m-%d %H:%M:%S') threads ${THREADS:-14}" >> "$P/runs_after_nocap.launches.txt"
caffeinate -i /bin/bash -c "'$P/point/run_point_complete.sh'; '$P/classes/run_classes.sh'; '$P/admis/runs/small_cases_complete.sh'"
echo "exit $? $(date '+%Y-%m-%d %H:%M:%S')" >> "$P/runs_after_nocap.launches.txt"
