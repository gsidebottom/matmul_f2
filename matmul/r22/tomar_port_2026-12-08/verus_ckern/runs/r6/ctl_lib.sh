# The shared part of the scripts of the run of stage R6: the folders, and the process of the driver.
R=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
P=$(cd "$R/../../.." && pwd)
# the driver of the run: its process id is in PID, its program in DRIVER (a copy in target/)
driver_pid() {
  [ -f "$R/PID" ] && [ -f "$R/DRIVER" ] || return 1
  local pid d
  pid=$(cat "$R/PID")
  d=$P/verus_ckern/target/$(cat "$R/DRIVER")
  [ "$(ps -o comm= -p "$pid" 2>/dev/null)" = "$d" ] || return 1
  echo "$pid"
}
