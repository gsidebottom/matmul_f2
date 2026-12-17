# Shared by pause.sh, continue.sh, stop.sh and status.sh: the processes of the run, from the files that run.sh and
# queue_case2.sh write.  A process is signalled only when its command is the one that the file names.
R=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-$R}
now() { date '+%Y-%m-%d %H:%M:%S'; }
# the start time of a process, with single spaces (ps pads it): with the process number it names one process
pstart() { ps -o lstart= -p "$1" 2>/dev/null | awk '{$1 = $1; print}'; }
is_driver() { case "$(ps -o comm= -p "$1" 2>/dev/null)" in *main_v*) return 0;; *) return 1;; esac; }
is_script() { case "$(ps -o command= -p "$1" 2>/dev/null)" in *"$2"*) return 0;; *) return 1;; esac; }
# the boxes that run now: lines "name driver time script"
running() {
  local f name dp tp rp
  for f in "$OUT"/box_*.pid; do
    [ -f "$f" ] || continue
    read -r dp tp rp < "$f"
    name=$(basename "$f" .pid)
    echo "$name ${dp:-0} ${tp:-0} ${rp:-0}"
  done
}
# the copies of the queue that run now: their processes
copies() {
  local f qp qst
  for f in "$OUT"/queue.*.run; do
    [ -f "$f" ] || continue
    read -r qp qst < "$f"
    if kill -0 "$qp" 2>/dev/null && [ "$(pstart "$qp")" = "$qst" ] && is_script "$qp" queue_case2.sh; then echo "$qp"; fi
  done
}
