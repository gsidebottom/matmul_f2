# Case II with the GPU: the full run (2026-12-11)

This folder holds the records of the rank-22 search of case II without
the line cap, with its rank-one phase on the GPU (`admis search ...
--gpu`, 14 CPU threads).  The command is the command of
`../nocap_full/run.sh` with `--gpu` added.  The run started on 2026-12-11
at 13:45:22, when the class run had ended, and it ended at 21:03:25.
`../../README.md`, section "The full run of case II with `--gpu`", gives
the results and the comparison with the run without the GPU.

**Result.**  The gate passes.

- Each of the 5,406 lines of `gpu_full.jobs` equals the line of the same
  job in `../nocap_full/nocap_full.jobs` in every field but the seconds.
- The run has 470,028,396 final sets, every one refuted, and his
  75,177,701 among them.
- It took 7 h 18 min, 56.25 CPU-hours and 5.05 GPU-hours.  Without the
  GPU, the same search took 21 h 07 min and 289.3 CPU-hours.

**Files.**

- `run.sh`: the run.  It writes `launches.txt` (a start line and an exit
  line), the job log `gpu_full.jobs` and the log `gpu_full.1211_1345.log`.
  The log ends with the lines of `/usr/bin/time -l`.
- `start_after_chain.sh`: it waited for the end of the chain
  `../../../runs_after_nocap.sh`, then it ran `run.sh`.  It wrote
  `start_after_chain.log`; `start_after_chain.out` is empty.
- `gate.sh`: `../nocap_gate.sh` on the job log, then the comparison with
  the run without the GPU, line by line.
- `admis_source_of_this_run.rs`, `gpu_lib_of_this_run.rs` and
  `ckern_lib_of_this_run.rs`: the sources of the binary, equal to
  `../../admis.rs`, `../../gpu_lib.rs` and `../../ckern_lib.rs`.  The
  binary `admis_bin` is not committed; `run.sh` gives its build line.
