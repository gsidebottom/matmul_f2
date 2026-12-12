set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable def loopIf (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun _ ih acc => ih (if Nat.beq (Nat.mod acc 3) 0 = true then Nat.add acc 1 else Nat.add acc 2)) n
noncomputable def loopCond (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun _ ih acc => ih (cond (Nat.beq (Nat.mod acc 3) 0) (Nat.add acc 1) (Nat.add acc 2))) n
noncomputable def loopIfEq (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun _ ih acc => ih (if acc % 3 == 0 then acc + 1 else acc + 2)) n
set_option profiler true
set_option profiler.threshold 1
theorem t_if : Nat.beq (loopIf 20000 0) 0 = false := by decide +kernel
theorem t_cond : Nat.beq (loopCond 20000 0) 0 = false := by decide +kernel
theorem t_ifeq : Nat.beq (loopIfEq 20000 0) 0 = false := by decide +kernel
