set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def M : Nat := 2 ^ 512 - 1

-- recursion only
def loopE (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => loopE acc n
-- one add a step
def loopA (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => loopA (Nat.add acc 1) n
-- four ops a step on 512-bit numbers
def loopD (acc x : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => loopD (Nat.land (Nat.xor acc (Nat.shiftLeft x 7)) M) (Nat.add x 1) n
-- the same with Nat.rec (kernel only)
noncomputable def loopR (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun acc _ => acc)
    (fun _ ih acc x => ih (Nat.land (Nat.xor acc (Nat.shiftLeft x 7)) M) (Nat.add x 1)) n

set_option profiler true
set_option profiler.threshold 1
theorem t_rec_only : Nat.beq (loopE 5 20000) 0 = false := by decide +kernel
theorem t_one_add : Nat.beq (loopA 0 20000) 0 = false := by decide +kernel
theorem t_four_ops : Nat.beq (loopD 1 3 20000) 0 = false := by decide +kernel
theorem t_nat_rec : Nat.beq (loopR 20000 1 3) 0 = false := by decide +kernel
