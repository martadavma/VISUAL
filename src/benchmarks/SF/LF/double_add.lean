theorem double_add (n : Nat) : double n = n + n := by
  solution!
    induction n with
    | zero       => rw [add_zero, double_zero]
    | succ n' ih => rw [double_succ, ih, add_succ, succ_add]
