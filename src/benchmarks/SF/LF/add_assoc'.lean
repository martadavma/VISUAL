theorem add_assoc' (n m p : Nat) :
    n + (m + p) = (n + m) + p := by
  induction p with
  | zero       => rw [add_zero, add_zero]
  | succ p' ih => rw [add_succ, add_succ, add_succ, ih]
