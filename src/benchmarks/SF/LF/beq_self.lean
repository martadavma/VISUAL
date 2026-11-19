theorem beq_self (n : Nat) : (n == n) = true := by
  workinclass!
    induction n with
    | zero =>
      rewrite [zero_beq_zero]
      rfl
    | succ n' ih =>
      rewrite [succ_beq_succ]
      exact ih
