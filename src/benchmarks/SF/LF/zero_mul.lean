theorem zero_mul (n : Nat) :
    zero * n = zero := by
  solution!
    induction n with
    | zero =>
      rewrite [mul_zero]
      rfl
    | succ n' ih =>
      rewrite [mul_succ, ih, add_zero]
      rfl
