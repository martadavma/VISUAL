theorem add_comm (n m : Nat) :
    n + m = m + n := by
  solution!
    induction m with
    | zero =>
      rewrite [add_zero, zero_add]
      rfl
    | succ m' ih =>
      rewrite [add_succ, ih, succ_add]
      rfl
