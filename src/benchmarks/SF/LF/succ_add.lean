theorem succ_add (n m : Nat) :
    (succ n) + m = succ (n + m) := by
  solution!
    induction m
    case zero =>
      rewrite [add_zero, add_zero]
      rfl
    case succ m' ih =>
      rewrite [add_succ, add_succ, ih]
      rfl
