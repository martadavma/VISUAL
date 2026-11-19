theorem Nat.zero_or_succ (n : Nat) : n = 0 ∨ n = (n - 1).succ := by
  workinclass!
    cases n with
    | zero => left; rfl
    | succ n => right; rfl
