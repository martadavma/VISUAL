theorem Nat.mul_is_zero (n m : Nat) (h : n * m = 0) : n = 0 ∨ m = 0 := by
  solution!
    cases m with
    | zero => right; rfl
    | succ m' =>
      cases n with
      | zero => left; rfl
      | succ n' =>
        rw [mul_succ, add_succ] at h
        contradiction
