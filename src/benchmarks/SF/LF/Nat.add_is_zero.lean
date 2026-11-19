theorem Nat.add_is_zero (n m : Nat) : n + m = 0 → n = 0 ∧ m = 0 := by
  solution!
    intro h
    cases m with
    | zero =>
      rw [Nat.add_zero] at h
      constructor
      · exact h
      · rfl
    | succ =>
      rw [add_succ]
      contradiction
