theorem mul_eq_0 (n m : Nat) :
    n * m = 0 ↔ n = 0 ∨ m = 0 := by
  solution!
    constructor
    · apply Nat.mul_is_zero
    · apply Nat.factor_is_zero
