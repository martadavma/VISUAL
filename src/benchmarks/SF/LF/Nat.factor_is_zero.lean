theorem Nat.factor_is_zero (n m : Nat)
  (h : n = 0 ∨ m = 0) : n * m = 0 := by
    cases h with
    /- `n = 0` -/
    | inl hn => rw [hn, Nat.zero_mul]
    /- `m = 0` -/
    | inr hm => rw [hm, Nat.mul_zero]
