theorem even_double_conv (n : Nat) : ∃ k : Nat,
    n = bif Nat.even n then Nat.double k else Nat.double k + 1 := by
  solution!
    induction n with
    | zero =>
      rw [Nat.even_zero]
      exists 0  -- (`0 = Nat.double 0` is closed by `exists`'s final `rfl`)
    | succ n' ihn =>
      obtain ⟨k', ihk⟩ := ihn
      rw [Nat.even_succ]
      cases h : Nat.even n' with
      | false =>
        rw [h] at ihk; rw [not] at *; rw [Bool.cond_false] at ihk
        exists (k' + 1); rw [ihk, Bool.cond_true, Nat.double_succ]
      | true =>
        rw [h] at ihk; rw [not] at *; rw [Bool.cond_true] at ihk
        exists k'; congr
