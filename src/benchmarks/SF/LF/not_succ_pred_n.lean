theorem not_succ_pred_n : ¬ (∀ n : Nat, n.pred + 1 = n) := by
  solution!
    intro h
    have h0 := h 0
    rw [Nat.pred_zero] at h0
    contradiction
