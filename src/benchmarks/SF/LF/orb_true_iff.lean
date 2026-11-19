theorem orb_true_iff (b1 b2 : Bool) :
    (b1 || b2) = true ↔ b1 = true ∨ b2 = true := by
  solution!
    constructor
    · intro h
      cases b1 with
      | false => rw [or] at h; right; exact h
      | true => rw [or] at h; left; rfl
    · intro h
      cases b1 with
      | false =>
        obtain h | h := h
        · contradiction
        · rw [or]; exact h
      | true => rw [or]
