theorem andb_true_iff (b1 b2 : Bool) :
    (b1 && b2) = true ↔ b1 = true ∧ b2 = true := by
  solution!
    constructor
    · intro h
      cases b1 with
      | false => rw [and] at h; contradiction
      | true => rw [and] at h; exact ⟨rfl, h⟩
    · intro h
      cases b1 with
      | false => exfalso; cases h.left
      | true => rw [and]; exact h.right
