theorem and_commute (a b : Prop) (h : a ∧ b) : b ∧ a := by
  constructor
  · exact h.right
  · exact h.left
