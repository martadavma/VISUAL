theorem and_associate (a b c : Prop) (h : a ∧ (b ∧ c)) : (a ∧ b) ∧ c := by
  constructor
  · solution!
      constructor
      · exact h.left
      · exact h.right.left
  · exact h.right.right
